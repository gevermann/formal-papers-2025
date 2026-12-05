module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "RIS
   Partitioning and User Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks",
   arXiv:2505.00658 (v1), https://arxiv.org/abs/2505.00658v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Linear Sum Assignment (LSA) and Multi-Round UE NOMA Assignment (`arXiv:2505.00658v1`)

This module formalizes the binary Linear Sum Assignment (LSA) optimization subproblem (Equation
(21) ) and multi-round UE-RIS NOMA cluster assignment matrices from Section IV of
Mohammed Saif and Shahrokh Valaee, *"RIS Partitioning and User Clustering for Resilient
Non-Orthogonal Multiple Access UAV Networks"* (`arXiv:2505.00658v1`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_00658.IsFeasibleLSAMatrix`, `Papers.arxiv_2505_00658.lsaObjective`,
  `Papers.arxiv_2505_00658.permLSAMatrix`: Binary doubly-stochastic LSA feasibility predicate,
  linear assignment objective, and bijection-induced permutation matrix.
* `Papers.arxiv_2505_00658.isFeasibleLSAMatrix_iff_exists_equiv`,
  `Papers.arxiv_2505_00658.exists_optimal_permLSAMatrix`,
  `Papers.arxiv_2505_00658.exists_optimal_lsaMatrix`: Exact permutation characterization of
  feasible binary LSA matrices and global optimal assignment existence.
* `Papers.arxiv_2505_00658.multiRoundNOMA_Z`,
  `Papers.arxiv_2505_00658.multiRoundNOMA_Z_binary`,
  `Papers.arxiv_2505_00658.sum_ris_multiRoundNOMA_Z_le_one`,
  `Papers.arxiv_2505_00658.sum_ue_multiRoundNOMA_Z`,
  `Papers.arxiv_2505_00658.sum_all_multiRoundNOMA_Z`: Multi-round UE-RIS assignment matrix
  satisfying binary integrality and constraints $\mathrm{C}_1$, $\mathrm{C}_2$, and $\mathrm{C}_3$.

## Source correspondence

* Section IV (, lines 611–700):
  * Equation (21) (, lines 641–648) $\leftrightarrow$ `IsFeasibleLSAMatrix`,
    `lsaObjective`, `permLSAMatrix`, `isFeasibleLSAMatrix_iff_exists_equiv`,
    `exists_optimal_lsaMatrix`.
  * Algorithm 2 (lines 628–700) and constraints $\mathrm{C}_1$–$\mathrm{C}_3$ (lines 527–529)
    $\leftrightarrow$ `multiRoundNOMA_Z`, `multiRoundNOMA_Z_binary`,
    `sum_ris_multiRoundNOMA_Z_le_one`, `sum_ue_multiRoundNOMA_Z`, `sum_all_multiRoundNOMA_Z`.

## Statement Discrepancies and Repairs

In the first constraint of Equation (21) (, line 645), the summand is written with
typographical subscript $i$ as $\sum_{r \in \mathcal{R}} b_i^{(r)} = 1,\ \forall u \in
\mathcal{I}_i$, which denotes the column-sum constraint $\sum_{r \in \mathcal{R}} b_u^{(r)} = 1$
for each candidate UE $u \in \mathcal{I}_i$.
-/

public section

namespace Papers.arxiv_2505_00658

open scoped BigOperators

/-! ### Section IV: Linear Sum Assignment (LSA) and Multi-Round UE NOMA Clustering -/

/-- Feasibility predicate for a binary Linear Sum Assignment (LSA) matrix $\mathbf{B}$ between
RIS clusters $\rho$ and candidate UEs $\iota$: every entry is in $\{0, 1\}$, every column sums to
$1$ ($\sum_{r \in \mathcal{R}} b^{(r)}_u = 1$), and every row sums to $1$
($\sum_{u \in \mathcal{I}_i} b^{(r)}_u = 1$). -/
def IsFeasibleLSAMatrix {ρ ι : Type*} [Fintype ρ] [Fintype ι] (B : ρ → ι → ℝ) : Prop :=
  (∀ r u, B r u = 0 ∨ B r u = 1) ∧
    (∀ u : ι, ∑ r : ρ, B r u = 1) ∧
    (∀ r : ρ, ∑ u : ι, B r u = 1)
/-- Unfolding equivalence for `IsFeasibleLSAMatrix`. -/
theorem isFeasibleLSAMatrix_iff {ρ ι : Type*} [Fintype ρ] [Fintype ι] (B : ρ → ι → ℝ) :
    IsFeasibleLSAMatrix B ↔
      (∀ r u, B r u = 0 ∨ B r u = 1) ∧
        (∀ u : ι, ∑ r : ρ, B r u = 1) ∧
        (∀ r : ρ, ∑ u : ι, B r u = 1) := by rfl
/-- Linear Sum Assignment (LSA) objective function
$\sum_{r \in \mathcal{R}} \sum_{u \in \mathcal{I}_i} b^{(r)}_u O^{(r)}_u$ for assignment matrix
$\mathbf{B}$ and utility matrix $\mathbf{O}$. -/
def lsaObjective {ρ ι : Type*} [Fintype ρ] [Fintype ι] (B O : ρ → ι → ℝ) : ℝ :=
  ∑ r : ρ, ∑ u : ι, B r u * O r u
/-- Definitional unfolding of `lsaObjective`. -/
theorem lsaObjective_def {ρ ι : Type*} [Fintype ρ] [Fintype ι] (B O : ρ → ι → ℝ) :
    lsaObjective B O = ∑ r : ρ, ∑ u : ι, B r u * O r u := by rfl
/-- Permutation assignment matrix $\mathbf{B}_\sigma$ induced by a bijection
$\sigma : \rho \simeq \iota$: $B_\sigma(r, u) = 1$ if $u = \sigma(r)$ and $0$ otherwise. -/
def permLSAMatrix {ρ ι : Type*} [DecidableEq ι] (σ : ρ ≃ ι) (r : ρ) (u : ι) : ℝ :=
  if u = σ r then 1 else 0
/-- Definitional unfolding of `permLSAMatrix`. -/
theorem permLSAMatrix_def {ρ ι : Type*} [DecidableEq ι] (σ : ρ ≃ ι) :
    permLSAMatrix σ = fun r u ↦ if u = σ r then 1 else 0 := by rfl
/-- Entrywise evaluation of `permLSAMatrix`. -/
@[simp]
theorem permLSAMatrix_apply {ρ ι : Type*} [DecidableEq ι] (σ : ρ ≃ ι) (r : ρ) (u : ι) :
    permLSAMatrix σ r u = if u = σ r then 1 else 0 := by rfl
/-- Every bijection $\sigma : \rho \simeq \iota$ yields a feasible binary LSA assignment matrix. -/
theorem isFeasibleLSAMatrix_permLSAMatrix {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (σ : ρ ≃ ι) : IsFeasibleLSAMatrix (permLSAMatrix σ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro r u
    unfold permLSAMatrix
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · intro u
    have h1 :
        (∑ r : ρ, permLSAMatrix σ r u) =
          ∑ r : ρ, if r = σ.symm u then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      unfold permLSAMatrix
      have hiff : u = σ r ↔ r = σ.symm u := by rw [Equiv.eq_symm_apply, eq_comm]
      by_cases h : u = σ r <;> simp_all
    rw [h1, Finset.sum_ite_eq' Finset.univ (σ.symm u)]
    simp only [Finset.mem_univ, ↓reduceIte]
  · intro r
    simp [permLSAMatrix]
/-- Evaluating the LSA objective on a permutation matrix $\mathbf{B}_\sigma$ yields the matched
utility sum $\sum_{r \in \mathcal{R}} O^{(r)}_{\sigma(r)}$. -/
@[simp]
theorem lsaObjective_permLSAMatrix {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (σ : ρ ≃ ι) (O : ρ → ι → ℝ) :
    lsaObjective (permLSAMatrix σ) O = ∑ r : ρ, O r (σ r) := by
  unfold lsaObjective permLSAMatrix
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h :
      (∑ u : ι, (if u = σ r then (1 : ℝ) else 0) * O r u) =
        ∑ u : ι, if u = σ r then O r u else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> ring
  rw [h, Finset.sum_ite_eq' Finset.univ (σ r)]
  simp only [Finset.mem_univ, ↓reduceIte]
/-- Every entry of a feasible LSA matrix is nonnegative. -/
theorem IsFeasibleLSAMatrix.nonneg {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    {B : ρ → ι → ℝ} (hB : IsFeasibleLSAMatrix B) (r : ρ) (u : ι) :
    0 ≤ B r u := by
  rcases hB.1 r u with h0 | h1 <;> linarith
/-- Every feasible LSA matrix has equal domain and codomain cardinalities $|\rho| = |\iota|$. -/
theorem IsFeasibleLSAMatrix.card_eq {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    {B : ρ → ι → ℝ} (hB : IsFeasibleLSAMatrix B) :
    Fintype.card ρ = Fintype.card ι := by
  have hrow : (∑ r : ρ, ∑ u : ι, B r u) = (Fintype.card ρ : ℝ) := by simp [hB.2.2]
  have hcol : (∑ r : ρ, ∑ u : ι, B r u) = (Fintype.card ι : ℝ) := by
    rw [Finset.sum_comm]; simp [hB.2.1]
  exact Nat.cast_injective (hrow.symm.trans hcol)
/-- Helper lemma: if a $\{0, 1\}$-valued function on a finite type sums to $1$, then there exists
a unique element where it takes the value $1$, and it vanishes everywhere else. -/
private theorem binary_sum_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → ℝ} (hbin : ∀ a, f a = 0 ∨ f a = 1) (hsum : ∑ a : α, f a = 1) :
    ∃ a₀ : α, f a₀ = 1 ∧ ∀ a : α, f a = if a = a₀ then 1 else 0 := by
  have hnonneg : ∀ a : α, 0 ≤ f a := fun a ↦ by rcases hbin a with h0 | h1 <;> linarith
  have hex : ∃ a₀ : α, f a₀ = 1 := by
    by_contra! hno
    have hall0 : ∀ a : α, f a = 0 := fun a ↦ by
      rcases hbin a with h0 | h1
      · exact h0
      · exact False.elim (hno a h1)
    have h0 : ∑ a : α, f a = 0 := Finset.sum_eq_zero fun a _ ↦ hall0 a
    linarith
  rcases hex with ⟨a₀, ha₀⟩
  refine ⟨a₀, ha₀, fun a ↦ ?_⟩
  by_cases ha : a = a₀
  · subst ha; simp [ha₀]
  · simp only [ha, ↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase a₀, f x = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)
      linarith
    have hall_rest : ∀ x ∈ Finset.univ.erase a₀, f x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hnonneg x).mp hrest
    exact hall_rest a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
/-- Exact characterization of feasible binary LSA matrices: a matrix $\mathbf{B}$ satisfies
`IsFeasibleLSAMatrix B` if and only if $\mathbf{B} = \mathbf{B}_\sigma$ for some bijection
$\sigma : \rho \simeq \iota$. -/
theorem isFeasibleLSAMatrix_iff_exists_equiv {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (B : ρ → ι → ℝ) :
    IsFeasibleLSAMatrix B ↔ ∃ σ : ρ ≃ ι, B = permLSAMatrix σ := by
  classical
  constructor
  · intro hB
    have hrow (r : ρ) :
        ∃ u₀ : ι, B r u₀ = 1 ∧ ∀ u : ι, B r u = if u = u₀ then 1 else 0 :=
      binary_sum_eq_one_iff (hB.1 r) (hB.2.2 r)
    choose toFun htoFun_one htoFun_eq using hrow
    have hcol (u : ι) :
        ∃ r₀ : ρ, B r₀ u = 1 ∧ ∀ r : ρ, B r u = if r = r₀ then 1 else 0 :=
      binary_sum_eq_one_iff (fun r ↦ hB.1 r u) (hB.2.1 u)
    choose invFun hinvFun_one hinvFun_eq using hcol
    have hleft (r : ρ) : invFun (toFun r) = r := by
      have h1 : B r (toFun r) = 1 := htoFun_one r
      rw [hinvFun_eq (toFun r) r] at h1
      by_contra hne
      simp [Ne.symm hne] at h1
    have hright (u : ι) : toFun (invFun u) = u := by
      have h1 : B (invFun u) u = 1 := hinvFun_one u
      rw [htoFun_eq (invFun u) u] at h1
      by_contra hne
      simp [Ne.symm hne] at h1
    refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
    ext r u
    exact htoFun_eq r u
  · rintro ⟨σ, rfl⟩
    exact isFeasibleLSAMatrix_permLSAMatrix σ
/-- Whenever $\rho$ and $\iota$ are in bijection, there exists an optimal permutation $\sigma^*$
whose assignment matrix $\mathbf{B}_{\sigma^*}$ maximizes `lsaObjective B O` over all feasible
binary LSA matrices $\mathbf{B}$. -/
theorem exists_optimal_permLSAMatrix {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (hne : Nonempty (ρ ≃ ι)) (O : ρ → ι → ℝ) :
    ∃ σ_star : ρ ≃ ι,
      ∀ B : ρ → ι → ℝ, IsFeasibleLSAMatrix B →
        lsaObjective B O ≤ lsaObjective (permLSAMatrix σ_star) O := by
  classical
  have hfin_nonempty : (Finset.univ : Finset (ρ ≃ ι)).Nonempty :=
    Finset.univ_nonempty_iff.mpr hne
  rcases Finset.exists_max_image Finset.univ (fun σ : ρ ≃ ι ↦ lsaObjective (permLSAMatrix σ) O)
      hfin_nonempty with ⟨σ_star, _, hmax⟩
  refine ⟨σ_star, fun B hB ↦ ?_⟩
  rcases (isFeasibleLSAMatrix_iff_exists_equiv B).mp hB with ⟨σ, rfl⟩
  exact hmax σ (Finset.mem_univ σ)
/-- Whenever $\rho$ and $\iota$ are in bijection, the Linear Sum Assignment problem admits a
globally optimal binary assignment matrix $\mathbf{B}^*$. -/
theorem exists_optimal_lsaMatrix {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (hne : Nonempty (ρ ≃ ι)) (O : ρ → ι → ℝ) :
    ∃ B_star : ρ → ι → ℝ,
      IsFeasibleLSAMatrix B_star ∧
        ∀ B : ρ → ι → ℝ, IsFeasibleLSAMatrix B →
          lsaObjective B O ≤ lsaObjective B_star O := by
  classical
  rcases exists_optimal_permLSAMatrix hne O with ⟨σ_star, hσ⟩
  exact ⟨permLSAMatrix σ_star, isFeasibleLSAMatrix_permLSAMatrix σ_star, hσ⟩

/-- Multi-round UE-RIS NOMA cluster assignment matrix $z^{(r)}_u$ produced by $U_r$ rounds of
LSA admissions across candidate UE subsets $I : \mathrm{Fin}\ U_r \to \mathrm{Finset}\ U$ via
round-by-round bijections $\sigma_i : \rho \simeq I_i$. -/
def multiRoundNOMA_Z {ρ U : Type*} [DecidableEq U] {U_r : ℕ}
    (I : Fin U_r → Finset U) (σ : (i : Fin U_r) → (ρ ≃ I i)) (r : ρ) (u : U) : ℝ :=
  ∑ i : Fin U_r, if u = (σ i r).val then 1 else 0
/-- Definitional unfolding of `multiRoundNOMA_Z`. -/
theorem multiRoundNOMA_Z_def {ρ U : Type*} [DecidableEq U] {U_r : ℕ}
    (I : Fin U_r → Finset U) (σ : (i : Fin U_r) → (ρ ≃ I i)) (r : ρ) (u : U) :
    multiRoundNOMA_Z I σ r u = ∑ i : Fin U_r, if u = (σ i r).val then 1 else 0 := by rfl
/-- Every entry of `multiRoundNOMA_Z` is nonnegative. -/
theorem multiRoundNOMA_Z_nonneg {ρ U : Type*} [DecidableEq U] {U_r : ℕ}
    (I : Fin U_r → Finset U) (σ : (i : Fin U_r) → (ρ ≃ I i)) (r : ρ) (u : U) :
    0 ≤ multiRoundNOMA_Z I σ r u := by
  unfold multiRoundNOMA_Z
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num
/-- Constraint $\mathrm{C}_1$ for multi-round UE NOMA clustering: when the per-round candidate UE
pools $I_0, \ldots, I_{U_r - 1}$ are pairwise disjoint, each UE $u \in U$ is assigned to at most
one RIS ($\sum_{r \in \mathcal{R}} z^{(r)}_u \le 1$). -/
theorem sum_ris_multiRoundNOMA_Z_le_one {ρ U : Type*} [Fintype ρ] [DecidableEq U] {U_r : ℕ}
    (I : Fin U_r → Finset U)
    (hDisj : ∀ i j : Fin U_r, i ≠ j → Disjoint (I i) (I j))
    (σ : (i : Fin U_r) → (ρ ≃ I i)) (u : U) :
    ∑ r : ρ, multiRoundNOMA_Z I σ r u ≤ 1 := by
  classical
  unfold multiRoundNOMA_Z
  rw [Finset.sum_comm]
  have hround (i : Fin U_r) :
      (∑ r : ρ, if u = (σ i r).val then (1 : ℝ) else 0) =
        if u ∈ I i then 1 else 0 := by
    by_cases hu : u ∈ I i
    · have h1 :
          (∑ r : ρ, if u = (σ i r).val then (1 : ℝ) else 0) =
            ∑ r : ρ, if r = (σ i).symm ⟨u, hu⟩ then 1 else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hiff : u = (σ i r).val ↔ r = (σ i).symm ⟨u, hu⟩ := by
          rw [Equiv.eq_symm_apply, Subtype.ext_iff, eq_comm]
        by_cases h : u = (σ i r).val <;> simp_all
      rw [h1, Finset.sum_ite_eq' Finset.univ ((σ i).symm ⟨u, hu⟩)]
      simp only [Finset.mem_univ, hu, ↓reduceIte]
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : u ≠ (σ i r).val := fun h ↦ hu (h ▸ (σ i r).property)
      simp [hne]
  simp_rw [hround]
  by_cases hex : ∃ i₀ : Fin U_r, u ∈ I i₀
  · rcases hex with ⟨i₀, hi₀⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [hi₀, ↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (if u ∈ I i then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hnot : u ∉ I i := Finset.disjoint_left.mp (hDisj i₀ i hne.symm) hi₀
      simp [hnot]
    rw [hrest, add_zero]
  · push Not at hex
    have hzero : ∑ i : Fin U_r, (if u ∈ I i then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hex i]
    linarith
/-- Binary integrality ($z^{(r)}_u \in \{0, 1\}$) of the multi-round UE NOMA assignment matrix
under pairwise disjoint candidate UE pools. -/
theorem multiRoundNOMA_Z_binary {ρ U : Type*} [DecidableEq U] {U_r : ℕ}
    (I : Fin U_r → Finset U)
    (hDisj : ∀ i j : Fin U_r, i ≠ j → Disjoint (I i) (I j))
    (σ : (i : Fin U_r) → (ρ ≃ I i)) (r : ρ) (u : U) :
    multiRoundNOMA_Z I σ r u = 0 ∨ multiRoundNOMA_Z I σ r u = 1 := by
  classical
  unfold multiRoundNOMA_Z
  by_cases hex : ∃ i₀ : Fin U_r, u = (σ i₀ r).val
  · rcases hex with ⟨i₀, hi₀⟩
    right
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [hi₀, ↓reduceIte]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, (if (σ i₀ r).val = (σ i r).val then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hval_ne : (σ i₀ r).val ≠ (σ i r).val := by
        intro hval
        have hmem₀ : (σ i₀ r).val ∈ I i₀ := (σ i₀ r).property
        have hmem : (σ i₀ r).val ∈ I i := hval ▸ (σ i r).property
        exact Finset.disjoint_left.mp (hDisj i i₀ hne) hmem hmem₀
      simp [hval_ne]
    rw [hrest, add_zero]
  · push Not at hex
    left
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [hex i]
/-- Constraint $\mathrm{C}_2$ for multi-round UE NOMA clustering: every RIS cluster $r \in \rho$
is assigned exactly $U_r$ UEs ($\sum_{u \in U} z^{(r)}_u = U_r$). -/
theorem sum_ue_multiRoundNOMA_Z {ρ U : Type*} [Fintype U] [DecidableEq U] {U_r : ℕ}
    (I : Fin U_r → Finset U) (σ : (i : Fin U_r) → (ρ ≃ I i)) (r : ρ) :
    ∑ u : U, multiRoundNOMA_Z I σ r u = (U_r : ℝ) := by
  unfold multiRoundNOMA_Z
  rw [Finset.sum_comm]
  simp
/-- Constraint $\mathrm{C}_3$ for multi-round UE NOMA clustering: the total number of assigned
UE-RIS links across all RIS clusters and all UEs equals $U_r |\mathcal{R}|$. -/
theorem sum_all_multiRoundNOMA_Z {ρ U : Type*} [Fintype ρ] [Fintype U] [DecidableEq U] {U_r : ℕ}
    (I : Fin U_r → Finset U) (σ : (i : Fin U_r) → (ρ ≃ I i)) :
    ∑ r : ρ, ∑ u : U, multiRoundNOMA_Z I σ r u = (U_r : ℝ) * (Fintype.card ρ : ℝ) := by
  simp_rw [sum_ue_multiRoundNOMA_Z]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end Papers.arxiv_2505_00658
