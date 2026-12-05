module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Robertson, Sanmi Koyejo, "Let's
   Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes", arXiv:2508.05469 (v4),
   https://arxiv.org/abs/2508.05469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Logic.Equiv.Prod

import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Logic.Equiv.Fintype

/-!
# Empirical Joint Types and Type-Based Invariants

This module formalizes finite-sample contingency tables, row- and column-relabeling equivalence,
and empirical joint types for paired samples `S : Fin N → α × β`, together with permutation-
extension invariance and type invariants used for minimax lower-bound and binary
hypothesis-testing counterexamples.

## Main declarations

* `Papers.arxiv_2508_05469.contingencyTable`: finite-sample contingency table `(α × β) →₀ ℕ`
  of a length-`N` paired sample, with cell-count (`contingencyTable_apply`), total-mass
  (`contingencyTable_sum`), sample-reindexing (`contingencyTable_comp_equiv`), and relabeling
  (`contingencyTable_map_prodCongr`) lemmas.
* `Papers.arxiv_2508_05469.tableRelabelEquiv`, `Papers.arxiv_2508_05469.tableRelabelSetoid`,
  `Papers.arxiv_2508_05469.EmpiricalJointType`, `Papers.arxiv_2508_05469.empiricalJointType`,
  `Papers.arxiv_2508_05469.empiricalJointType_finOne_eq`: equivalence of contingency tables
  under independent row and column permutations, the quotient type of empirical joint types,
  invariance under sample reindexing and coordinate relabeling, and equality for `N = 1`.
* `Papers.arxiv_2508_05469.empiricalJointType_eq_of_agree_or_disjoint_inj`: invariance of the
  empirical joint type when two samples share second coordinates, agree on first coordinates in a
  distinguished head set `H`, and are both injective on first coordinates outside `H`.
* `Papers.arxiv_2508_05469.tableMaxRowSum`, `Papers.arxiv_2508_05469.typeMaxRowSum`,
  `Papers.arxiv_2508_05469.boolDiagAntidiagMax`,
  `Papers.arxiv_2508_05469.empiricalBoolDiagAntidiagMax`: relabeling-invariant maximum row sum
  and `Bool × Bool` diagonal/antidiagonal count maximum descending to `EmpiricalJointType`.

## Source correspondence

Formalizes the finite-sample empirical joint type, row/column relabeling invariance, and
type-based invariants from `Lets_Measure.tex` (`arXiv:2508.05469v4`).

## Formalization notes

None in this module (the type invariants constructed here support counterexamples in companion
modules).
-/

public section

open Finset Function

namespace Papers.arxiv_2508_05469

/-! ### Contingency tables -/

section ContingencyTable

/-- The finite-sample contingency table of a paired sample `S : Fin N → α × β`, recording the
multiplicity of each observed pair `(a, b) : α × β` as a finitely supported function
`(α × β) →₀ ℕ`. -/
noncomputable def contingencyTable {α β : Type*} {N : ℕ} (S : Fin N → α × β) :
    (α × β) →₀ ℕ := by
  classical
  exact ∑ k : Fin N, Finsupp.single (S k) 1

/-- Definitional unfolding of `contingencyTable` as a finite sum of singleton counts. -/
theorem contingencyTable_def {α β : Type*} {N : ℕ} (S : Fin N → α × β) :
    contingencyTable S = ∑ k : Fin N, Finsupp.single (S k) 1 := by
  rfl

/-- Each entry `(a, b)` of `contingencyTable S` equals the number of sample indices `k : Fin N`
with `S k = (a, b)`. -/
theorem contingencyTable_apply {α β : Type*} [DecidableEq α] [DecidableEq β] {N : ℕ}
    (S : Fin N → α × β) (p : α × β) :
    contingencyTable S p = (Finset.univ.filter fun k : Fin N ↦ S k = p).card := by
  rw [contingencyTable_def, Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.single_apply]

/-- The total count across all cells of `contingencyTable S` equals the sample size `N`. -/
@[simp]
theorem contingencyTable_sum {α β : Type*} {N : ℕ} (S : Fin N → α × β) :
    (contingencyTable S).sum (fun _ c ↦ c) = N := by
  rw [contingencyTable_def, ← Finsupp.sum_finsetSum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  simp [Finsupp.sum_single_index]

/-- Permuting sample indices does not change the contingency table. -/
@[simp, grind =]
theorem contingencyTable_comp_equiv {α β : Type*} {N : ℕ} (S : Fin N → α × β)
    (e : Fin N ≃ Fin N) :
    contingencyTable (S ∘ e) = contingencyTable S := by
  rw [contingencyTable_def, contingencyTable_def]
  exact e.sum_comp (fun k ↦ Finsupp.single (S k) 1)

/-- Permuting sample indices (applied form) does not change the contingency table. -/
@[simp]
theorem contingencyTable_apply_equiv {α β : Type*} {N : ℕ} (S : Fin N → α × β)
    (e : Fin N ≃ Fin N) :
    contingencyTable (fun k ↦ S (e k)) = contingencyTable S :=
  contingencyTable_comp_equiv S e

/-- Relabeling both coordinates by equivalences maps the contingency table via `Finsupp.mapDomain`
along `Equiv.prodCongr σ τ`. -/
theorem contingencyTable_map_prodCongr {α α' β β' : Type*} {N : ℕ} (S : Fin N → α × β)
    (σ : α ≃ α') (τ : β ≃ β') :
    contingencyTable (fun k ↦ (σ (S k).1, τ (S k).2)) =
      (contingencyTable S).mapDomain (Equiv.prodCongr σ τ) := by
  rw [contingencyTable_def, contingencyTable_def, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.mapDomain_single]
  rfl

end ContingencyTable

/-! ### Row/column relabeling equivalence and empirical joint types -/

section EmpiricalJointType

/-- Two contingency tables `T₁ T₂ : (α × β) →₀ ℕ` are relabeling-equivalent when `T₂` is obtained
from `T₁` by applying independent permutations `σ : Equiv.Perm α` and `τ : Equiv.Perm β` to the
row and column labels. -/
def tableRelabelEquiv {α β : Type*} (T₁ T₂ : (α × β) →₀ ℕ) : Prop :=
  ∃ (σ : Equiv.Perm α) (τ : Equiv.Perm β), T₂ = T₁.mapDomain (Equiv.prodCongr σ τ)

/-- Characterization of `tableRelabelEquiv` in terms of row and column permutations. -/
theorem tableRelabelEquiv_iff {α β : Type*} (T₁ T₂ : (α × β) →₀ ℕ) :
    tableRelabelEquiv T₁ T₂ ↔
      ∃ (σ : Equiv.Perm α) (τ : Equiv.Perm β), T₂ = T₁.mapDomain (Equiv.prodCongr σ τ) :=
  Iff.rfl

/-- `tableRelabelEquiv` is reflexive. -/
theorem tableRelabelEquiv_refl {α β : Type*} (T : (α × β) →₀ ℕ) : tableRelabelEquiv T T := by
  refine ⟨Equiv.refl α, Equiv.refl β, ?_⟩
  have hid : (Equiv.prodCongr (Equiv.refl α) (Equiv.refl β) : α × β → α × β) = id := by
    ext p <;> rfl
  rw [hid, Finsupp.mapDomain_id]

/-- `tableRelabelEquiv` is symmetric. -/
theorem tableRelabelEquiv_symm {α β : Type*} {T₁ T₂ : (α × β) →₀ ℕ}
    (h : tableRelabelEquiv T₁ T₂) : tableRelabelEquiv T₂ T₁ := by
  rcases h with ⟨σ, τ, rfl⟩
  refine ⟨σ.symm, τ.symm, ?_⟩
  rw [← Finsupp.mapDomain_comp]
  have hcomp :
      ((Equiv.prodCongr σ.symm τ.symm : α × β → α × β) ∘ Equiv.prodCongr σ τ) = id := by
    ext p <;> simp
  rw [hcomp, Finsupp.mapDomain_id]

/-- `tableRelabelEquiv` is transitive. -/
theorem tableRelabelEquiv_trans {α β : Type*} {T₁ T₂ T₃ : (α × β) →₀ ℕ}
    (h₁₂ : tableRelabelEquiv T₁ T₂) (h₂₃ : tableRelabelEquiv T₂ T₃) :
    tableRelabelEquiv T₁ T₃ := by
  rcases h₁₂ with ⟨σ₁, τ₁, rfl⟩
  rcases h₂₃ with ⟨σ₂, τ₂, rfl⟩
  refine ⟨σ₁.trans σ₂, τ₁.trans τ₂, ?_⟩
  rw [← Finsupp.mapDomain_comp]
  rfl

/-- `tableRelabelEquiv` is an equivalence relation on `(α × β) →₀ ℕ`. -/
theorem tableRelabelEquiv_equivalence {α β : Type*} :
    Equivalence (tableRelabelEquiv (α := α) (β := β)) where
  refl := tableRelabelEquiv_refl
  symm := tableRelabelEquiv_symm
  trans := tableRelabelEquiv_trans

/-- Setoid of contingency tables `(α × β) →₀ ℕ` modulo independent row and column permutations. -/
def tableRelabelSetoid (α β : Type*) : Setoid ((α × β) →₀ ℕ) :=
  ⟨@tableRelabelEquiv α β, @tableRelabelEquiv_equivalence α β⟩

/-- Unfolding of the `tableRelabelSetoid` relation to `tableRelabelEquiv`. -/
theorem tableRelabelSetoid_iff {α β : Type*} (T₁ T₂ : (α × β) →₀ ℕ) :
    (tableRelabelSetoid α β).r T₁ T₂ ↔ tableRelabelEquiv T₁ T₂ :=
  Iff.rfl

/-- The empirical joint type space on `α × β`, defined as the quotient of contingency tables
`(α × β) →₀ ℕ` by independent row and column permutations. -/
abbrev EmpiricalJointType (α β : Type*) :=
  Quotient (tableRelabelSetoid α β)

/-- The empirical joint type of a paired sample `S : Fin N → α × β`, namely the equivalence class
of `contingencyTable S` modulo independent row and column permutations. -/
noncomputable def empiricalJointType {α β : Type*} {N : ℕ} (S : Fin N → α × β) :
    EmpiricalJointType α β :=
  Quotient.mk (tableRelabelSetoid α β) (contingencyTable S)

/-- Definitional unfolding of `empiricalJointType` as the quotient class of `contingencyTable S`. -/
theorem empiricalJointType_def {α β : Type*} {N : ℕ} (S : Fin N → α × β) :
    empiricalJointType S = Quotient.mk (tableRelabelSetoid α β) (contingencyTable S) := by
  rfl

/-- Two samples have equal empirical joint types if and only if their contingency tables are
related by `tableRelabelEquiv`. -/
theorem empiricalJointType_eq_iff {α β : Type*} {N₁ N₂ : ℕ} (S₁ : Fin N₁ → α × β)
    (S₂ : Fin N₂ → α × β) :
    empiricalJointType S₁ = empiricalJointType S₂ ↔
      tableRelabelEquiv (contingencyTable S₁) (contingencyTable S₂) := by
  rw [empiricalJointType_def, empiricalJointType_def, Quotient.eq]
  exact tableRelabelSetoid_iff _ _

/-- Permuting sample indices preserves the empirical joint type. -/
@[simp, grind =]
theorem empiricalJointType_comp_equiv {α β : Type*} {N : ℕ} (S : Fin N → α × β)
    (e : Fin N ≃ Fin N) :
    empiricalJointType (S ∘ e) = empiricalJointType S := by
  rw [empiricalJointType_def, empiricalJointType_def, contingencyTable_comp_equiv]

/-- Permuting sample indices (applied form) preserves the empirical joint type. -/
@[simp]
theorem empiricalJointType_apply_equiv {α β : Type*} {N : ℕ} (S : Fin N → α × β)
    (e : Fin N ≃ Fin N) :
    empiricalJointType (fun k ↦ S (e k)) = empiricalJointType S :=
  empiricalJointType_comp_equiv S e

/-- Permuting row and column labels preserves the empirical joint type. -/
@[simp, grind =]
theorem empiricalJointType_comp_prodCongr {α β : Type*} {N : ℕ} (S : Fin N → α × β)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    empiricalJointType (Prod.map σ τ ∘ S) = empiricalJointType S := by
  symm
  rw [empiricalJointType_eq_iff]
  refine ⟨σ, τ, ?_⟩
  rw [← contingencyTable_map_prodCongr]
  rfl

/-- Permuting row and column labels (coordinatewise form) preserves the empirical joint type. -/
@[simp]
theorem empiricalJointType_apply_prodCongr {α β : Type*} {N : ℕ} (S : Fin N → α × β)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    empiricalJointType (fun k ↦ (σ (S k).1, τ (S k).2)) = empiricalJointType S :=
  empiricalJointType_comp_prodCongr S σ τ

/-- For sample size `N = 1`, all samples `S₁ S₂ : Fin 1 → α × β` have the same empirical joint
type, since independent row and column transpositions act transitively on singleton pairs. -/
theorem empiricalJointType_finOne_eq {α β : Type*} (S₁ S₂ : Fin 1 → α × β) :
    empiricalJointType S₁ = empiricalJointType S₂ := by
  classical
  let σ : Equiv.Perm α := Equiv.swap (S₁ 0).1 (S₂ 0).1
  let τ : Equiv.Perm β := Equiv.swap (S₁ 0).2 (S₂ 0).2
  have h : (fun k : Fin 1 ↦ (σ (S₁ k).1, τ (S₁ k).2)) = S₂ := by
    funext k
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    simp [σ, τ]
  rw [← h, empiricalJointType_apply_prodCongr]

end EmpiricalJointType

/-! ### Permutation-extension invariance -/

section TailInvariance

/-- If two paired samples `S₁ S₂ : Fin N → α × β` share all second coordinates, agree on first
coordinates whenever `(S₁ k).1 ∈ H`, map outside `H` to outside `H`, and are both injective on
their first coordinates at indices where `(S₁ k).1 ∉ H`, then they have the same empirical joint
type. -/
theorem empiricalJointType_eq_of_agree_or_disjoint_inj {α β : Type*} {N : ℕ} {H : Set α}
    (S₁ S₂ : Fin N → α × β)
    (hsnd : ∀ k : Fin N, (S₁ k).2 = (S₂ k).2)
    (hH : ∀ k : Fin N, (S₁ k).1 ∈ H → (S₂ k).1 = (S₁ k).1)
    (hT : ∀ k : Fin N, (S₁ k).1 ∉ H → (S₂ k).1 ∉ H)
    (hinj₁ : ∀ k₁ k₂ : Fin N,
      (S₁ k₁).1 ∉ H → (S₁ k₂).1 ∉ H → (S₁ k₁).1 = (S₁ k₂).1 → k₁ = k₂)
    (hinj₂ : ∀ k₁ k₂ : Fin N,
      (S₁ k₁).1 ∉ H → (S₁ k₂).1 ∉ H → (S₂ k₁).1 = (S₂ k₂).1 → k₁ = k₂) :
    empiricalJointType S₁ = empiricalJointType S₂ := by
  classical
  let tailIdx : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ (S₁ k).1 ∉ H
  let f₁ : tailIdx → {x : α // x ∉ H} := fun k ↦
    ⟨(S₁ k.1).1, (Finset.mem_filter.mp k.2).2⟩
  let f₂ : tailIdx → {x : α // x ∉ H} := fun k ↦
    ⟨(S₂ k.1).1, hT k.1 (Finset.mem_filter.mp k.2).2⟩
  have hf₁ : Function.Injective f₁ := by
    intro k₁ k₂ h
    exact Subtype.ext (hinj₁ k₁.1 k₂.1 (Finset.mem_filter.mp k₁.2).2
      (Finset.mem_filter.mp k₂.2).2 (congrArg Subtype.val h))
  have hf₂ : Function.Injective f₂ := by
    intro k₁ k₂ h
    exact Subtype.ext (hinj₂ k₁.1 k₂.1 (Finset.mem_filter.mp k₁.2).2
      (Finset.mem_filter.mp k₂.2).2 (congrArg Subtype.val h))
  obtain ⟨σ₀, hσ₀⟩ := Equiv.Perm.exists_extending_pair f₁ f₂ hf₁ hf₂
  let emb : {x : α // x ∉ H} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let σ : Equiv.Perm α := σ₀.viaEmbedding emb
  have hS : (fun k ↦ (σ (S₁ k).1, (Equiv.refl β) (S₁ k).2)) = S₂ := by
    funext k
    apply Prod.ext
    · by_cases hk : (S₁ k).1 ∈ H
      · have hnot : (S₁ k).1 ∉ Set.range emb := by
          rintro ⟨⟨x, hx⟩, rfl⟩
          exact hx hk
        rw [Equiv.Perm.viaEmbedding_apply_of_notMem σ₀ emb (S₁ k).1 hnot, hH k hk]
      · have hmem : k ∈ tailIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        have hval : (S₁ k).1 = emb (f₁ ⟨k, hmem⟩) := rfl
        rw [hval, Equiv.Perm.viaEmbedding_apply, hσ₀ ⟨k, hmem⟩]
        rfl
    · exact hsnd k
  rw [← empiricalJointType_apply_prodCongr S₁ σ (Equiv.refl β), hS]

end TailInvariance

/-! ### Relabeling-invariant type invariants -/

section TypeInvariants

/-- The maximum row sum of a contingency table `T : (α × β) →₀ ℕ`, taking the supremum over all
active row labels `a ∈ T.support.image Prod.fst` of `∑ p ∈ T.support.filter (fun p ↦ p.1 = a), T p`
(and `0` when `T = 0`). -/
noncomputable def tableMaxRowSum {α β : Type*} (T : (α × β) →₀ ℕ) : ℕ := by
  classical
  exact (T.support.image Prod.fst).sup fun a ↦
    ∑ p ∈ T.support.filter (fun p ↦ p.1 = a), T p

/-- Definitional characterization of `tableMaxRowSum` for any `[DecidableEq α]`. -/
theorem tableMaxRowSum_def {α β : Type*} [DecidableEq α] (T : (α × β) →₀ ℕ) :
    tableMaxRowSum T = (T.support.image Prod.fst).sup fun a ↦
      ∑ p ∈ T.support.filter (fun p ↦ p.1 = a), T p := by
  rw [tableMaxRowSum]
  refine Finset.sup_congr (by ext; simp) fun a _ ↦ ?_
  refine Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

private theorem tableMaxRowSum_eq_sup_sum {α β : Type*} [DecidableEq α] (T : (α × β) →₀ ℕ) :
    tableMaxRowSum T = (T.support.image Prod.fst).sup fun a ↦
      T.sum fun p c ↦ if p.1 = a then c else 0 := by
  rw [tableMaxRowSum_def]
  refine Finset.sup_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_filter]
  rfl

/-- `tableMaxRowSum` is invariant under `Finsupp.mapDomain (Equiv.prodCongr σ τ)` for
permutations `σ : Equiv.Perm α` and `τ : Equiv.Perm β`. -/
theorem tableMaxRowSum_mapDomain_prodCongr {α β : Type*} (T : (α × β) →₀ ℕ)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    tableMaxRowSum (T.mapDomain (Equiv.prodCongr σ τ)) = tableMaxRowSum T := by
  classical
  rw [tableMaxRowSum_eq_sup_sum, tableMaxRowSum_eq_sup_sum]
  have hsupp : (T.mapDomain (Equiv.prodCongr σ τ)).support =
      T.support.image (Equiv.prodCongr σ τ) :=
    Finsupp.mapDomain_support_of_injective (Equiv.prodCongr σ τ).injective T
  have himg : (T.mapDomain (Equiv.prodCongr σ τ)).support.image Prod.fst =
      (T.support.image Prod.fst).image σ := by
    rw [hsupp, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun p _ ↦ rfl
  rw [himg, Finset.sup_image]
  refine Finset.sup_congr rfl fun a _ ↦ ?_
  change (T.mapDomain (Equiv.prodCongr σ τ)).sum (fun p c ↦ if p.1 = σ a then c else 0) =
    T.sum (fun p c ↦ if p.1 = a then c else 0)
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> rfl)]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  simp [Equiv.prodCongr_apply, σ.injective.eq_iff]

/-- `tableMaxRowSum` is invariant under `tableRelabelEquiv`. -/
theorem tableMaxRowSum_eq_of_tableRelabelEquiv {α β : Type*} {T₁ T₂ : (α × β) →₀ ℕ}
    (h : tableRelabelEquiv T₁ T₂) : tableMaxRowSum T₁ = tableMaxRowSum T₂ := by
  rcases h with ⟨σ, τ, rfl⟩
  exact (tableMaxRowSum_mapDomain_prodCongr T₁ σ τ).symm

/-- The maximum row sum descended to `EmpiricalJointType α β`. -/
noncomputable def typeMaxRowSum {α β : Type*} : EmpiricalJointType α β → ℕ :=
  Quotient.lift tableMaxRowSum fun _ _ h ↦ tableMaxRowSum_eq_of_tableRelabelEquiv h

/-- Evaluation of `typeMaxRowSum` on a quotient representative. -/
@[simp]
theorem typeMaxRowSum_mk {α β : Type*} (T : (α × β) →₀ ℕ) :
    typeMaxRowSum (Quotient.mk (tableRelabelSetoid α β) T) = tableMaxRowSum T := by
  rfl

/-- Evaluation of `tableMaxRowSum` on the contingency table of a sample `S : Fin N → α × β`. -/
theorem tableMaxRowSum_contingencyTable {α β : Type*} [DecidableEq α] {N : ℕ}
    (S : Fin N → α × β) :
    tableMaxRowSum (contingencyTable S) =
      Finset.univ.sup fun i : Fin N ↦
        (Finset.univ.filter fun k : Fin N ↦ (S k).1 = (S i).1).card := by
  classical
  have hsupp : (contingencyTable S).support = Finset.univ.image S := by
    ext p
    simp only [Finsupp.mem_support_iff, contingencyTable_apply, ne_eq, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left, not_forall, not_not,
      Finset.mem_image, true_and]
  have himg : (contingencyTable S).support.image Prod.fst =
      Finset.univ.image (fun i : Fin N ↦ (S i).1) := by
    rw [hsupp, Finset.image_image]
    rfl
  rw [tableMaxRowSum_eq_sup_sum, himg, Finset.sup_image]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  change (contingencyTable S).sum (fun p c ↦ if p.1 = (S i).1 then c else 0) = _
  rw [contingencyTable_def,
    ← Finsupp.sum_finsetSum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> rfl)]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.sum_single_index (by simp)]

/-- Evaluation of `typeMaxRowSum` on `empiricalJointType S` as `tableMaxRowSum (contingencyTable S)`
without requiring decidable equality. -/
theorem typeMaxRowSum_empiricalJointType_table {α β : Type*} {N : ℕ} (S : Fin N → α × β) :
    typeMaxRowSum (empiricalJointType S) = tableMaxRowSum (contingencyTable S) := by
  rfl

/-- Evaluation of `typeMaxRowSum (empiricalJointType S)` as the maximum first-coordinate fiber
cardinality over sample indices `Fin N`. -/
theorem typeMaxRowSum_empiricalJointType {α β : Type*} [DecidableEq α] {N : ℕ}
    (S : Fin N → α × β) :
    typeMaxRowSum (empiricalJointType S) =
      Finset.univ.sup fun i : Fin N ↦
        (Finset.univ.filter fun k : Fin N ↦ (S k).1 = (S i).1).card := by
  rw [typeMaxRowSum_empiricalJointType_table, tableMaxRowSum_contingencyTable]

/-- On `Bool × Bool`, the maximum of the diagonal total `T (true, true) + T (false, false)` and
the antidiagonal total `T (true, false) + T (false, true)`. -/
noncomputable def boolDiagAntidiagMax (T : (Bool × Bool) →₀ ℕ) : ℕ :=
  max (T (true, true) + T (false, false)) (T (true, false) + T (false, true))

/-- Definitional unfolding of `boolDiagAntidiagMax`. -/
theorem boolDiagAntidiagMax_def (T : (Bool × Bool) →₀ ℕ) :
    boolDiagAntidiagMax T =
      max (T (true, true) + T (false, false)) (T (true, false) + T (false, true)) := by
  rfl

/-- `boolDiagAntidiagMax` is invariant under `Finsupp.mapDomain (Equiv.prodCongr σ τ)` on
`Bool × Bool`. -/
theorem boolDiagAntidiagMax_mapDomain_prodCongr (T : (Bool × Bool) →₀ ℕ)
    (σ τ : Equiv.Perm Bool) :
    boolDiagAntidiagMax (T.mapDomain (Equiv.prodCongr σ τ)) = boolDiagAntidiagMax T := by
  have hσ : σ.symm true ≠ σ.symm false := σ.symm.injective.ne (by decide)
  have hτ : τ.symm true ≠ τ.symm false := τ.symm.injective.ne (by decide)
  simp only [boolDiagAntidiagMax_def, Finsupp.mapDomain_equiv_apply]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
  cases hσt : σ.symm true <;> cases hσf : σ.symm false <;>
    cases hτt : τ.symm true <;> cases hτf : τ.symm false <;>
    simp_all <;> omega

/-- `boolDiagAntidiagMax` is invariant under `tableRelabelEquiv` on `Bool × Bool`. -/
theorem boolDiagAntidiagMax_eq_of_tableRelabelEquiv {T₁ T₂ : (Bool × Bool) →₀ ℕ}
    (h : tableRelabelEquiv T₁ T₂) : boolDiagAntidiagMax T₁ = boolDiagAntidiagMax T₂ := by
  rcases h with ⟨σ, τ, rfl⟩
  exact (boolDiagAntidiagMax_mapDomain_prodCongr T₁ σ τ).symm

/-- The `Bool × Bool` diagonal/antidiagonal maximum descended to `EmpiricalJointType Bool Bool`. -/
noncomputable def empiricalBoolDiagAntidiagMax : EmpiricalJointType Bool Bool → ℕ :=
  Quotient.lift boolDiagAntidiagMax fun _ _ h ↦ boolDiagAntidiagMax_eq_of_tableRelabelEquiv h

/-- Evaluation of `empiricalBoolDiagAntidiagMax` on a quotient representative. -/
@[simp]
theorem empiricalBoolDiagAntidiagMax_mk (T : (Bool × Bool) →₀ ℕ) :
    empiricalBoolDiagAntidiagMax (Quotient.mk (tableRelabelSetoid Bool Bool) T) =
      boolDiagAntidiagMax T := by
  rfl

/-- Evaluation of `boolDiagAntidiagMax` on `contingencyTable S` for `S : Fin N → Bool × Bool`. -/
theorem boolDiagAntidiagMax_contingencyTable {N : ℕ} (S : Fin N → Bool × Bool) :
    boolDiagAntidiagMax (contingencyTable S) =
      max (Finset.univ.filter fun k : Fin N ↦ (S k).1 = (S k).2).card
        (Finset.univ.filter fun k : Fin N ↦ (S k).1 ≠ (S k).2).card := by
  rw [boolDiagAntidiagMax_def, contingencyTable_apply, contingencyTable_apply,
    contingencyTable_apply, contingencyTable_apply]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;>
    cases h₁ : (S k).1 <;> cases h₂ : (S k).2 <;> simp [Prod.ext_iff, h₁, h₂]

/-- Evaluation of `empiricalBoolDiagAntidiagMax` on `empiricalJointType S` as
`boolDiagAntidiagMax (contingencyTable S)`. -/
theorem empiricalBoolDiagAntidiagMax_empiricalJointType_table {N : ℕ}
    (S : Fin N → Bool × Bool) :
    empiricalBoolDiagAntidiagMax (empiricalJointType S) =
      boolDiagAntidiagMax (contingencyTable S) := by
  rfl

/-- Evaluation of `empiricalBoolDiagAntidiagMax (empiricalJointType S)` as the maximum of
diagonal and antidiagonal sample counts. -/
theorem empiricalBoolDiagAntidiagMax_empiricalJointType {N : ℕ} (S : Fin N → Bool × Bool) :
    empiricalBoolDiagAntidiagMax (empiricalJointType S) =
      max (Finset.univ.filter fun k : Fin N ↦ (S k).1 = (S k).2).card
        (Finset.univ.filter fun k : Fin N ↦ (S k).1 ≠ (S k).2).card :=
  boolDiagAntidiagMax_contingencyTable S

end TypeInvariants

end Papers.arxiv_2508_05469
