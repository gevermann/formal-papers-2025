module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasin Manurangsi, Raghu Meka, "Tight Lower
   Bound for Multicolor Discrepancy", arXiv:2504.18489, https://arxiv.org/abs/2504.18489, DOI:
   https://doi.org/10.46298/theoretics.26.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Group Fair Division of Indivisible Goods and Proportionality-to-Discrepancy Lemma

Formalization of the group fair division model, approximate fairness notions ($\mathrm{EF}c$,
$\mathrm{PROP}c$, and $\mathrm{CD}_k c$), worst-case fairness thresholds ($c^{\mathrm{EF}}$,
$c^{\mathrm{PROP}}$, and $c^{\mathrm{CD}}_k$), and the proportionality-to-discrepancy lemma for
complementary agents from Section 4 of Pasin Manurangsi and Raghu Meka, *Tight Lower Bound for
Multicolor Discrepancy* (`arXiv:2504.18489`).

## Main declarations

- `FairDivision.bundleUtility`: additive utility $\sum_{g \in S} u(g)$ of a finite bundle of goods,
  with evaluation, monotonicity, nonnegativity, set-difference, and equivalence-transport lemmas.
- `FairDivision.IsBundlePartition`: partition of a type of goods into $k$ pairwise disjoint finite
  bundles (allowing empty bundles), together with union, cardinality-sum, utility-sum, pigeonhole
  empty-bundle, and equivalence/permutation-transport lemmas.
- `FairDivision.IsEFAllocation`, `FairDivision.IsPROPAllocation`,
  `FairDivision.IsConsensusDivAllocation`: approximate fairness predicates $\mathrm{EF}c$,
  $\mathrm{PROP}c$, and $\mathrm{CD}_k c$ for $k$-bundle allocations, together with threshold
  monotonicity, equivalence and group-permutation transport, consensus-to-EF specialization, and
  `FairDivision.IsEFAllocation.isPROPAllocation`.
- `FairDivision.IsEFBound`, `FairDivision.IsPROPBound`, `FairDivision.IsCDBound`: universal
  existence predicates over all finite good sets, their equivalence with quantifying over all
  `Fintype` carriers (`FairDivision.isEFBound_iff_forall_fintype`,
  `FairDivision.isPROPBound_iff_forall_fintype`, `FairDivision.isCDBound_iff_forall_fintype`), and
  worst-case thresholds `FairDivision.cEF`, `FairDivision.cPROP`, `FairDivision.cCD`.
- `FairDivision.one_le_of_isPROPBound`, `FairDivision.one_le_of_isEFBound`,
  `FairDivision.one_le_of_isCDBound`: single-good lower bounds showing $1 \le c$ whenever $2 \le k$
  and groups are nonempty.
- `FairDivision.bundleUtility_univ_div_sub_eq_sum`,
  `FairDivision.abs_bundleUtility_sub_univ_div_eq_abs_sum`,
  `FairDivision.abs_sub_bundleUtility_div_le_of_isPROPAllocation_complement`: discrepancy sum
  rewrites and the complementary-agent proportionality-to-discrepancy bound.
- Non-vacuity and sharpness witnesses on `Fin 2` and `Fin 1`, including exact cut-and-choose
  evaluations `cEF ![1, 1] = 1`, `cPROP ![1, 1] = 1`, and `cCD 2 1 = 1`.

## Source correspondence

- `content.tex`, Section 4 (`sec:group-fair`, lines 99–109):
  `FairDivision.bundleUtility`, `FairDivision.IsBundlePartition`, `FairDivision.IsEFAllocation`,
  `FairDivision.IsPROPAllocation`, `FairDivision.IsConsensusDivAllocation`,
  `FairDivision.IsEFBound`, `FairDivision.IsPROPBound`, `FairDivision.IsCDBound`,
  `FairDivision.cEF`, `FairDivision.cPROP`, `FairDivision.cCD`,
  `FairDivision.cEF_comp_perm`, `FairDivision.cPROP_comp_perm`.
- `content.tex`, Section 4.2 (`sec:group-fair`, line 237,
  every $\mathrm{EF}c$ allocation is $\mathrm{PROP}c$):
  `FairDivision.IsEFAllocation.isPROPAllocation`, `FairDivision.IsEFBound.isPROPBound`,
  `FairDivision.cPROP_le_cEF`.
- `content.tex`, Section 4.2, Lemma `lem:prop-to-disc`
  (lines 178–202, 220, 240; note minor `.tex` prose typos writing $A_g$ for $A_k$ on line 181 and
  $u(g) = 1 - u(g)$ for $u(g) = 1 - u'(g)$ on line 178):
  `FairDivision.bundleUtility_univ_div_sub_eq_sum`,
  `FairDivision.abs_bundleUtility_sub_univ_div_eq_abs_sum`,
  `FairDivision.abs_sub_bundleUtility_div_le_of_isPROPAllocation_complement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace FairDivision

/-! ### Additive bundle utilities -/

section BundleUtility

variable {G : Type*}

/-- Additive utility $\sum_{g \in S} u(g)$ assigned to a finite bundle $S$ of goods by an item
utility function $u : G \to \mathbb{R}$. -/
def bundleUtility (u : G → ℝ) (S : Finset G) : ℝ := ∑ g ∈ S, u g
lemma bundleUtility_def (u : G → ℝ) : bundleUtility u = fun S ↦ ∑ g ∈ S, u g := rfl
lemma bundleUtility_apply (u : G → ℝ) (S : Finset G) : bundleUtility u S = ∑ g ∈ S, u g := rfl
@[simp, grind =] lemma bundleUtility_empty (u : G → ℝ) : bundleUtility u ∅ = 0 := by
  simp [bundleUtility_apply]
@[simp, grind =] lemma bundleUtility_singleton (u : G → ℝ) (g : G) : bundleUtility u {g} = u g := by
  simp [bundleUtility_apply]

/-- Constant per-item utility $c$ evaluates on a bundle $S$ to $|S| \cdot c$. -/
lemma bundleUtility_const (c : ℝ) (S : Finset G) :
    bundleUtility (fun _ ↦ c) S = (S.card : ℝ) * c := by simp [bundleUtility_apply]
@[simp] lemma bundleUtility_const_zero (S : Finset G) :
    bundleUtility (fun _ ↦ (0 : ℝ)) S = 0 := by simp [bundleUtility_apply]
@[simp] lemma bundleUtility_one (S : Finset G) :
    bundleUtility (fun _ ↦ (1 : ℝ)) S = (S.card : ℝ) := by simp [bundleUtility_apply]

/-- Linearity of `bundleUtility` with respect to pointwise subtraction of item utilities. -/
lemma bundleUtility_sub (u₁ u₂ : G → ℝ) (S : Finset G) :
    bundleUtility (fun g ↦ u₁ g - u₂ g) S = bundleUtility u₁ S - bundleUtility u₂ S := by
  simp [bundleUtility_apply, Finset.sum_sub_distrib]

/-- For complementary item utility $g \mapsto 1 - u(g)$, the utility of $S$ is $|S| - u(S)$. -/
lemma bundleUtility_one_sub (u : G → ℝ) (S : Finset G) :
    bundleUtility (fun g ↦ 1 - u g) S = (S.card : ℝ) - bundleUtility u S := by
  rw [bundleUtility_sub, bundleUtility_one]

/-- Additivity of `bundleUtility` across disjoint finite bundles. -/
lemma bundleUtility_union_disjoint [DecidableEq G] (u : G → ℝ) {S T : Finset G} (h : Disjoint S T) :
    bundleUtility u (S ∪ T) = bundleUtility u S + bundleUtility u T := by
  simp [bundleUtility_apply, Finset.sum_union h]

/-- Removing a subset $B \subseteq S$ subtracts `bundleUtility u B` from `bundleUtility u S`. -/
lemma bundleUtility_sdiff [DecidableEq G] (u : G → ℝ) {S B : Finset G} (hB : B ⊆ S) :
    bundleUtility u (S \ B) = bundleUtility u S - bundleUtility u B := by
  rw [bundleUtility_apply, bundleUtility_apply, bundleUtility_apply, Finset.sum_sdiff_eq_sub hB]

/-- For arbitrary finite sets $S, B$, `bundleUtility u (S \ B)` equals
`bundleUtility u S - bundleUtility u (S ∩ B)`. -/
lemma bundleUtility_sdiff_eq_sub_inter [DecidableEq G] (u : G → ℝ) (S B : Finset G) :
    bundleUtility u (S \ B) = bundleUtility u S - bundleUtility u (S ∩ B) := by
  have h := bundleUtility_union_disjoint u (Finset.disjoint_sdiff_inter S B)
  rw [Finset.sdiff_union_inter] at h; linarith

/-- Under nonnegative item utilities, `bundleUtility` is nonnegative on every bundle. -/
lemma bundleUtility_nonneg {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) (S : Finset G) :
    0 ≤ bundleUtility u S := Finset.sum_nonneg fun g _ ↦ hu g

/-- Under nonnegative item utilities, `bundleUtility` is monotone with respect to inclusion. -/
lemma bundleUtility_mono {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) {S T : Finset G} (hST : S ⊆ T) :
    bundleUtility u S ≤ bundleUtility u T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun g _ _ ↦ hu g

/-- Under nonnegative item utilities, removing any finite set $B$ decreases utility by at most
`bundleUtility u B`. -/
lemma bundleUtility_sub_le_sdiff [DecidableEq G] {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) (S B : Finset G) :
    bundleUtility u S - bundleUtility u B ≤ bundleUtility u (S \ B) := by
  rw [bundleUtility_sdiff_eq_sub_inter]
  linarith [bundleUtility_mono hu (Finset.inter_subset_right (s₁ := S) (s₂ := B))]

/-- When every item has utility at most $1$, the utility of any bundle $S$ is at most $|S|$. -/
lemma bundleUtility_le_card {u : G → ℝ} (hu : ∀ g, u g ≤ 1) (S : Finset G) :
    bundleUtility u S ≤ (S.card : ℝ) := (Finset.sum_le_sum fun g _ ↦ hu g).trans_eq (by simp)

/-- Transport of `bundleUtility` along an equivalence of good types. -/
lemma bundleUtility_map_equiv {G₂ : Type*} (e : G ≃ G₂) (u : G₂ → ℝ) (S : Finset G) :
    bundleUtility u (S.map e.toEmbedding) = bundleUtility (fun g ↦ u (e g)) S := by
  simp [bundleUtility_apply]

end BundleUtility

/-! ### Bundle partitions -/

section BundlePartition
variable {G : Type*} {k : ℕ}

/-- An allocation $A : \mathrm{Fin}\ k \to \mathrm{Finset}\ G$ is a bundle partition of $G$ if its
bundles are pairwise disjoint and every good belongs to some bundle (empty bundles allowed). -/
def IsBundlePartition (A : Fin k → Finset G) : Prop :=
  (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂)) ∧ ∀ g : G, ∃ i : Fin k, g ∈ A i
lemma isBundlePartition_def (A : Fin k → Finset G) :
    IsBundlePartition A =
      ((∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂)) ∧ ∀ g : G, ∃ i : Fin k, g ∈ A i) := rfl
@[simp, grind =] lemma isBundlePartition_iff {A : Fin k → Finset G} :
    IsBundlePartition A ↔
      (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂)) ∧ ∀ g : G, ∃ i : Fin k, g ∈ A i :=
  Iff.rfl

/-- Distinct bundles of a bundle partition are disjoint. -/
lemma IsBundlePartition.disjoint {A : Fin k → Finset G} (hA : IsBundlePartition A)
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) : Disjoint (A i₁) (A i₂) := hA.1 i₁ i₂ hne
/-- Every good belongs to at least one bundle of a bundle partition. -/
lemma IsBundlePartition.exists_mem {A : Fin k → Finset G} (hA : IsBundlePartition A) (g : G) :
    ∃ i : Fin k, g ∈ A i := hA.2 g

/-- Each good belongs to a unique bundle of a bundle partition. -/
lemma IsBundlePartition.eq_of_mem {A : Fin k → Finset G} (hA : IsBundlePartition A)
    {i₁ i₂ : Fin k} {g : G} (h₁ : g ∈ A i₁) (h₂ : g ∈ A i₂) : i₁ = i₂ := by
  by_contra hne; exact Finset.disjoint_left.mp (hA.disjoint hne) h₁ h₂

/-- In a bundle partition on a finite type $G$, any bundle $A_{i'}$ with $i' \ne i$ lies in
$G \setminus A_i$. -/
lemma IsBundlePartition.subset_sdiff_of_ne [Fintype G] [DecidableEq G] {A : Fin k → Finset G}
    (hA : IsBundlePartition A) {i i' : Fin k} (hne : i' ≠ i) : A i' ⊆ Finset.univ \ A i :=
  fun g hg ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, Finset.disjoint_left.mp (hA.disjoint hne) hg⟩

/-- The indexed union of all bundles in a bundle partition of a finite type $G$ is `Finset.univ`. -/
lemma IsBundlePartition.biUnion_univ_eq_univ [Fintype G] [DecidableEq G] {A : Fin k → Finset G}
    (hA : IsBundlePartition A) : Finset.univ.biUnion A = Finset.univ := by
  ext g; simp [hA.exists_mem g]

/-- The cardinalities of the bundles in a bundle partition sum to `Fintype.card G`. -/
lemma IsBundlePartition.sum_card_eq [Fintype G] {A : Fin k → Finset G} (hA : IsBundlePartition A) :
    ∑ i : Fin k, (A i).card = Fintype.card G := by
  classical
  have hcard : (Finset.univ.biUnion A).card = ∑ i : Fin k, (A i).card :=
    Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ hA.disjoint hne
  rw [hA.biUnion_univ_eq_univ, Finset.card_univ] at hcard
  exact hcard.symm

/-- Bundle utilities across a bundle partition sum to `bundleUtility u Finset.univ`. -/
lemma IsBundlePartition.sum_bundleUtility_eq [Fintype G] {A : Fin k → Finset G}
    (hA : IsBundlePartition A) (u : G → ℝ) :
    ∑ i : Fin k, bundleUtility u (A i) = bundleUtility u Finset.univ := by
  classical
  have hsum : bundleUtility u (Finset.univ.biUnion A) = ∑ i : Fin k, bundleUtility u (A i) := by
    simp only [bundleUtility_apply]
    exact Finset.sum_biUnion fun i₁ _ i₂ _ hne ↦ hA.disjoint hne
  rw [hA.biUnion_univ_eq_univ] at hsum
  exact hsum.symm

/-- Whenever $|G| < k$, every bundle partition of $G$ assigns the empty bundle to some group. -/
lemma IsBundlePartition.exists_eq_empty_of_card_lt [Fintype G] {A : Fin k → Finset G}
    (hA : IsBundlePartition A) (hcard : Fintype.card G < k) : ∃ i : Fin k, A i = ∅ := by
  by_contra! hne
  have hle : k ≤ ∑ i : Fin k, (A i).card := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Finset.one_le_card.mpr (hne i)
  have hsum := hA.sum_card_eq
  omega

/-- Transport of a bundle partition along an equivalence $e : G \simeq G_2$ of good types. -/
lemma IsBundlePartition.equiv_transfer {G₂ : Type*} {A : Fin k → Finset G}
    (hA : IsBundlePartition A) (e : G ≃ G₂) :
    IsBundlePartition (fun i ↦ (A i).map e.toEmbedding) := by
  refine ⟨fun i₁ i₂ hne ↦ Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_, fun g ↦ ?_⟩
  · rw [Finset.mem_map_equiv] at hg₁ hg₂
    exact Finset.disjoint_left.mp (hA.disjoint hne) hg₁ hg₂
  · obtain ⟨i, hi⟩ := hA.exists_mem (e.symm g)
    exact ⟨i, Finset.mem_map.mpr ⟨e.symm g, hi, e.apply_symm_apply g⟩⟩

/-- Reindexing the $k$ groups by a permutation preserves `IsBundlePartition`. -/
lemma IsBundlePartition.comp_perm {A : Fin k → Finset G} (hA : IsBundlePartition A)
    (σ : Equiv.Perm (Fin k)) : IsBundlePartition (A ∘ σ) := by
  refine ⟨fun i₁ i₂ hne ↦ hA.disjoint (σ.injective.ne hne), fun g ↦ ?_⟩
  obtain ⟨i, hi⟩ := hA.exists_mem g
  exact ⟨σ.symm i, by simpa using hi⟩

end BundlePartition

/-! ### Group fairness predicates ($\mathrm{EF}c$, $\mathrm{PROP}c$, and $\mathrm{CD}_k c$) -/

section FairnessPredicates

/-- An allocation $A$ is envy-free up to $c$ goods ($\mathrm{EF}c$) if for all $i, i' \in [k]$ and
$j \in [n_i]$, there exists $B \subseteq G$ with $|B| \le c$ and
$u^{(i, j)}(A_{i'} \setminus B) \le u^{(i, j)}(A_i)$. -/
def IsEFAllocation {G : Type*} {k : ℕ} (sizes : Fin k → ℕ)
    (u : ∀ i : Fin k, Fin (sizes i) → G → ℝ) (A : Fin k → Finset G) (c : ℕ) : Prop := by
  classical
  exact ∀ i i' : Fin k, ∀ j : Fin (sizes i), ∃ B : Finset G,
    B.card ≤ c ∧ bundleUtility (u i j) (A i' \ B) ≤ bundleUtility (u i j) (A i)
lemma isEFAllocation_def {G : Type*} [DecidableEq G] {k : ℕ} (sizes : Fin k → ℕ)
    (u : ∀ i : Fin k, Fin (sizes i) → G → ℝ) (A : Fin k → Finset G) (c : ℕ) :
    IsEFAllocation sizes u A c = (∀ i i' : Fin k, ∀ j : Fin (sizes i), ∃ B : Finset G,
      B.card ≤ c ∧ bundleUtility (u i j) (A i' \ B) ≤ bundleUtility (u i j) (A i)) := by
  unfold IsEFAllocation; convert rfl
@[simp, grind =] lemma isEFAllocation_iff {G : Type*} [DecidableEq G] {k : ℕ}
    {sizes : Fin k → ℕ} {u : ∀ i : Fin k, Fin (sizes i) → G → ℝ} {A : Fin k → Finset G} {c : ℕ} :
    IsEFAllocation sizes u A c ↔ ∀ i i' : Fin k, ∀ j : Fin (sizes i), ∃ B : Finset G,
      B.card ≤ c ∧ bundleUtility (u i j) (A i' \ B) ≤ bundleUtility (u i j) (A i) := by
  rw [isEFAllocation_def]

/-- An allocation $A$ is proportional up to $c$ goods ($\mathrm{PROP}c$) if for all $i \in [k]$ and
$j \in [n_i]$, there exists $B \subseteq G \setminus A_i$ with $|B| \le c$ and
$u^{(i, j)}(G) / k - u^{(i, j)}(B) \le u^{(i, j)}(A_i)$. -/
def IsPROPAllocation {G : Type*} [Fintype G] {k : ℕ} (sizes : Fin k → ℕ)
    (u : ∀ i : Fin k, Fin (sizes i) → G → ℝ) (A : Fin k → Finset G) (c : ℕ) : Prop := by
  classical
  exact ∀ i : Fin k, ∀ j : Fin (sizes i), ∃ B : Finset G, B ⊆ Finset.univ \ A i ∧ B.card ≤ c ∧
    bundleUtility (u i j) Finset.univ / (k : ℝ) - bundleUtility (u i j) B ≤
      bundleUtility (u i j) (A i)
lemma isPROPAllocation_def {G : Type*} [Fintype G] [DecidableEq G] {k : ℕ} (sizes : Fin k → ℕ)
    (u : ∀ i : Fin k, Fin (sizes i) → G → ℝ) (A : Fin k → Finset G) (c : ℕ) :
    IsPROPAllocation sizes u A c = (∀ i : Fin k, ∀ j : Fin (sizes i), ∃ B : Finset G,
      B ⊆ Finset.univ \ A i ∧ B.card ≤ c ∧
        bundleUtility (u i j) Finset.univ / (k : ℝ) - bundleUtility (u i j) B ≤
          bundleUtility (u i j) (A i)) := by unfold IsPROPAllocation; convert rfl
@[simp, grind =] lemma isPROPAllocation_iff {G : Type*} [Fintype G] [DecidableEq G] {k : ℕ}
    {sizes : Fin k → ℕ} {u : ∀ i : Fin k, Fin (sizes i) → G → ℝ} {A : Fin k → Finset G} {c : ℕ} :
    IsPROPAllocation sizes u A c ↔ ∀ i : Fin k, ∀ j : Fin (sizes i), ∃ B : Finset G,
      B ⊆ Finset.univ \ A i ∧ B.card ≤ c ∧
        bundleUtility (u i j) Finset.univ / (k : ℝ) - bundleUtility (u i j) B ≤
          bundleUtility (u i j) (A i) := by rw [isPROPAllocation_def]

/-- An allocation $A$ is a consensus $1/k$-division up to $c$ goods ($\mathrm{CD}_k c$) for $n$
agents if for all $i, i' \in [k]$ and $a \in [n]$, there exists $B \subseteq G$ with $|B| \le c$
and $u_a(A_{i'} \setminus B) \le u_a(A_i)$. -/
def IsConsensusDivAllocation {G : Type*} (k n : ℕ)
    (u : Fin n → G → ℝ) (A : Fin k → Finset G) (c : ℕ) : Prop := by
  classical
  exact ∀ i i' : Fin k, ∀ a : Fin n, ∃ B : Finset G,
    B.card ≤ c ∧ bundleUtility (u a) (A i' \ B) ≤ bundleUtility (u a) (A i)
lemma isConsensusDivAllocation_def {G : Type*} [DecidableEq G] (k n : ℕ)
    (u : Fin n → G → ℝ) (A : Fin k → Finset G) (c : ℕ) :
    IsConsensusDivAllocation k n u A c = (∀ i i' : Fin k, ∀ a : Fin n, ∃ B : Finset G,
      B.card ≤ c ∧ bundleUtility (u a) (A i' \ B) ≤ bundleUtility (u a) (A i)) := by
  unfold IsConsensusDivAllocation; convert rfl
@[simp, grind =] lemma isConsensusDivAllocation_iff {G : Type*} [DecidableEq G] {k n : ℕ}
    {u : Fin n → G → ℝ} {A : Fin k → Finset G} {c : ℕ} :
    IsConsensusDivAllocation k n u A c ↔ ∀ i i' : Fin k, ∀ a : Fin n, ∃ B : Finset G,
      B.card ≤ c ∧ bundleUtility (u a) (A i' \ B) ≤ bundleUtility (u a) (A i) := by
  rw [isConsensusDivAllocation_def]

/-- Monotonicity of `IsEFAllocation` in the relaxation parameter $c$. -/
lemma IsEFAllocation.mono {G : Type*} {k : ℕ} {sizes : Fin k → ℕ}
    {u : ∀ i : Fin k, Fin (sizes i) → G → ℝ} {A : Fin k → Finset G} {c₁ c₂ : ℕ}
    (h : IsEFAllocation sizes u A c₁) (hc : c₁ ≤ c₂) : IsEFAllocation sizes u A c₂ := by
  classical
  rw [isEFAllocation_iff] at h ⊢
  exact fun i i' j ↦ (h i i' j).imp fun _ ⟨hB, hu⟩ ↦ ⟨hB.trans hc, hu⟩

/-- Monotonicity of `IsPROPAllocation` in the relaxation parameter $c$. -/
lemma IsPROPAllocation.mono {G : Type*} [Fintype G] {k : ℕ} {sizes : Fin k → ℕ}
    {u : ∀ i : Fin k, Fin (sizes i) → G → ℝ} {A : Fin k → Finset G} {c₁ c₂ : ℕ}
    (h : IsPROPAllocation sizes u A c₁) (hc : c₁ ≤ c₂) : IsPROPAllocation sizes u A c₂ := by
  classical
  rw [isPROPAllocation_iff] at h ⊢
  exact fun i j ↦ (h i j).imp fun _ ⟨hsub, hB, hu⟩ ↦ ⟨hsub, hB.trans hc, hu⟩

/-- Monotonicity of `IsConsensusDivAllocation` in the relaxation parameter $c$. -/
lemma IsConsensusDivAllocation.mono {G : Type*} {k n : ℕ}
    {u : Fin n → G → ℝ} {A : Fin k → Finset G} {c₁ c₂ : ℕ}
    (h : IsConsensusDivAllocation k n u A c₁) (hc : c₁ ≤ c₂) :
    IsConsensusDivAllocation k n u A c₂ := by
  classical
  rw [isConsensusDivAllocation_iff] at h ⊢
  exact fun i i' a ↦ (h i i' a).imp fun _ ⟨hB, hu⟩ ↦ ⟨hB.trans hc, hu⟩

private lemma map_sdiff_toEmbedding {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂]
    (e : G₁ ≃ G₂) (S B : Finset G₁) :
    (S \ B).map e.toEmbedding = S.map e.toEmbedding \ B.map e.toEmbedding := by
  ext g; simp only [Finset.mem_map_equiv, Finset.mem_sdiff]

/-- Transport of `IsEFAllocation` along an equivalence $e : G_1 \simeq G_2$ of good types. -/
lemma IsEFAllocation.equiv_transfer {G₁ G₂ : Type*} {k : ℕ} {sizes : Fin k → ℕ}
    {u : ∀ i : Fin k, Fin (sizes i) → G₂ → ℝ} {A : Fin k → Finset G₁} {c : ℕ}
    (e : G₁ ≃ G₂) (h : IsEFAllocation sizes (fun i j g ↦ u i j (e g)) A c) :
    IsEFAllocation sizes u (fun i ↦ (A i).map e.toEmbedding) c := by
  classical
  rw [isEFAllocation_iff] at h ⊢
  intro i i' j
  obtain ⟨B, hB, hu⟩ := h i i' j
  refine ⟨B.map e.toEmbedding, by simpa using hB, ?_⟩
  rwa [← map_sdiff_toEmbedding, bundleUtility_map_equiv, bundleUtility_map_equiv]

/-- Transport of `IsPROPAllocation` along an equivalence $e : G_1 \simeq G_2$ of finite good
types. -/
lemma IsPROPAllocation.equiv_transfer {G₁ G₂ : Type*} [Fintype G₁] [Fintype G₂] {k : ℕ}
    {sizes : Fin k → ℕ} {u : ∀ i : Fin k, Fin (sizes i) → G₂ → ℝ} {A : Fin k → Finset G₁}
    {c : ℕ} (e : G₁ ≃ G₂) (h : IsPROPAllocation sizes (fun i j g ↦ u i j (e g)) A c) :
    IsPROPAllocation sizes u (fun i ↦ (A i).map e.toEmbedding) c := by
  classical
  rw [isPROPAllocation_iff] at h ⊢
  intro i j
  obtain ⟨B, hsub, hB, hu⟩ := h i j
  have huniv : (Finset.univ : Finset G₁).map e.toEmbedding = Finset.univ := by ext g; simp
  refine ⟨B.map e.toEmbedding, fun g hg ↦ ?_, by simpa using hB, ?_⟩
  · rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ g, ?_⟩
    rw [Finset.mem_map_equiv] at hg ⊢
    exact (Finset.mem_sdiff.mp (hsub hg)).2
  · rwa [← huniv, bundleUtility_map_equiv, bundleUtility_map_equiv, bundleUtility_map_equiv]

/-- Transport of `IsConsensusDivAllocation` along an equivalence $e : G_1 \simeq G_2$ of good
types. -/
lemma IsConsensusDivAllocation.equiv_transfer {G₁ G₂ : Type*} {k n : ℕ}
    {u : Fin n → G₂ → ℝ} {A : Fin k → Finset G₁} {c : ℕ}
    (e : G₁ ≃ G₂) (h : IsConsensusDivAllocation k n (fun a g ↦ u a (e g)) A c) :
    IsConsensusDivAllocation k n u (fun i ↦ (A i).map e.toEmbedding) c := by
  classical
  rw [isConsensusDivAllocation_iff] at h ⊢
  intro i i' a
  obtain ⟨B, hB, hu⟩ := h i i' a
  refine ⟨B.map e.toEmbedding, by simpa using hB, ?_⟩
  rwa [← map_sdiff_toEmbedding, bundleUtility_map_equiv, bundleUtility_map_equiv]

/-- Group-permutation invariance of `IsEFAllocation` along $\sigma \in S_k$. -/
lemma IsEFAllocation.comp_perm {G : Type*} {k : ℕ} {sizes : Fin k → ℕ}
    {u : ∀ i : Fin k, Fin (sizes i) → G → ℝ} {A : Fin k → Finset G} {c : ℕ}
    (h : IsEFAllocation sizes u A c) (σ : Equiv.Perm (Fin k)) :
    IsEFAllocation (sizes ∘ σ) (fun i ↦ u (σ i)) (A ∘ σ) c := by
  classical
  rw [isEFAllocation_iff] at h ⊢; exact fun i i' j ↦ h (σ i) (σ i') j

/-- Group-permutation invariance of `IsPROPAllocation` along $\sigma \in S_k$. -/
lemma IsPROPAllocation.comp_perm {G : Type*} [Fintype G] {k : ℕ} {sizes : Fin k → ℕ}
    {u : ∀ i : Fin k, Fin (sizes i) → G → ℝ} {A : Fin k → Finset G} {c : ℕ}
    (h : IsPROPAllocation sizes u A c) (σ : Equiv.Perm (Fin k)) :
    IsPROPAllocation (sizes ∘ σ) (fun i ↦ u (σ i)) (A ∘ σ) c := by
  classical
  rw [isPROPAllocation_iff] at h ⊢; exact fun i j ↦ h (σ i) j

/-- Group-permutation invariance of `IsConsensusDivAllocation` along $\sigma \in S_k$. -/
lemma IsConsensusDivAllocation.comp_perm {G : Type*} {k n : ℕ}
    {u : Fin n → G → ℝ} {A : Fin k → Finset G} {c : ℕ}
    (h : IsConsensusDivAllocation k n u A c) (σ : Equiv.Perm (Fin k)) :
    IsConsensusDivAllocation k n u (A ∘ σ) c := by
  classical
  rw [isConsensusDivAllocation_iff] at h ⊢; exact fun i i' a ↦ h (σ i) (σ i') a

/-- Every consensus $1/k$-division up to $c$ goods induces an $\mathrm{EF}c$ allocation for any
indexing of grouped agents into $[n]$. -/
lemma IsConsensusDivAllocation.isEFAllocation {G : Type*} {k n : ℕ} {sizes : Fin k → ℕ}
    {u : Fin n → G → ℝ} {A : Fin k → Finset G} {c : ℕ}
    (h : IsConsensusDivAllocation k n u A c) (f : ∀ i : Fin k, Fin (sizes i) → Fin n) :
    IsEFAllocation sizes (fun i j ↦ u (f i j)) A c := by
  classical
  rw [isConsensusDivAllocation_iff] at h; rw [isEFAllocation_iff]
  exact fun i i' j ↦ h i i' (f i j)

/-- Every $\mathrm{EF}c$ bundle partition under nonnegative additive utilities is also
$\mathrm{PROP}c$: choosing $B^* \subseteq G \setminus A_i$ to maximize utility among subsets of
cardinality $\min(c, |G \setminus A_i|)$ bounds $u^{(i, j)}(A_{i'}) \le u^{(i, j)}(A_i) +
u^{(i, j)}(B^*)$ for every group $i' \in [k]$. -/
theorem IsEFAllocation.isPROPAllocation {G : Type*} [Fintype G] {k : ℕ} {sizes : Fin k → ℕ}
    {u : ∀ i : Fin k, Fin (sizes i) → G → ℝ} {A : Fin k → Finset G} {c : ℕ}
    (hEF : IsEFAllocation sizes u A c) (hA : IsBundlePartition A)
    (hu : ∀ i j g, 0 ≤ u i j g) : IsPROPAllocation sizes u A c := by
  classical
  rw [isEFAllocation_iff] at hEF; rw [isPROPAllocation_iff]
  intro i j
  let R : Finset G := Finset.univ \ A i
  let r : ℕ := min c R.card
  obtain ⟨Bstar, hBstar_mem, hBstar_max⟩ := Finset.exists_max_image (R.powersetCard r)
    (bundleUtility (u i j)) (Finset.powersetCard_nonempty.mpr (Nat.min_le_right c R.card))
  obtain ⟨hBstar_sub, hBstar_card⟩ := Finset.mem_powersetCard.mp hBstar_mem
  refine ⟨Bstar, hBstar_sub, hBstar_card.trans_le (Nat.min_le_left c R.card), ?_⟩
  have hbound : ∀ i' : Fin k,
      bundleUtility (u i j) (A i') ≤ bundleUtility (u i j) (A i) + bundleUtility (u i j) Bstar := by
    intro i'
    by_cases h_eq : i' = i
    · rw [h_eq]; linarith [bundleUtility_nonneg (hu i j) Bstar]
    · obtain ⟨B, hB_card, hB_ef⟩ := hEF i i' j
      let T : Finset G := A i' ∩ B
      have hTR : T ⊆ R := Finset.inter_subset_left.trans (hA.subset_sdiff_of_ne h_eq)
      have hdiff : r - T.card ≤ (R \ T).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTR]
        have hrR : r ≤ R.card := Nat.min_le_right c R.card; omega
      obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hdiff
      have hT_le_r : T.card ≤ r := le_min
        ((Finset.card_le_card Finset.inter_subset_right).trans hB_card) (Finset.card_le_card hTR)
      have hS_mem : T ∪ U ∈ R.powersetCard r := Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset hTR (hU_sub.trans Finset.sdiff_subset), by
          rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hU_sub), hU_card]
          omega⟩
      have hT_le : bundleUtility (u i j) T ≤ bundleUtility (u i j) Bstar :=
        (bundleUtility_mono (hu i j) Finset.subset_union_left).trans (hBstar_max (T ∪ U) hS_mem)
      linarith [bundleUtility_sdiff_eq_sub_inter (u i j) (A i') B]
  have hsum : bundleUtility (u i j) Finset.univ ≤
      (k : ℝ) * (bundleUtility (u i j) (A i) + bundleUtility (u i j) Bstar) :=
    (hA.sum_bundleUtility_eq (u i j)).symm.trans_le
      ((Finset.sum_le_sum fun i' _ ↦ hbound i').trans_eq (by simp))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr i.pos
  have hdiv : bundleUtility (u i j) Finset.univ / (k : ℝ) ≤
      bundleUtility (u i j) (A i) + bundleUtility (u i j) Bstar :=
    (div_le_iff₀ hk_pos).mpr (by linarith)
  linarith

end FairnessPredicates

/-! ### Worst-case fairness thresholds -/

section WorstCaseThresholds

/-- `IsEFBound sizes c` asserts that for every $m \in \mathbb{N}$ and all nonnegative additive
utilities on `Fin m`, an $\mathrm{EF}c$ bundle partition exists. -/
def IsEFBound {k : ℕ} (sizes : Fin k → ℕ) (c : ℕ) : Prop :=
  ∀ (m : ℕ) (u : ∀ i : Fin k, Fin (sizes i) → Fin m → ℝ), (∀ i j g, 0 ≤ u i j g) →
    ∃ A : Fin k → Finset (Fin m), IsBundlePartition A ∧ IsEFAllocation sizes u A c
lemma isEFBound_def {k : ℕ} (sizes : Fin k → ℕ) (c : ℕ) :
    IsEFBound sizes c = (∀ (m : ℕ) (u : ∀ i : Fin k, Fin (sizes i) → Fin m → ℝ),
      (∀ i j g, 0 ≤ u i j g) →
        ∃ A : Fin k → Finset (Fin m), IsBundlePartition A ∧ IsEFAllocation sizes u A c) := rfl
@[simp, grind =] lemma isEFBound_iff {k : ℕ} {sizes : Fin k → ℕ} {c : ℕ} :
    IsEFBound sizes c ↔ ∀ (m : ℕ) (u : ∀ i : Fin k, Fin (sizes i) → Fin m → ℝ),
      (∀ i j g, 0 ≤ u i j g) →
        ∃ A : Fin k → Finset (Fin m), IsBundlePartition A ∧ IsEFAllocation sizes u A c := Iff.rfl

/-- `IsPROPBound sizes c` asserts that for every $m \in \mathbb{N}$ and all nonnegative additive
utilities on `Fin m`, a $\mathrm{PROP}c$ bundle partition exists. -/
def IsPROPBound {k : ℕ} (sizes : Fin k → ℕ) (c : ℕ) : Prop :=
  ∀ (m : ℕ) (u : ∀ i : Fin k, Fin (sizes i) → Fin m → ℝ), (∀ i j g, 0 ≤ u i j g) →
    ∃ A : Fin k → Finset (Fin m), IsBundlePartition A ∧ IsPROPAllocation sizes u A c
lemma isPROPBound_def {k : ℕ} (sizes : Fin k → ℕ) (c : ℕ) :
    IsPROPBound sizes c = (∀ (m : ℕ) (u : ∀ i : Fin k, Fin (sizes i) → Fin m → ℝ),
      (∀ i j g, 0 ≤ u i j g) →
        ∃ A : Fin k → Finset (Fin m), IsBundlePartition A ∧ IsPROPAllocation sizes u A c) := rfl
@[simp, grind =] lemma isPROPBound_iff {k : ℕ} {sizes : Fin k → ℕ} {c : ℕ} :
    IsPROPBound sizes c ↔ ∀ (m : ℕ) (u : ∀ i : Fin k, Fin (sizes i) → Fin m → ℝ),
      (∀ i j g, 0 ≤ u i j g) →
        ∃ A : Fin k → Finset (Fin m), IsBundlePartition A ∧ IsPROPAllocation sizes u A c := Iff.rfl

/-- `IsCDBound k n c` asserts that for every $m \in \mathbb{N}$ and all nonnegative additive
utilities for $n$ agents on `Fin m`, a $\mathrm{CD}_k c$ bundle partition exists. -/
def IsCDBound (k n c : ℕ) : Prop :=
  ∀ (m : ℕ) (u : Fin n → Fin m → ℝ), (∀ a g, 0 ≤ u a g) →
    ∃ A : Fin k → Finset (Fin m), IsBundlePartition A ∧ IsConsensusDivAllocation k n u A c
lemma isCDBound_def (k n c : ℕ) :
    IsCDBound k n c = (∀ (m : ℕ) (u : Fin n → Fin m → ℝ), (∀ a g, 0 ≤ u a g) →
      ∃ A : Fin k → Finset (Fin m),
        IsBundlePartition A ∧ IsConsensusDivAllocation k n u A c) := rfl
@[simp, grind =] lemma isCDBound_iff {k n c : ℕ} :
    IsCDBound k n c ↔ ∀ (m : ℕ) (u : Fin n → Fin m → ℝ), (∀ a g, 0 ≤ u a g) →
      ∃ A : Fin k → Finset (Fin m),
        IsBundlePartition A ∧ IsConsensusDivAllocation k n u A c := Iff.rfl

/-- Quantifying $\mathrm{EF}c$ existence over `Fin m` is equivalent to quantifying over all finite
types `G : Type`. -/
theorem isEFBound_iff_forall_fintype {k : ℕ} {sizes : Fin k → ℕ} {c : ℕ} :
    IsEFBound sizes c ↔
      ∀ (G : Type) [Fintype G] (u : ∀ i : Fin k, Fin (sizes i) → G → ℝ),
        (∀ i j g, 0 ≤ u i j g) →
          ∃ A : Fin k → Finset G, IsBundlePartition A ∧ IsEFAllocation sizes u A c := by
  refine ⟨fun h G _ u hu ↦ ?_, fun h m u hu ↦ h (Fin m) u hu⟩
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  obtain ⟨A, hA, hEF⟩ := h (Fintype.card G) (fun i j g ↦ u i j (e g)) fun i j g ↦ hu i j (e g)
  exact ⟨fun i ↦ (A i).map e.toEmbedding, hA.equiv_transfer e, hEF.equiv_transfer e⟩

/-- Quantifying $\mathrm{PROP}c$ existence over `Fin m` is equivalent to quantifying over all finite
types `G : Type`. -/
theorem isPROPBound_iff_forall_fintype {k : ℕ} {sizes : Fin k → ℕ} {c : ℕ} :
    IsPROPBound sizes c ↔
      ∀ (G : Type) [Fintype G] (u : ∀ i : Fin k, Fin (sizes i) → G → ℝ),
        (∀ i j g, 0 ≤ u i j g) →
          ∃ A : Fin k → Finset G, IsBundlePartition A ∧ IsPROPAllocation sizes u A c := by
  refine ⟨fun h G _ u hu ↦ ?_, fun h m u hu ↦ h (Fin m) u hu⟩
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  obtain ⟨A, hA, hPR⟩ := h (Fintype.card G) (fun i j g ↦ u i j (e g)) fun i j g ↦ hu i j (e g)
  exact ⟨fun i ↦ (A i).map e.toEmbedding, hA.equiv_transfer e, hPR.equiv_transfer e⟩

/-- Quantifying $\mathrm{CD}_k c$ existence over `Fin m` is equivalent to quantifying over all
finite types `G : Type`. -/
theorem isCDBound_iff_forall_fintype {k n c : ℕ} :
    IsCDBound k n c ↔
      ∀ (G : Type) [Fintype G] (u : Fin n → G → ℝ), (∀ a g, 0 ≤ u a g) →
        ∃ A : Fin k → Finset G, IsBundlePartition A ∧ IsConsensusDivAllocation k n u A c := by
  refine ⟨fun h G _ u hu ↦ ?_, fun h m u hu ↦ h (Fin m) u hu⟩
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  obtain ⟨A, hA, hCD⟩ := h (Fintype.card G) (fun a g ↦ u a (e g)) fun a g ↦ hu a (e g)
  exact ⟨fun i ↦ (A i).map e.toEmbedding, hA.equiv_transfer e, hCD.equiv_transfer e⟩

/-- Worst-case envy-freeness threshold $c^{\mathrm{EF}}(n_1, \dots, n_k)$. -/
noncomputable def cEF {k : ℕ} (sizes : Fin k → ℕ) : ℕ := sInf {c : ℕ | IsEFBound sizes c}
lemma cEF_def {k : ℕ} (sizes : Fin k → ℕ) : cEF sizes = sInf {c : ℕ | IsEFBound sizes c} := rfl

/-- Worst-case proportionality threshold $c^{\mathrm{PROP}}(n_1, \dots, n_k)$. -/
noncomputable def cPROP {k : ℕ} (sizes : Fin k → ℕ) : ℕ := sInf {c : ℕ | IsPROPBound sizes c}
lemma cPROP_def {k : ℕ} (sizes : Fin k → ℕ) :
    cPROP sizes = sInf {c : ℕ | IsPROPBound sizes c} := rfl

/-- Worst-case consensus $1/k$-division threshold $c^{\mathrm{CD}}_k(n)$. -/
noncomputable def cCD (k n : ℕ) : ℕ := sInf {c : ℕ | IsCDBound k n c}
lemma cCD_def (k n : ℕ) : cCD k n = sInf {c : ℕ | IsCDBound k n c} := rfl

/-- Monotonicity of `IsEFBound` in the threshold $c$. -/
lemma isEFBound_mono {k : ℕ} {sizes : Fin k → ℕ} {c₁ c₂ : ℕ}
    (h : IsEFBound sizes c₁) (hc : c₁ ≤ c₂) : IsEFBound sizes c₂ :=
  fun m u hu ↦ (h m u hu).imp fun _ ⟨hA, hEF⟩ ↦ ⟨hA, hEF.mono hc⟩

/-- Monotonicity of `IsPROPBound` in the threshold $c$. -/
lemma isPROPBound_mono {k : ℕ} {sizes : Fin k → ℕ} {c₁ c₂ : ℕ}
    (h : IsPROPBound sizes c₁) (hc : c₁ ≤ c₂) : IsPROPBound sizes c₂ :=
  fun m u hu ↦ (h m u hu).imp fun _ ⟨hA, hPR⟩ ↦ ⟨hA, hPR.mono hc⟩

/-- Monotonicity of `IsCDBound` in the threshold $c$. -/
lemma isCDBound_mono {k n c₁ c₂ : ℕ} (h : IsCDBound k n c₁) (hc : c₁ ≤ c₂) : IsCDBound k n c₂ :=
  fun m u hu ↦ (h m u hu).imp fun _ ⟨hA, hCD⟩ ↦ ⟨hA, hCD.mono hc⟩

/-- Every universal $\mathrm{EF}c$ bound is also a universal $\mathrm{PROP}c$ bound. -/
lemma IsEFBound.isPROPBound {k : ℕ} {sizes : Fin k → ℕ} {c : ℕ} (h : IsEFBound sizes c) :
    IsPROPBound sizes c :=
  fun m u hu ↦ (h m u hu).imp fun _ ⟨hA, hEF⟩ ↦ ⟨hA, hEF.isPROPAllocation hA hu⟩

/-- Every universal $\mathrm{CD}_k c$ bound for $n = \sum_i n_i$ agents implies `IsEFBound`. -/
lemma IsCDBound.isEFBound {k n c : ℕ} {sizes : Fin k → ℕ} (h : IsCDBound k n c)
    (hsum : ∑ i : Fin k, sizes i = n) : IsEFBound sizes c := by
  intro m u hu
  let e : (Σ i : Fin k, Fin (sizes i)) ≃ Fin n := Fintype.equivOfCardEq (by simp [hsum])
  let uFlat : Fin n → Fin m → ℝ := fun a g ↦ u (e.symm a).1 (e.symm a).2 g
  obtain ⟨A, hA, hCD⟩ := h m uFlat fun a g ↦ hu (e.symm a).1 (e.symm a).2 g
  have hEF := hCD.isEFAllocation fun i j ↦ e ⟨i, j⟩
  have hu_eq : (fun i (j : Fin (sizes i)) ↦ uFlat (e ⟨i, j⟩)) = u := by
    ext i j g; dsimp [uFlat]; rw [e.symm_apply_apply]
  exact ⟨A, hA, hu_eq ▸ hEF⟩

private lemma perm_pullback_eq {G : Type*} {k : ℕ} (sizes : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) (u : ∀ i : Fin k, Fin ((sizes ∘ σ) i) → G → ℝ) :
    (fun i ↦ (fun i' (j' : Fin (sizes i')) ↦
      u (σ.symm i') (Fin.cast (by simp) j')) (σ i)) = u := by
  let uNat : Fin k → ℕ → G → ℝ := fun i m g ↦
    if hm : m < sizes (σ i) then u i ⟨m, hm⟩ g else 0
  have huNat : ∀ (i : Fin k) (j : Fin ((sizes ∘ σ) i)) (g : G), u i j g = uNat i j.val g := by
    intro i j g; simp [uNat]
  ext i j g; dsimp only
  rw [huNat, huNat, Fin.val_cast, σ.symm_apply_apply]

/-- Group-permutation invariance of `IsEFBound`. -/
lemma isEFBound_comp_perm_iff {k : ℕ} (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (c : ℕ) :
    IsEFBound (sizes ∘ σ) c ↔ IsEFBound sizes c := by
  have fwd : ∀ {s : Fin k → ℕ} (τ : Equiv.Perm (Fin k)),
      IsEFBound s c → IsEFBound (s ∘ τ) c := fun {s} τ h m u hu ↦ by
    obtain ⟨A, hA, hEF⟩ := h m (fun i j ↦ u (τ.symm i) (Fin.cast (by simp) j))
      fun i j g ↦ hu (τ.symm i) (Fin.cast (by simp) j) g
    have hEF' := hEF.comp_perm τ; rw [perm_pullback_eq s τ u] at hEF'
    exact ⟨A ∘ τ, hA.comp_perm τ, hEF'⟩
  refine ⟨fun h ↦ ?_, fwd σ⟩
  have h' := fwd σ.symm h
  rwa [(by ext i; simp : (sizes ∘ σ) ∘ σ.symm = sizes)] at h'

/-- Group-permutation invariance of `IsPROPBound`. -/
lemma isPROPBound_comp_perm_iff {k : ℕ} (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (c : ℕ) :
    IsPROPBound (sizes ∘ σ) c ↔ IsPROPBound sizes c := by
  have fwd : ∀ {s : Fin k → ℕ} (τ : Equiv.Perm (Fin k)),
      IsPROPBound s c → IsPROPBound (s ∘ τ) c := fun {s} τ h m u hu ↦ by
    obtain ⟨A, hA, hPR⟩ := h m (fun i j ↦ u (τ.symm i) (Fin.cast (by simp) j))
      fun i j g ↦ hu (τ.symm i) (Fin.cast (by simp) j) g
    have hPR' := hPR.comp_perm τ; rw [perm_pullback_eq s τ u] at hPR'
    exact ⟨A ∘ τ, hA.comp_perm τ, hPR'⟩
  refine ⟨fun h ↦ ?_, fwd σ⟩
  have h' := fwd σ.symm h
  rwa [(by ext i; simp : (sizes ∘ σ) ∘ σ.symm = sizes)] at h'

/-- The threshold $c^{\mathrm{EF}}(n_1, \dots, n_k)$ is invariant under permuting the $k$ groups. -/
theorem cEF_comp_perm {k : ℕ} (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    cEF (sizes ∘ σ) = cEF sizes := by
  rw [cEF_def, cEF_def]; congr 1; ext c; exact isEFBound_comp_perm_iff sizes σ c

/-- The threshold $c^{\mathrm{PROP}}(n_1, \dots, n_k)$ is invariant under permuting the $k$
groups. -/
theorem cPROP_comp_perm {k : ℕ} (sizes : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    cPROP (sizes ∘ σ) = cPROP sizes := by
  rw [cPROP_def, cPROP_def]; congr 1; ext c; exact isPROPBound_comp_perm_iff sizes σ c

section SInfWrappers
variable {k n : ℕ} {sizes : Fin k → ℕ}

/-- If an $\mathrm{EF}c$ threshold exists, `cEF sizes` itself satisfies `IsEFBound`. -/
lemma isEFBound_cEF (hne : {c : ℕ | IsEFBound sizes c}.Nonempty) : IsEFBound sizes (cEF sizes) :=
  Nat.sInf_mem hne
/-- `cEF sizes` is at most any valid $\mathrm{EF}c$ bound $c$. -/
lemma cEF_le_of_isEFBound {c : ℕ} (h : IsEFBound sizes c) : cEF sizes ≤ c := Nat.sInf_le h
lemma cEF_le_iff (hne : {c : ℕ | IsEFBound sizes c}.Nonempty) {c : ℕ} :
    cEF sizes ≤ c ↔ IsEFBound sizes c :=
  ⟨fun hle ↦ isEFBound_mono (isEFBound_cEF hne) hle, cEF_le_of_isEFBound⟩
lemma lt_cEF_iff (hne : {c : ℕ | IsEFBound sizes c}.Nonempty) {c : ℕ} :
    c < cEF sizes ↔ ¬ IsEFBound sizes c := by rw [← not_le, cEF_le_iff hne]
lemma le_cEF_iff (hne : {c : ℕ | IsEFBound sizes c}.Nonempty) {b : ℕ} :
    b ≤ cEF sizes ↔ ∀ c : ℕ, IsEFBound sizes c → b ≤ c :=
  ⟨fun hb _ hc ↦ hb.trans (cEF_le_of_isEFBound hc), fun hall ↦ hall _ (isEFBound_cEF hne)⟩

/-- If a $\mathrm{PROP}c$ threshold exists, `cPROP sizes` itself satisfies `IsPROPBound`. -/
lemma isPROPBound_cPROP (hne : {c : ℕ | IsPROPBound sizes c}.Nonempty) :
    IsPROPBound sizes (cPROP sizes) := Nat.sInf_mem hne
/-- `cPROP sizes` is at most any valid $\mathrm{PROP}c$ bound $c$. -/
lemma cPROP_le_of_isPROPBound {c : ℕ} (h : IsPROPBound sizes c) : cPROP sizes ≤ c := Nat.sInf_le h
lemma cPROP_le_iff (hne : {c : ℕ | IsPROPBound sizes c}.Nonempty) {c : ℕ} :
    cPROP sizes ≤ c ↔ IsPROPBound sizes c :=
  ⟨fun hle ↦ isPROPBound_mono (isPROPBound_cPROP hne) hle, cPROP_le_of_isPROPBound⟩
lemma lt_cPROP_iff (hne : {c : ℕ | IsPROPBound sizes c}.Nonempty) {c : ℕ} :
    c < cPROP sizes ↔ ¬ IsPROPBound sizes c := by rw [← not_le, cPROP_le_iff hne]
lemma le_cPROP_iff (hne : {c : ℕ | IsPROPBound sizes c}.Nonempty) {b : ℕ} :
    b ≤ cPROP sizes ↔ ∀ c : ℕ, IsPROPBound sizes c → b ≤ c :=
  ⟨fun hb _ hc ↦ hb.trans (cPROP_le_of_isPROPBound hc),
    fun hall ↦ hall _ (isPROPBound_cPROP hne)⟩

/-- If a $\mathrm{CD}_k c$ threshold exists, `cCD k n` itself satisfies `IsCDBound`. -/
lemma isCDBound_cCD (hne : {c : ℕ | IsCDBound k n c}.Nonempty) : IsCDBound k n (cCD k n) :=
  Nat.sInf_mem hne
/-- `cCD k n` is at most any valid $\mathrm{CD}_k c$ bound $c$. -/
lemma cCD_le_of_isCDBound {c : ℕ} (h : IsCDBound k n c) : cCD k n ≤ c := Nat.sInf_le h
lemma cCD_le_iff (hne : {c : ℕ | IsCDBound k n c}.Nonempty) {c : ℕ} :
    cCD k n ≤ c ↔ IsCDBound k n c :=
  ⟨fun hle ↦ isCDBound_mono (isCDBound_cCD hne) hle, cCD_le_of_isCDBound⟩
lemma lt_cCD_iff (hne : {c : ℕ | IsCDBound k n c}.Nonempty) {c : ℕ} :
    c < cCD k n ↔ ¬ IsCDBound k n c := by rw [← not_le, cCD_le_iff hne]
lemma le_cCD_iff (hne : {c : ℕ | IsCDBound k n c}.Nonempty) {b : ℕ} :
    b ≤ cCD k n ↔ ∀ c : ℕ, IsCDBound k n c → b ≤ c :=
  ⟨fun hb _ hc ↦ hb.trans (cCD_le_of_isCDBound hc), fun hall ↦ hall _ (isCDBound_cCD hne)⟩

/-- Whenever a finite $\mathrm{EF}$ bound exists, $c^{\mathrm{PROP}}(n_1, \dots, n_k) \le
c^{\mathrm{EF}}(n_1, \dots, n_k)$. -/
lemma cPROP_le_cEF (hne : {c : ℕ | IsEFBound sizes c}.Nonempty) : cPROP sizes ≤ cEF sizes :=
  cPROP_le_of_isPROPBound (isEFBound_cEF hne).isPROPBound

/-- Whenever a finite $\mathrm{CD}_k$ bound exists for $n = \sum_i n_i$ agents,
$c^{\mathrm{EF}}(n_1, \dots, n_k) \le c^{\mathrm{CD}}_k(n)$. -/
lemma cEF_le_cCD (hne : {c : ℕ | IsCDBound k n c}.Nonempty) (hsum : ∑ i : Fin k, sizes i = n) :
    cEF sizes ≤ cCD k n :=
  cEF_le_of_isEFBound ((isCDBound_cCD hne).isEFBound hsum)

end SInfWrappers

/-- For $k = 1$ group, allocating all goods to the unique group is $\mathrm{CD}_1 0$. -/
lemma isCDBound_one_zero (n : ℕ) : IsCDBound 1 n 0 := fun _ _ _ ↦
  ⟨fun _ ↦ Finset.univ, ⟨fun i₁ i₂ hne ↦ (hne (Subsingleton.elim i₁ i₂)).elim,
    fun g ↦ ⟨0, Finset.mem_univ g⟩⟩, by
    rw [isConsensusDivAllocation_iff]; intro i i' _a
    obtain rfl : i = i' := Subsingleton.elim i i'; exact ⟨∅, le_rfl, by simp⟩⟩
/-- For $k = 1$ group, `IsEFBound sizes 0` holds unconditionally. -/
lemma isEFBound_zero_of_eq_one (sizes : Fin 1 → ℕ) : IsEFBound sizes 0 :=
  (isCDBound_one_zero (sizes 0)).isEFBound (by simp)
/-- For $k = 1$ group, `IsPROPBound sizes 0` holds unconditionally. -/
lemma isPROPBound_zero_of_eq_one (sizes : Fin 1 → ℕ) : IsPROPBound sizes 0 :=
  (isEFBound_zero_of_eq_one sizes).isPROPBound
@[simp] lemma cCD_one_eq_zero (n : ℕ) : cCD 1 n = 0 :=
  Nat.eq_zero_of_le_zero (cCD_le_of_isCDBound (isCDBound_one_zero n))
@[simp] lemma cEF_eq_zero_of_eq_one (sizes : Fin 1 → ℕ) : cEF sizes = 0 :=
  Nat.eq_zero_of_le_zero (cEF_le_of_isEFBound (isEFBound_zero_of_eq_one sizes))
@[simp] lemma cPROP_eq_zero_of_eq_one (sizes : Fin 1 → ℕ) : cPROP sizes = 0 :=
  Nat.eq_zero_of_le_zero (cPROP_le_of_isPROPBound (isPROPBound_zero_of_eq_one sizes))

/-- Single-good lower bound for $\mathrm{PROP}c$: if $2 \le k$ and every group has at least one
agent, no partition of a single good with unit utilities can be $\mathrm{PROP}0$, so $1 \le c$. -/
theorem one_le_of_isPROPBound {k : ℕ} {sizes : Fin k → ℕ} {c : ℕ} (hk : 2 ≤ k)
    (hsizes : ∀ i : Fin k, 1 ≤ sizes i) (h : IsPROPBound sizes c) : 1 ≤ c := by
  by_contra hc; obtain rfl : c = 0 := by omega
  obtain ⟨A, hA, hPR⟩ := h 1 (fun _ _ _ ↦ 1) (fun _ _ _ ↦ zero_le_one)
  obtain ⟨i, hi_empty⟩ := hA.exists_eq_empty_of_card_lt (by simp; omega)
  rw [isPROPAllocation_iff] at hPR
  obtain ⟨B, _, hB_card, hB_ineq⟩ := hPR i ⟨0, hsizes i⟩
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB_card), hi_empty] at hB_ineq
  simp only [bundleUtility_one, Finset.card_univ, Fintype.card_fin, Nat.cast_one,
    bundleUtility_empty, sub_zero] at hB_ineq
  have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  linarith

/-- Single-good lower bound for $\mathrm{EF}c$: if $2 \le k$ and every group is nonempty, any
universal $\mathrm{EF}c$ bound satisfies $1 \le c$. -/
theorem one_le_of_isEFBound {k : ℕ} {sizes : Fin k → ℕ} {c : ℕ} (hk : 2 ≤ k)
    (hsizes : ∀ i : Fin k, 1 ≤ sizes i) (h : IsEFBound sizes c) : 1 ≤ c :=
  one_le_of_isPROPBound hk hsizes h.isPROPBound

/-- Single-good lower bound for $\mathrm{CD}_k c$: if $2 \le k$ and $1 \le n$, any universal
$\mathrm{CD}_k c$ bound satisfies $1 \le c$. -/
theorem one_le_of_isCDBound {k n c : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (h : IsCDBound k n c) :
    1 ≤ c := by
  by_contra hc; obtain rfl : c = 0 := by omega
  obtain ⟨A, hA, hCD⟩ := h 1 (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
  obtain ⟨i, hi_empty⟩ := hA.exists_eq_empty_of_card_lt (by simp; omega)
  obtain ⟨i', hi'_mem⟩ := hA.exists_mem (0 : Fin 1)
  rw [isConsensusDivAllocation_iff] at hCD
  obtain ⟨B, hB_card, hB_ineq⟩ := hCD i i' ⟨0, hn⟩
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB_card), Finset.sdiff_empty, hi_empty,
    bundleUtility_empty, bundleUtility_one] at hB_ineq
  exact (not_lt_of_ge hB_ineq) (by exact_mod_cast Finset.one_le_card.mpr ⟨0, hi'_mem⟩)

end WorstCaseThresholds

/-! ### Proportionality-to-discrepancy lemma for complementary agents (`lem:prop-to-disc`) -/

section PropToDiscrepancy

/-- Rewrites the proportionality shortfall $u(G) / k - u(S)$ as the weighted discrepancy inner
product $\sum_{g \in G} u(g) \cdot (1 / k - \mathbf{1}_{g \in S})$. -/
lemma bundleUtility_univ_div_sub_eq_sum {G : Type*} [Fintype G] [DecidableEq G] (v : G → ℝ)
    (S : Finset G) (k : ℕ) :
    bundleUtility v Finset.univ / (k : ℝ) - bundleUtility v S =
      ∑ g : G, v g * (1 / (k : ℝ) - if g ∈ S then 1 else 0) := by
  have hS : ∑ g : G, v g * (if g ∈ S then (1 : ℝ) else 0) = bundleUtility v S := by
    simp [bundleUtility_apply, mul_ite]
  calc
    bundleUtility v Finset.univ / (k : ℝ) - bundleUtility v S
      = (∑ g : G, v g) * (1 / (k : ℝ)) - ∑ g : G, v g * (if g ∈ S then 1 else 0) := by
          rw [bundleUtility_apply, div_eq_mul_one_div, hS]
    _ = ∑ g : G, (v g * (1 / (k : ℝ)) - v g * (if g ∈ S then 1 else 0)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    _ = ∑ g : G, v g * (1 / (k : ℝ) - if g ∈ S then 1 else 0) :=
          Finset.sum_congr rfl fun g _ ↦ by ring

/-- Absolute-value form of `bundleUtility_univ_div_sub_eq_sum`:
$|u(S) - u(G)/k| = |\sum_{g \in G} u(g) \cdot (1/k - \mathbf{1}_{g \in S})|$. -/
lemma abs_bundleUtility_sub_univ_div_eq_abs_sum {G : Type*} [Fintype G] [DecidableEq G]
    (v : G → ℝ) (S : Finset G) (k : ℕ) :
    |bundleUtility v S - bundleUtility v Finset.univ / (k : ℝ)| =
      |∑ g : G, v g * (1 / (k : ℝ) - if g ∈ S then 1 else 0)| := by
  rw [abs_sub_comm, bundleUtility_univ_div_sub_eq_sum]

/-- Proportionality-to-discrepancy bound for complementary agents: if $A$ is a $\mathrm{PROP}c$
allocation and group $i$ contains two agents $j, j'$ with item utilities in $[0, 1]$ satisfying
$u^{(i, j')}(g) = 1 - u^{(i, j)}(g)$ for all $g \in G$, then
$|u^{(i, j)}(A_i) - u^{(i, j)}(G) / k| \le c + \max(0, |A_i| - |G| / k)$. -/
theorem abs_sub_bundleUtility_div_le_of_isPROPAllocation_complement {G : Type*} [Fintype G]
    {k : ℕ} {sizes : Fin k → ℕ} {u : ∀ i : Fin k, Fin (sizes i) → G → ℝ}
    {A : Fin k → Finset G} {c : ℕ} (hPROP : IsPROPAllocation sizes u A c)
    {i : Fin k} {j j' : Fin (sizes i)}
    (h0 : ∀ g : G, 0 ≤ u i j g) (h1 : ∀ g : G, u i j g ≤ 1)
    (hcomp : ∀ g : G, u i j' g = 1 - u i j g) :
    |bundleUtility (u i j) (A i) - bundleUtility (u i j) Finset.univ / (k : ℝ)| ≤
      (c : ℝ) + max 0 (((A i).card : ℝ) - (Fintype.card G : ℝ) / (k : ℝ)) := by
  classical
  rw [isPROPAllocation_iff] at hPROP
  obtain ⟨B₁, _, hB₁_card, hB₁_ineq⟩ := hPROP i j
  have hB₁_le : bundleUtility (u i j) B₁ ≤ (c : ℝ) :=
    (bundleUtility_le_card h1 B₁).trans (by exact_mod_cast hB₁_card)
  obtain ⟨B₂, _, hB₂_card, hB₂_ineq⟩ := hPROP i j'
  have h1' : ∀ g : G, u i j' g ≤ 1 := fun g ↦ by rw [hcomp g]; linarith [h0 g]
  have hB₂_le : bundleUtility (u i j') B₂ ≤ (c : ℝ) :=
    (bundleUtility_le_card h1' B₂).trans (by exact_mod_cast hB₂_card)
  have hu_eq : u i j' = fun g ↦ 1 - u i j g := funext hcomp
  have huniv' : bundleUtility (u i j') Finset.univ =
      (Fintype.card G : ℝ) - bundleUtility (u i j) Finset.univ := by
    rw [hu_eq, bundleUtility_one_sub, Finset.card_univ]
  have hAi' : bundleUtility (u i j') (A i) =
      ((A i).card : ℝ) - bundleUtility (u i j) (A i) := by rw [hu_eq, bundleUtility_one_sub]
  rw [huniv', hAi', sub_div] at hB₂_ineq
  have hmax_nonneg := le_max_left (0 : ℝ) (((A i).card : ℝ) - (Fintype.card G : ℝ) / (k : ℝ))
  have hmax_ge := le_max_right (0 : ℝ) (((A i).card : ℝ) - (Fintype.card G : ℝ) / (k : ℝ))
  rw [abs_le]; constructor <;> linarith

end PropToDiscrepancy

/-! ### Concrete non-vacuity, impossibility, and cut-and-choose witnesses -/

section Witnesses

private lemma isBundlePartition_pair_of_disjoint_union {G : Type*} [Fintype G] [DecidableEq G]
    {X Y : Finset G} (hdisj : Disjoint X Y) (hunion : X ∪ Y = Finset.univ) :
    IsBundlePartition (![X, Y] : Fin 2 → Finset G) := by
  refine ⟨fun i₁ i₂ hne ↦ ?_, fun g ↦ ?_⟩
  · fin_cases i₁ <;> fin_cases i₂
    · exact (hne rfl).elim
    · simpa using hdisj
    · simpa using hdisj.symm
    · exact (hne rfl).elim
  · rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ g) with hgX | hgY
    · exact ⟨0, hgX⟩
    · exact ⟨1, hgY⟩

/-- Concrete two-bundle partition $(\{0\}, \{1\})$ of `Fin 2`. -/
lemma isBundlePartition_two_singletons :
    IsBundlePartition (![({0} : Finset (Fin 2)), {1}] : Fin 2 → Finset (Fin 2)) :=
  isBundlePartition_pair_of_disjoint_union (by decide) (by decide)

/-- Non-vacuity witness on `Fin 2` and `sizes = ![1, 1]`: $(\{0\}, \{1\})$ achieves exact
$\mathrm{EF}0$, $\mathrm{PROP}0$, and $\mathrm{CD}_2 0$ under positive unit utilities. -/
theorem witness_fin_two_ef0_prop0_cd0 :
    let sizes : Fin 2 → ℕ := ![1, 1]
    let A : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
    IsBundlePartition A ∧ IsEFAllocation sizes (fun _ _ _ ↦ (1 : ℝ)) A 0 ∧
      IsPROPAllocation sizes (fun _ _ _ ↦ (1 : ℝ)) A 0 ∧
      IsConsensusDivAllocation 2 2 (fun _ _ ↦ (1 : ℝ)) A 0 := by
  intro sizes A
  have hEF : IsEFAllocation sizes (fun _ _ _ ↦ (1 : ℝ)) A 0 := by
    rw [isEFAllocation_iff]; intro i i' _j; refine ⟨∅, le_rfl, ?_⟩
    fin_cases i <;> fin_cases i' <;> simp [A]
  refine ⟨isBundlePartition_two_singletons, hEF,
    hEF.isPROPAllocation isBundlePartition_two_singletons (fun _ _ _ ↦ zero_le_one), ?_⟩
  rw [isConsensusDivAllocation_iff]; intro i i' _a; refine ⟨∅, le_rfl, ?_⟩
  fin_cases i <;> fin_cases i' <;> simp [A]

/-- Joint non-vacuity witness for `abs_sub_bundleUtility_div_le_of_isPROPAllocation_complement` on
`Fin 2` with $k = 2$, `sizes = ![2, 1]`, non-constant complementary utilities
$u^{(0, 0)} = (1, 0)$ and $u^{(0, 1)} = (0, 1)$, and $c = 1$. -/
theorem witness_complement_prop1_fin_two :
    let sizes : Fin 2 → ℕ := ![2, 1]
    let A : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
    let u : ∀ i : Fin 2, Fin (sizes i) → Fin 2 → ℝ := fun i j g ↦
      if i = 0 then (if j.val = 0 then (if g = 0 then 1 else 0) else (if g = 0 then 0 else 1))
      else 1
    IsBundlePartition A ∧ IsPROPAllocation sizes u A 1 ∧
      (∀ g : Fin 2, 0 ≤ u 0 ⟨0, by decide⟩ g) ∧ (∀ g : Fin 2, u 0 ⟨0, by decide⟩ g ≤ 1) ∧
      (∀ g : Fin 2, u 0 ⟨1, by decide⟩ g = 1 - u 0 ⟨0, by decide⟩ g) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  refine ⟨isBundlePartition_two_singletons, ?_, fun g ↦ by fin_cases g <;> norm_num,
    fun g ↦ by fin_cases g <;> norm_num, fun g ↦ by fin_cases g <;> norm_num⟩
  rw [isPROPAllocation_iff]; intro i j; fin_cases i
  · fin_cases j
    · refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
      rw [bundleUtility_apply, bundleUtility_apply, bundleUtility_apply, huniv]; norm_num
    · refine ⟨{1}, by decide, by simp, ?_⟩
      rw [bundleUtility_apply, bundleUtility_apply, bundleUtility_apply, huniv]; norm_num
  · refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, ?_⟩
    rw [bundleUtility_apply, bundleUtility_apply, bundleUtility_apply, huniv]; norm_num

/-- Concrete $m = 1$ impossibility for $c = 0$: on `Fin 1` with $k = 2$, `sizes = ![1, 1]`, and
unit utilities, no bundle partition is $\mathrm{EF}0$, $\mathrm{PROP}0$, or $\mathrm{CD}_2 0$. -/
theorem not_exists_fin_one_zero_fair :
    let sizes : Fin 2 → ℕ := ![1, 1]
    (¬ ∃ A : Fin 2 → Finset (Fin 1),
        IsBundlePartition A ∧ IsPROPAllocation sizes (fun _ _ _ ↦ (1 : ℝ)) A 0) ∧
    (¬ ∃ A : Fin 2 → Finset (Fin 1),
        IsBundlePartition A ∧ IsEFAllocation sizes (fun _ _ _ ↦ (1 : ℝ)) A 0) ∧
    (¬ ∃ A : Fin 2 → Finset (Fin 1),
        IsBundlePartition A ∧ IsConsensusDivAllocation 2 2 (fun _ _ ↦ (1 : ℝ)) A 0) := by
  have hnotPR : ¬ ∃ A : Fin 2 → Finset (Fin 1),
      IsBundlePartition A ∧ IsPROPAllocation (![1, 1] : Fin 2 → ℕ) (fun _ _ _ ↦ 1) A 0 := by
    rintro ⟨A, hA, hPR⟩
    obtain ⟨i, hi⟩ := hA.exists_eq_empty_of_card_lt (by decide)
    have hsizes : ∀ i' : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) i' := fun i' ↦ by fin_cases i' <;> decide
    rw [isPROPAllocation_iff] at hPR
    obtain ⟨B, _, hB_card, hB_ineq⟩ := hPR i ⟨0, hsizes i⟩
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB_card), hi] at hB_ineq
    norm_num [bundleUtility_apply] at hB_ineq
  refine ⟨hnotPR, fun ⟨A, hA, hEF⟩ ↦ hnotPR ⟨A, hA,
    hEF.isPROPAllocation hA (fun _ _ _ ↦ zero_le_one)⟩, ?_⟩
  rintro ⟨A, hA, hCD⟩
  obtain ⟨i, hi⟩ := hA.exists_eq_empty_of_card_lt (by decide)
  obtain ⟨i', hi'⟩ := hA.exists_mem (0 : Fin 1)
  rw [isConsensusDivAllocation_iff] at hCD
  obtain ⟨B, hB_card, hB_ineq⟩ := hCD i i' 0
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB_card), Finset.sdiff_empty, hi,
    bundleUtility_empty, bundleUtility_one] at hB_ineq
  exact (not_lt_of_ge hB_ineq) (by exact_mod_cast Finset.one_le_card.mpr ⟨0, hi'⟩)

private lemma exists_ef1_two_split {G : Type*} [DecidableEq G] {v : G → ℝ}
    (hv : ∀ g, 0 ≤ v g) (S : Finset G) :
    ∃ X Y : Finset G, Disjoint X Y ∧ X ∪ Y = S ∧
      (∃ b : Finset G, b.card ≤ 1 ∧ bundleUtility v (Y \ b) ≤ bundleUtility v X) ∧
      (∃ b : Finset G, b.card ≤ 1 ∧ bundleUtility v (X \ b) ≤ bundleUtility v Y) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, ∅, Finset.disjoint_empty_left _, Finset.empty_union _,
      ⟨∅, by simp, by simp⟩, ⟨∅, by simp, by simp⟩⟩
  | insert g S hg ih =>
    obtain ⟨X, Y, hdisj, hunion, ⟨b₁, hb₁_card, hb₁⟩, ⟨b₂, hb₂_card, hb₂⟩⟩ := ih
    have hgX : g ∉ X := fun hmem ↦ hg (hunion ▸ Finset.mem_union_left Y hmem)
    have hgY : g ∉ Y := fun hmem ↦ hg (hunion ▸ Finset.mem_union_right X hmem)
    by_cases hXY : bundleUtility v X ≤ bundleUtility v Y
    · refine ⟨insert g X, Y, Finset.disjoint_insert_left.mpr ⟨hgY, hdisj⟩,
        by rw [Finset.insert_union, hunion],
        ⟨b₁, hb₁_card, hb₁.trans (bundleUtility_mono hv (Finset.subset_insert g X))⟩,
        ⟨{g}, by simp, ?_⟩⟩
      rwa [(by ext x; simp; grind : insert g X \ {g} = X)]
    · push Not at hXY
      refine ⟨X, insert g Y, Finset.disjoint_insert_right.mpr ⟨hgX, hdisj⟩,
        by rw [Finset.union_insert, hunion], ⟨{g}, by simp, ?_⟩,
        ⟨b₂, hb₂_card, hb₂.trans (bundleUtility_mono hv (Finset.subset_insert g Y))⟩⟩
      rw [(by ext x; simp; grind : insert g Y \ {g} = Y)]; exact hXY.le

/-- For a single agent ($n = 1$) and $k = 2$ bundles, a $\mathrm{CD}_2 1$ partition always
exists. -/
theorem isCDBound_two_one_one : IsCDBound 2 1 1 := by
  intro m u hu
  obtain ⟨X, Y, hdisj, hunion, hXY, hYX⟩ := exists_ef1_two_split (hu 0) Finset.univ
  refine ⟨![X, Y], isBundlePartition_pair_of_disjoint_union hdisj hunion, ?_⟩
  rw [isConsensusDivAllocation_iff]; intro i i' a
  obtain rfl : a = 0 := Subsingleton.elim a 0
  fin_cases i <;> fin_cases i'
  · exact ⟨∅, Nat.zero_le 1, by simp⟩
  · simpa using hXY
  · simpa using hYX
  · exact ⟨∅, Nat.zero_le 1, by simp⟩

private lemma isEFAllocation_two_ones_of_le {G : Type*} [DecidableEq G]
    {u : ∀ i : Fin 2, Fin ((![1, 1] : Fin 2 → ℕ) i) → G → ℝ} {X Y : Finset G}
    (h0 : ∃ b : Finset G, b.card ≤ 1 ∧ bundleUtility (u 0 ⟨0, by decide⟩) (Y \ b) ≤
      bundleUtility (u 0 ⟨0, by decide⟩) X)
    (h1 : bundleUtility (u 1 ⟨0, by decide⟩) X ≤ bundleUtility (u 1 ⟨0, by decide⟩) Y) :
    IsEFAllocation (![1, 1] : Fin 2 → ℕ) u ![X, Y] 1 := by
  rw [isEFAllocation_iff]; intro i i' j; fin_cases i
  · obtain rfl : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
    fin_cases i'
    · exact ⟨∅, Nat.zero_le 1, by simp⟩
    · simpa using h0
  · obtain rfl : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
    fin_cases i'
    · exact ⟨∅, Nat.zero_le 1, by simpa using h1⟩
    · exact ⟨∅, Nat.zero_le 1, by simp⟩

/-- Cut-and-choose for two singleton groups (`sizes = ![1, 1]`): an $\mathrm{EF}1$ partition always
exists. -/
theorem isEFBound_two_ones_one : IsEFBound (![1, 1] : Fin 2 → ℕ) 1 := by
  intro m u hu
  obtain ⟨X, Y, hdisj, hunion, hXY, hYX⟩ := exists_ef1_two_split (hu 0 ⟨0, by decide⟩) Finset.univ
  by_cases h1 : bundleUtility (u 1 ⟨0, by decide⟩) Y ≤ bundleUtility (u 1 ⟨0, by decide⟩) X
  · exact ⟨![Y, X], isBundlePartition_pair_of_disjoint_union hdisj.symm
      (by rw [Finset.union_comm, hunion]), isEFAllocation_two_ones_of_le hYX h1⟩
  · push Not at h1
    exact ⟨![X, Y], isBundlePartition_pair_of_disjoint_union hdisj hunion,
      isEFAllocation_two_ones_of_le hXY h1.le⟩

/-- Exact evaluation $c^{\mathrm{CD}}_2(1) = 1$. -/
theorem cCD_two_one_eq_one : cCD 2 1 = 1 :=
  le_antisymm (cCD_le_of_isCDBound isCDBound_two_one_one)
    ((le_cCD_iff ⟨1, isCDBound_two_one_one⟩).mpr fun _ hc ↦
      one_le_of_isCDBound (by decide) (by decide) hc)

/-- Exact evaluation $c^{\mathrm{EF}}(1, 1) = 1$. -/
theorem cEF_two_ones_eq_one : cEF (![1, 1] : Fin 2 → ℕ) = 1 :=
  le_antisymm (cEF_le_of_isEFBound isEFBound_two_ones_one)
    ((le_cEF_iff ⟨1, isEFBound_two_ones_one⟩).mpr fun _ hc ↦
      one_le_of_isEFBound (by decide) (fun i ↦ by fin_cases i <;> decide) hc)

/-- Exact evaluation $c^{\mathrm{PROP}}(1, 1) = 1$. -/
theorem cPROP_two_ones_eq_one : cPROP (![1, 1] : Fin 2 → ℕ) = 1 :=
  le_antisymm (cPROP_le_of_isPROPBound isEFBound_two_ones_one.isPROPBound)
    ((le_cPROP_iff ⟨1, isEFBound_two_ones_one.isPROPBound⟩).mpr fun _ hc ↦
      one_le_of_isPROPBound (by decide) (fun i ↦ by fin_cases i <;> decide) hc)

end Witnesses

end FairDivision
