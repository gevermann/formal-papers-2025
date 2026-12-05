module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Leslie Ann Goldberg,
   Xusheng Zhang, "One-Shot Learning for k-SAT", arXiv:2502.07135,
   https://arxiv.org/abs/2502.07135, DOI: https://doi.org/10.1016/j.ic.2025.105385. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07135.Defs
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.List.Lex

/-!
# Gadget $k$-CNF Constructions and Cyclic Cover-Block Bounds

Bounded-degree $k$-CNF gadget formulas $\Psi_0, \Psi_1, \Psi_0^\pi, \Psi_1^\pi \in \Phi_{n,k,d}$
(`arXiv:2502.07135`, §4) under standard Lean axioms: cyclic/permuted batches `batchIndices` and
`permBatchIndices`, clauses `wClause`, `piClause`, `gadgetClause`, formulas `psi0Perm`, `psi1Perm`,
`psi0`, `psi1`, Hamming-gap results `claim_cover_gadget`, `lem_cover_gadget`, `lem_gadget`, and
canonical cover blocks `cor_cover_gadget`, `canonicalCoverBlocks` ($\mathcal{M}^\pi(\sigma)$).

## Source correspondence

- `arxiv_sub3.tex`: `lem: gadget` (`528–535, 656–661`),
  formula construction (`558–584, 681–696`), `lem:CoverGadget` (`589–653`), and
  `cor:CoverGadget` + Remark (`697–711`).
-/

public section

namespace Papers.arxiv_2502_07135

open Finset BooleanFunction

/-! ### 1. Cyclic and Permuted Variable Batches -/

section Batches

/-- The $i$-th cyclic batch $\Xi_i$ of `k / 2` variable indices modulo `n`. -/
def batchIndices (n k i : ℕ) : Finset (Fin n) :=
  if hn : 0 < n then (range (k / 2)).image (fun j ↦ ⟨(i + j) % n, Nat.mod_lt _ hn⟩) else ∅

/-- Definitional unfolding of `batchIndices`. -/
lemma batchIndices_def (n k i : ℕ) : batchIndices n k i =
    if hn : 0 < n then (range (k / 2)).image (fun j ↦ ⟨(i + j) % n, Nat.mod_lt _ hn⟩)
    else ∅ := by rfl

/-- Membership characterization for `batchIndices`. -/
@[simp, grind =] lemma mem_batchIndices_iff {n k i : ℕ} {x : Fin n} :
    x ∈ batchIndices n k i ↔ ∃ j < k / 2, (i + j) % n = x.val := by
  rw [batchIndices_def]; split_ifs with hn
  · exact mem_image.trans ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, mem_range.mp hj, h ▸ rfl⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨j, mem_range.mpr hj, Fin.ext h⟩⟩
  · exact absurd (Nat.zero_lt_of_lt x.isLt) hn

/-- `batchIndices n k i` depends on `i` only modulo `n`. -/
lemma batchIndices_mod (n k i : ℕ) : batchIndices n k (i % n) = batchIndices n k i := by
  ext x; simp only [mem_batchIndices_iff, Nat.mod_add_mod]

private lemma mod_eq_imp_eq_of_lt {n a b : ℕ} (hab : a ≤ b) (hba : b - a < n)
    (hmod : a % n = b % n) : a = b := by
  have hdvd : n ∣ b - a := ⟨b / n - a / n, by
    have := Nat.div_add_mod a n; have := Nat.div_add_mod b n
    have := Nat.div_le_div_right (b := b) hab (c := n); zify [hab, this]; linarith⟩
  rcases hdvd with ⟨_ | q, hq⟩ <;> [omega; have := Nat.le_mul_of_pos_right n (by omega : 0 < q + 1)]
  omega

/-- `batchIndices n k i` has exact cardinality `k / 2` whenever `k / 2 ≤ n`. -/
lemma card_batchIndices {n k i : ℕ} (hk : k / 2 ≤ n) : (batchIndices n k i).card = k / 2 := by
  rw [batchIndices_def]; split_ifs with hn
  · rw [card_image_of_injOn, card_range]; intro j₁ hj₁ j₂ hj₂ heq
    simp only [mem_coe, mem_range] at hj₁ hj₂; have hv := congrArg Fin.val heq
    rcases le_total j₁ j₂ with h | h <;>
      [have := mod_eq_imp_eq_of_lt (n := n) (Nat.add_le_add_left h i) (by omega) hv;
       have := mod_eq_imp_eq_of_lt (n := n) (Nat.add_le_add_left h i) (by omega) hv.symm] <;> omega
  · simp [show k / 2 = 0 by omega]

/-- Adjacent batches `batchIndices n k i` and `batchIndices n k (i + k / 2)` are disjoint. -/
lemma disjoint_batchIndices_add_half {n k i : ℕ} (hkn : k ≤ n) :
    Disjoint (batchIndices n k i) (batchIndices n k (i + k / 2)) := by
  rw [disjoint_left]; intro x hx₁ hx₂
  obtain ⟨j₁, hj₁, hv₁⟩ := mem_batchIndices_iff.mp hx₁
  obtain ⟨j₂, hj₂, hv₂⟩ := mem_batchIndices_iff.mp hx₂
  have := mod_eq_imp_eq_of_lt (n := n) (a := i + j₁) (b := i + (k / 2 + j₂))
    (by omega) (by omega) (by rw [hv₁, ← hv₂, add_assoc]); omega

private lemma two_mul_div_eq_mul_quot {n k : ℕ} (hk : 2 ≤ k) (hke : Even k)
    (hdvd : (k / 2) ∣ n) : n = (k / 2) * (2 * n / k) := by
  rcases hke with ⟨m, rfl⟩; obtain ⟨q, hq⟩ := by rwa [show (m + m) / 2 = m by omega] at hdvd
  rw [hq, show (m + m) / 2 = m by omega, show 2 * (m * q) = (m + m) * q by ring,
    Nat.mul_div_cancel_left q (by omega)]

private lemma two_mul_div_pos {n k : ℕ} (hk : 2 ≤ k) (hke : Even k) (hkn : k ≤ n)
    (hdvd : (k / 2) ∣ n) : 0 < 2 * n / k :=
  Nat.pos_of_ne_zero fun h ↦ by
    have := two_mul_div_eq_mul_quot hk hke hdvd; rw [h, mul_zero] at this; omega

/-- Block interval characterization of `batchIndices n k (ℓ * (k / 2))` for `ℓ < 2 * n / k`. -/
lemma mem_batchIndices_block_iff {n k ℓ : ℕ} (hk : 2 ≤ k) (hke : Even k) (hdvd : (k / 2) ∣ n)
    (hℓ : ℓ < 2 * n / k) {x : Fin n} :
    x ∈ batchIndices n k (ℓ * (k / 2)) ↔ ℓ * (k / 2) ≤ x.val ∧ x.val < (ℓ + 1) * (k / 2) := by
  have hnq := two_mul_div_eq_mul_quot hk hke hdvd
  have hbound : (ℓ + 1) * (k / 2) ≤ n :=
    (Nat.mul_le_mul_right (k / 2) hℓ).trans (by rw [mul_comm, ← hnq])
  have hadd : (ℓ + 1) * (k / 2) = ℓ * (k / 2) + k / 2 := by ring
  rw [mem_batchIndices_iff]; refine ⟨fun ⟨j, hj, hm⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦
    ⟨x.val - ℓ * (k / 2), by omega, by rw [Nat.add_sub_cancel' hlo, Nat.mod_eq_of_lt x.isLt]⟩⟩
  rw [Nat.mod_eq_of_lt (by omega)] at hm; exact ⟨hm ▸ Nat.le_add_right _ _, by omega⟩

/-- Distinct aligned blocks `batchIndices n k (ℓ * (k / 2))` (`ℓ < 2 * n / k`) are disjoint. -/
lemma disjoint_block_batchIndices {n k ℓ₁ ℓ₂ : ℕ} (hk : 2 ≤ k) (hke : Even k) (hdvd : (k / 2) ∣ n)
    (h₁ : ℓ₁ < 2 * n / k) (h₂ : ℓ₂ < 2 * n / k) (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (batchIndices n k (ℓ₁ * (k / 2))) (batchIndices n k (ℓ₂ * (k / 2))) := by
  rw [disjoint_left]; intro x hx₁ hx₂
  rw [mem_batchIndices_block_iff hk hke hdvd h₁] at hx₁
  rw [mem_batchIndices_block_iff hk hke hdvd h₂] at hx₂
  rcases lt_or_gt_of_ne hne with h | h <;>
    [have := Nat.mul_le_mul_right (k / 2) (show ℓ₁ + 1 ≤ ℓ₂ by omega);
     have := Nat.mul_le_mul_right (k / 2) (show ℓ₂ + 1 ≤ ℓ₁ by omega)] <;> omega

/-- Aligned blocks `batchIndices n k (ℓ * (k / 2))` (`ℓ < 2 * n / k`) cover `Finset.univ`. -/
lemma biUnion_block_batchIndices {n k : ℕ} (hk : 2 ≤ k) (hke : Even k) (hdvd : (k / 2) ∣ n) :
    (range (2 * n / k)).biUnion (fun ℓ ↦ batchIndices n k (ℓ * (k / 2))) = univ := by
  have hnq := two_mul_div_eq_mul_quot hk hke hdvd
  ext x; simp only [mem_biUnion, mem_range, mem_univ, iff_true]
  have hdiv : x.val / (k / 2) < 2 * n / k := Nat.div_lt_of_lt_mul (by rw [← hnq]; exact x.isLt)
  have := Nat.div_add_mod x.val (k / 2); have := Nat.mod_lt x.val (by omega : 0 < k / 2)
  refine ⟨x.val / (k / 2), hdiv, (mem_batchIndices_block_iff hk hke hdvd hdiv).mpr
    ⟨Nat.div_mul_le_self x.val (k / 2), by rw [add_mul, one_mul, mul_comm]; omega⟩⟩

/-- The permuted $i$-th batch $\Xi_i^\pi := \pi(\Xi_i)$ (`arxiv_sub3.tex:689`). -/
def permBatchIndices {n : ℕ} (π : Equiv.Perm (Fin n)) (k i : ℕ) : Finset (Fin n) :=
  (batchIndices n k i).image π

/-- Definitional unfolding of `permBatchIndices`. -/
lemma permBatchIndices_def {n : ℕ} (π : Equiv.Perm (Fin n)) (k i : ℕ) :
    permBatchIndices π k i = (batchIndices n k i).image π := by rfl

/-- Membership characterization for `permBatchIndices`. -/
@[grind =] lemma mem_permBatchIndices_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k i : ℕ} {x : Fin n} :
    x ∈ permBatchIndices π k i ↔ π.symm x ∈ batchIndices n k i := by
  rw [permBatchIndices_def, mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ by subst h; simpa using hy, fun h ↦ ⟨π.symm x, h, π.apply_symm_apply x⟩⟩

/-- `permBatchIndices` for the identity permutation equals `batchIndices`. -/
@[simp] lemma permBatchIndices_one {n : ℕ} (k i : ℕ) :
    permBatchIndices (1 : Equiv.Perm (Fin n)) k i = batchIndices n k i := by
  simp [permBatchIndices_def]

/-- `permBatchIndices π k i` depends on `i` only modulo `n`. -/
lemma permBatchIndices_mod {n : ℕ} (π : Equiv.Perm (Fin n)) (k i : ℕ) :
    permBatchIndices π k (i % n) = permBatchIndices π k i := by
  simp only [permBatchIndices_def, batchIndices_mod]

/-- `permBatchIndices π k i` has cardinality `k / 2` when `k / 2 ≤ n`. -/
lemma card_permBatchIndices {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (i : ℕ) (hk : k / 2 ≤ n) :
    (permBatchIndices π k i).card = k / 2 := by
  rw [permBatchIndices_def, card_image_of_injective _ π.injective, card_batchIndices hk]

/-- Adjacent permuted batches are disjoint when `k ≤ n`. -/
lemma disjoint_permBatchIndices_add_half {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (i : ℕ)
    (hkn : k ≤ n) : Disjoint (permBatchIndices π k i) (permBatchIndices π k (i + k / 2)) := by
  rw [disjoint_left]; intro x hx₁ hx₂; rw [mem_permBatchIndices_iff] at hx₁ hx₂
  exact disjoint_left.mp (disjoint_batchIndices_add_half hkn) hx₁ hx₂

/-- Pairwise disjointness of the aligned permuted blocks on `Finset.range (2 * n / k)`. -/
lemma pairwiseDisjoint_block_permBatchIndices {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : 2 ≤ k) (hke : Even k) (hdvd : (k / 2) ∣ n) :
    Set.PairwiseDisjoint (↑(range (2 * n / k)) : Set ℕ)
      (fun ℓ ↦ permBatchIndices π k (ℓ * (k / 2))) := by
  intro ℓ₁ h₁ ℓ₂ h₂ hne; dsimp [Function.onFun]; rw [disjoint_left]; intro x hx₁ hx₂
  rw [mem_permBatchIndices_iff] at hx₁ hx₂
  exact disjoint_left.mp (disjoint_block_batchIndices hk hke hdvd
    (mem_range.mp h₁) (mem_range.mp h₂) hne) hx₁ hx₂

/-- Aligned permuted blocks cover `Finset.univ`. -/
lemma biUnion_block_permBatchIndices {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : 2 ≤ k) (hke : Even k) (hdvd : (k / 2) ∣ n) :
    (range (2 * n / k)).biUnion (fun ℓ ↦ permBatchIndices π k (ℓ * (k / 2))) = univ := by
  ext x; simp only [mem_biUnion, mem_range, mem_univ, iff_true, mem_permBatchIndices_iff]
  have hx : π.symm x ∈ (range (2 * n / k)).biUnion (fun ℓ ↦ batchIndices n k (ℓ * (k / 2))) :=
    (biUnion_block_batchIndices hk hke hdvd).symm ▸ mem_univ _
  simpa using hx

end Batches

/-! ### 2. Gadget Clauses and Formulas $\Psi_0^\pi, \Psi_1^\pi, \Psi_0, \Psi_1$ -/

section GadgetFormulas

/-- The length-$(k/2)$ clause $W_{i, l}^\pi$ on $\Xi_i^\pi$ (`arxiv_sub3.tex:567, 691`). -/
def wClause {n : ℕ} (π : Equiv.Perm (Fin n)) (k i : ℕ) (l : Fin n) : Finset (Literal n) :=
  mkSimpleClause (permBatchIndices π k i) {l}

/-- Definitional unfolding of `wClause`. -/
lemma wClause_def {n : ℕ} (π : Equiv.Perm (Fin n)) (k i : ℕ) (l : Fin n) :
    wClause π k i l = mkSimpleClause (permBatchIndices π k i) {l} := by rfl

/-- Membership characterization for `wClause`. -/
@[grind =] lemma mem_wClause_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k i : ℕ} {l : Fin n}
    {lit : Literal n} : lit ∈ wClause π k i l ↔ (lit.polarity = true ∧ lit.var = l) ∨
      (lit.polarity = false ∧ lit.var ∈ permBatchIndices π k i \ {l}) := by
  rw [wClause_def, mem_mkSimpleClause_iff, mem_singleton]

/-- Variable set of `wClause π k i l` when `l ∈ permBatchIndices π k i`. -/
lemma clauseVars_wClause {n : ℕ} {π : Equiv.Perm (Fin n)} {k i : ℕ} {l : Fin n}
    (hl : l ∈ permBatchIndices π k i) : clauseVars (wClause π k i l) = permBatchIndices π k i := by
  rw [clauseVars_def, wClause_def, image_var_mkSimpleClause (singleton_subset_iff.mpr hl)]

/-- Evaluation of `wClause π k i l` to `false`. -/
lemma evalClause_wClause_eq_false_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k i : ℕ} {l : Fin n}
    {σ : Fin n → Bool} : evalClause (wClause π k i l) σ = false ↔
      σ l = false ∧ ∀ v ∈ permBatchIndices π k i \ {l}, σ v = true := by
  rw [wClause_def, evalClause_mkSimpleClause_eq_false_iff]; simp

/-- The all-negated length-$(k/2)$ clause $\Pi_i^\pi$ on $\Xi_i^\pi$ (`arxiv_sub3.tex:568`). -/
def piClause {n : ℕ} (π : Equiv.Perm (Fin n)) (k i : ℕ) : Finset (Literal n) :=
  mkSimpleClause (permBatchIndices π k i) ∅

/-- Definitional unfolding of `piClause`. -/
lemma piClause_def {n : ℕ} (π : Equiv.Perm (Fin n)) (k i : ℕ) :
    piClause π k i = mkSimpleClause (permBatchIndices π k i) ∅ := by rfl

/-- Membership characterization for `piClause`. -/
@[grind =] lemma mem_piClause_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k i : ℕ} {lit : Literal n} :
    lit ∈ piClause π k i ↔ lit.polarity = false ∧ lit.var ∈ permBatchIndices π k i := by
  rw [piClause_def, mem_mkSimpleClause_iff]; simp

/-- Variable set of `piClause π k i`. -/
lemma clauseVars_piClause {n : ℕ} (π : Equiv.Perm (Fin n)) (k i : ℕ) :
    clauseVars (piClause π k i) = permBatchIndices π k i := by
  rw [clauseVars_def, piClause_def, image_var_mkSimpleClause (empty_subset _)]

/-- Evaluation of `piClause π k i` to `false`. -/
lemma evalClause_piClause_eq_false_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k i : ℕ}
    {σ : Fin n → Bool} :
    evalClause (piClause π k i) σ = false ↔ ∀ v ∈ permBatchIndices π k i, σ v = true := by
  rw [piClause_def, evalClause_mkSimpleClause_eq_false_iff]; simp

/-- Evaluation of `piClause π k i` to `true`. -/
lemma evalClause_piClause_eq_true_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k i : ℕ}
    {σ : Fin n → Bool} :
    evalClause (piClause π k i) σ = true ↔ ∃ v ∈ permBatchIndices π k i, σ v = false := by
  rw [← Bool.not_eq_false, evalClause_piClause_eq_false_iff]; push Not; simp

/-- The length-$k$ gadget clause $W_{i, l}^\pi \vee \Pi_{i + k/2}^\pi$ (`arxiv_sub3.tex:570`). -/
def gadgetClause {n : ℕ} (π : Equiv.Perm (Fin n)) (k i : ℕ) (l : Fin n) : Finset (Literal n) :=
  wClause π k i l ∪ piClause π k (i + k / 2)

/-- Definitional unfolding of `gadgetClause`. -/
lemma gadgetClause_def {n : ℕ} (π : Equiv.Perm (Fin n)) (k i : ℕ) (l : Fin n) :
    gadgetClause π k i l = wClause π k i l ∪ piClause π k (i + k / 2) := by rfl

/-- Membership characterization for `gadgetClause`. -/
@[grind =] lemma mem_gadgetClause_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k i : ℕ} {l : Fin n}
    {lit : Literal n} :
    lit ∈ gadgetClause π k i l ↔ lit ∈ wClause π k i l ∨ lit ∈ piClause π k (i + k / 2) := by
  rw [gadgetClause_def, mem_union]

/-- `gadgetClause π k i l` depends on `i` only modulo `n`. -/
lemma gadgetClause_mod {n : ℕ} (π : Equiv.Perm (Fin n)) (k i : ℕ) (l : Fin n) :
    gadgetClause π k (i % n) l = gadgetClause π k i l := by
  simp only [gadgetClause_def, wClause_def, piClause_def, permBatchIndices_mod]
  congr 1; rw [← permBatchIndices_mod, Nat.mod_add_mod, permBatchIndices_mod]

/-- Variable set of `gadgetClause π k i l` when `l ∈ permBatchIndices π k i`. -/
lemma clauseVars_gadgetClause {n : ℕ} {π : Equiv.Perm (Fin n)} {k i : ℕ} {l : Fin n}
    (hl : l ∈ permBatchIndices π k i) : clauseVars (gadgetClause π k i l) =
      permBatchIndices π k i ∪ permBatchIndices π k (i + k / 2) := by
  rw [gadgetClause_def, clauseVars_def, image_union, ← clauseVars_def, ← clauseVars_def,
    clauseVars_wClause hl, clauseVars_piClause]

/-- Cardinality of `gadgetClause π k i l` equals `k`. -/
lemma card_gadgetClause {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (i : ℕ) {l : Fin n}
    (hke : Even k) (hkn : k ≤ n) (hl : l ∈ permBatchIndices π k i) :
    (gadgetClause π k i l).card = k := by
  have hdisj : Disjoint (wClause π k i l) (piClause π k (i + k / 2)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ disjoint_left.mp (disjoint_permBatchIndices_add_half π i hkn)
      (by rw [← clauseVars_wClause hl, clauseVars_def]; exact mem_image_of_mem _ h1)
      (by rw [← clauseVars_piClause π k (i + k / 2), clauseVars_def]; exact mem_image_of_mem _ h2)
  rw [gadgetClause_def, card_union_of_disjoint hdisj, wClause_def, piClause_def,
    card_mkSimpleClause (singleton_subset_iff.mpr hl), card_mkSimpleClause (empty_subset _),
    card_permBatchIndices π i (by omega), card_permBatchIndices π (i + k / 2) (by omega)]
  rcases hke with ⟨m, rfl⟩; omega

/-- Every `gadgetClause π k i l` has distinct variables. -/
lemma hasDistinctVars_gadgetClause {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (i : ℕ) {l : Fin n}
    (hkn : k ≤ n) (hl : l ∈ permBatchIndices π k i) :
    Term.HasDistinctVars (gadgetClause π k i l) := by
  rw [Term.hasDistinctVars_iff_not_hasContradictoryPair, Term.hasContradictoryPair_iff]
  rintro ⟨v, hpos, hneg⟩; rw [mem_gadgetClause_iff] at hpos hneg
  rcases hpos with hp | hp
  · rcases mem_wClause_iff.mp hp with ⟨_, rfl⟩ | ⟨hpol, _⟩
    · rcases hneg with hn | hn
      · simp [mem_wClause_iff] at hn
      · exact disjoint_left.mp (disjoint_permBatchIndices_add_half π i hkn) hl
          (mem_piClause_iff.mp hn).2
    · cases hpol
  · cases (mem_piClause_iff.mp hp).1

/-- The permuted gadget $k$-CNF formula $\Psi_0^\pi$ (`arxiv_sub3.tex:570, 693`). -/
def psi0Perm {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (_hk4 : 4 ≤ k) (hke : Even k)
    (hkn : k ≤ n) : KSATFormula n k where
  clauses := (univ : Finset (Fin n)).biUnion fun i ↦
    (permBatchIndices π k i.val).image fun l ↦ gadgetClause π k i.val l
  card_eq c hc := by
    simp only [mem_biUnion, mem_univ, true_and, mem_image] at hc
    rcases hc with ⟨i, l, hl, rfl⟩; exact card_gadgetClause π i.val hke hkn hl
  hasDistinctVars c hc := by
    simp only [mem_biUnion, mem_univ, true_and, mem_image] at hc
    rcases hc with ⟨i, l, hl, rfl⟩; exact hasDistinctVars_gadgetClause π i.val hkn hl

/-- Definitional unfolding of `(psi0Perm π k hk4 hke hkn).clauses`. -/
lemma psi0Perm_clauses {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k) (hke : Even k)
    (hkn : k ≤ n) : (psi0Perm π k hk4 hke hkn).clauses = (univ : Finset (Fin n)).biUnion fun i ↦
      (permBatchIndices π k i.val).image fun l ↦ gadgetClause π k i.val l := by rfl

/-- Every `gadgetClause π k i l` with `l ∈ permBatchIndices π k i` lies in `psi0Perm`. -/
lemma gadgetClause_mem_psi0Perm_clauses {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k)
    (hke : Even k) (hkn : k ≤ n) (i : ℕ) {l : Fin n} (hl : l ∈ permBatchIndices π k i) :
    gadgetClause π k i l ∈ (psi0Perm π k hk4 hke hkn).clauses := by
  rw [psi0Perm_clauses, mem_biUnion]
  exact ⟨⟨i % n, Nat.mod_lt i (by omega)⟩, mem_univ _,
    mem_image.mpr ⟨l, by rwa [permBatchIndices_mod], gadgetClause_mod π k i l⟩⟩

/-- The all-true assignment $\sigma^+$ satisfies $\Psi_0^\pi$. -/
theorem allTrue_satisfies_psi0Perm {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k)
    (hke : Even k) (hkn : k ≤ n) : (psi0Perm π k hk4 hke hkn).Satisfies (allTrue n) := by
  rw [KSATFormula.satisfies_iff]; intro c hc; rw [psi0Perm_clauses, mem_biUnion] at hc
  rcases hc with ⟨i, _, hc'⟩; rcases mem_image.mp hc' with ⟨l, _, rfl⟩
  rw [gadgetClause_def, evalClause_union, Bool.or_eq_true, evalClause_eq_true_iff]
  exact Or.inl ⟨Literal.mk l true, mem_wClause_iff.mpr (Or.inl ⟨rfl, rfl⟩), by simp⟩

/-- $\Psi_0^\pi$ belongs to $\Phi_{n,k,d}$ for every $d \ge k^2 / 2$ (`arxiv_sub3.tex:580, 694`). -/
theorem psi0Perm_inClass {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k) (hke : Even k)
    (hkn : k ≤ n) {d : ℕ} (hd : k ^ 2 / 2 ≤ d) : (psi0Perm π k hk4 hke hkn).InClass d := by
  rw [KSATFormula.inClass_iff]; intro v; rw [KSATFormula.varDegree_def]
  let idxSet := (range k).image fun m ↦ ((π.symm v).val + n - m) % n
  have hsub : (psi0Perm π k hk4 hke hkn).clauses.filter (fun c ↦ v ∈ clauseVars c) ⊆
      idxSet.biUnion fun i ↦ (permBatchIndices π k i).image (gadgetClause π k i) := by
    intro c hc; rw [mem_filter, psi0Perm_clauses, mem_biUnion] at hc
    rcases hc with ⟨⟨i, _, hc'⟩, hv⟩; rcases mem_image.mp hc' with ⟨l, hl, rfl⟩
    rw [clauseVars_gadgetClause hl, mem_union, mem_permBatchIndices_iff,
      mem_permBatchIndices_iff] at hv
    obtain ⟨m, hm, hmod⟩ : ∃ m < k, (i.val + m) % n = (π.symm v).val := by
      rcases hv with h | h <;> obtain ⟨j, hj, h'⟩ := mem_batchIndices_iff.mp h
      · exact ⟨j, by omega, h'⟩
      · exact ⟨k / 2 + j, by omega, by simpa [add_assoc] using h'⟩
    have hi_eq : ((π.symm v).val + n - m) % n = i.val := by
      by_cases hlt : i.val + m < n
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        rw [show (π.symm v).val + n - m = i.val + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.isLt]
      · rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)] at hmod
        rw [show (π.symm v).val + n - m = i.val by omega, Nat.mod_eq_of_lt i.isLt]
    exact mem_biUnion.mpr ⟨_, mem_image.mpr ⟨m, mem_range.mpr hm, rfl⟩,
      by rw [hi_eq]; exact mem_image.mpr ⟨l, hl, rfl⟩⟩
  have h1 := (sum_le_sum (s := idxSet) fun i _ ↦ (card_image_le (s := permBatchIndices π k i)
    (f := gadgetClause π k i)).trans_eq (card_permBatchIndices π i (by omega))).trans_eq
    (by rw [sum_const, smul_eq_mul])
  have h2 : idxSet.card ≤ k := card_image_le.trans_eq (card_range k)
  rcases hke with ⟨q, rfl⟩
  have h3 : (q + q) * ((q + q) / 2) = (q + q) ^ 2 / 2 := by
    rw [show (q + q) / 2 = q by omega, show (q + q) ^ 2 = 2 * ((q + q) * q) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (h1.trans ((Nat.mul_le_mul_right _ h2).trans (by omega))))

private lemma evalClause_image_negate_lit {n : ℕ} (c : Finset (Literal n)) (σ : Fin n → Bool) :
    evalClause (c.image Literal.negate) σ = evalClause c (fun i ↦ !σ i) := by
  have hev (l : Literal n) : l.negate.eval σ = l.eval (fun i ↦ !σ i) := by
    simp only [Literal.eval_def, Literal.var_negate, Literal.polarity_negate]
    cases σ l.var <;> cases l.polarity <;> rfl
  rw [Bool.eq_iff_iff, evalClause_eq_true_iff, evalClause_eq_true_iff]
  exact ⟨fun ⟨_, hl', h⟩ ↦ by obtain ⟨l, hl, rfl⟩ := mem_image.mp hl'; exact ⟨l, hl, hev l ▸ h⟩,
    fun ⟨l, hl, h⟩ ↦ ⟨l.negate, mem_image_of_mem _ hl, (hev l).symm ▸ h⟩⟩

/-- The dual permuted gadget $k$-CNF formula $\Psi_1^\pi$ (`arxiv_sub3.tex:577, 695`). -/
def psi1Perm {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k) (hke : Even k)
    (hkn : k ≤ n) : KSATFormula n k where
  clauses := (psi0Perm π k hk4 hke hkn).clauses.image (Finset.image Literal.negate)
  card_eq c hc := by
    rcases mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
    rw [card_image_of_injective _ (fun _ _ h ↦ by
        simpa [Literal.negate_negate] using congrArg Literal.negate h),
      (psi0Perm π k hk4 hke hkn).card_eq c₀ hc₀]
  hasDistinctVars c hc := by
    rcases mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
    have hd := (psi0Perm π k hk4 hke hkn).hasDistinctVars c₀ hc₀
    rw [Term.hasDistinctVars_iff] at hd ⊢; intro l₁ hl₁ l₂ hl₂ hvar
    rcases mem_image.mp hl₁ with ⟨l₁', hl₁', rfl⟩; rcases mem_image.mp hl₂ with ⟨l₂', hl₂', rfl⟩
    exact congrArg Literal.negate (hd l₁' hl₁' l₂' hl₂' (by simpa using hvar))

/-- Definitional unfolding of `(psi1Perm π k hk4 hke hkn).clauses`. -/
lemma psi1Perm_clauses {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k) (hke : Even k)
    (hkn : k ≤ n) : (psi1Perm π k hk4 hke hkn).clauses =
      (psi0Perm π k hk4 hke hkn).clauses.image (Finset.image Literal.negate) := by rfl

/-- Polarity duality between $\Psi_1^\pi$ and $\Psi_0^\pi$. -/
theorem satisfies_psi1Perm_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k)
    (hke : Even k) (hkn : k ≤ n) (σ : Fin n → Bool) :
    (psi1Perm π k hk4 hke hkn).Satisfies σ ↔
      (psi0Perm π k hk4 hke hkn).Satisfies (fun i ↦ !σ i) := by
  rw [KSATFormula.satisfies_iff, KSATFormula.satisfies_iff, psi1Perm_clauses]
  refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · rw [← evalClause_image_negate_lit]; exact h _ (mem_image_of_mem _ hc)
  · obtain ⟨c₀, hc₀, rfl⟩ := mem_image.mp hc; rw [evalClause_image_negate_lit]; exact h c₀ hc₀

/-- The all-false assignment $\sigma^-$ satisfies $\Psi_1^\pi$. -/
theorem allFalse_satisfies_psi1Perm {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k)
    (hke : Even k) (hkn : k ≤ n) : (psi1Perm π k hk4 hke hkn).Satisfies (allFalse n) := by
  rw [satisfies_psi1Perm_iff, show (fun i : Fin n ↦ !allFalse n i) = allTrue n by ext i; simp]
  exact allTrue_satisfies_psi0Perm π k hk4 hke hkn

/-- $\Psi_1^\pi$ belongs to $\Phi_{n,k,d}$ for every $d \ge k^2 / 2$ (`arxiv_sub3.tex:580`). -/
theorem psi1Perm_inClass {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k) (hke : Even k)
    (hkn : k ≤ n) {d : ℕ} (hd : k ^ 2 / 2 ≤ d) : (psi1Perm π k hk4 hke hkn).InClass d := by
  rw [KSATFormula.inClass_iff]; intro v
  have h0 := (KSATFormula.inClass_iff.mp (psi0Perm_inClass π k hk4 hke hkn hd)) v
  rw [KSATFormula.varDegree_def, psi1Perm_clauses]
  refine (card_le_card (t := ((psi0Perm π k hk4 hke hkn).clauses.filter
    (fun c ↦ v ∈ clauseVars c)).image (Finset.image Literal.negate)) fun c hc ↦ ?_).trans
    (card_image_le.trans (by rwa [← KSATFormula.varDegree_def]))
  obtain ⟨⟨c₀, hc₀, rfl⟩, hv⟩ := by simpa only [mem_filter, mem_image] using hc
  obtain ⟨l', hl', hveq⟩ := mem_clauseVars_iff.mp hv; obtain ⟨l, hl, rfl⟩ := mem_image.mp hl'
  exact mem_image_of_mem _ (mem_filter.mpr
    ⟨hc₀, mem_clauseVars_iff.mpr ⟨l, hl, by simpa [Literal.var_negate] using hveq⟩⟩)

/-- Unpermuted gadget $k$-CNF formula $\Psi_0 := \Psi_0^{\mathrm{id}}$ (`arxiv_sub3.tex:570`). -/
def psi0 (n k : ℕ) (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n) : KSATFormula n k :=
  psi0Perm (1 : Equiv.Perm (Fin n)) k hk4 hke hkn

/-- Definitional unfolding of `psi0`. -/
lemma psi0_def (n k : ℕ) (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n) :
    psi0 n k hk4 hke hkn = psi0Perm (1 : Equiv.Perm (Fin n)) k hk4 hke hkn := by rfl

/-- Dual gadget $k$-CNF formula $\Psi_1 := \Psi_1^{\mathrm{id}}$ (`arxiv_sub3.tex:577`). -/
def psi1 (n k : ℕ) (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n) : KSATFormula n k :=
  psi1Perm (1 : Equiv.Perm (Fin n)) k hk4 hke hkn

/-- Definitional unfolding of `psi1`. -/
lemma psi1_def (n k : ℕ) (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n) :
    psi1 n k hk4 hke hkn = psi1Perm (1 : Equiv.Perm (Fin n)) k hk4 hke hkn := by rfl

end GadgetFormulas

/-! ### 3. Cover-Gadget Claim, Gap Lemmas, and Canonical Cover Blocks -/

section CoverGadget

/-- Key step of Lemma `lem:CoverGadget` (`arxiv_sub3.tex:601–605`). -/
theorem claim_cover_gadget {n k : ℕ} (π : Equiv.Perm (Fin n)) (hk4 : 4 ≤ k) (hke : Even k)
    (hkn : k ≤ n) {σ : Fin n → Bool} (hsat : (psi0Perm π k hk4 hke hkn).Satisfies σ)
    (ℓ : ℕ) {a : Fin n} (ha : a ∈ permBatchIndices π k (ℓ * (k / 2))) (hσa : σ a = false) :
    (∃ b ∈ permBatchIndices π k ((ℓ + 1) * (k / 2)), σ b = false) ∨
      ((∀ v ∈ permBatchIndices π k ((ℓ + 1) * (k / 2)), σ v = true) ∧
        (∃ c ∈ permBatchIndices π k ((ℓ + 2) * (k / 2)), σ c = false) ∧
        (∃ d ∈ permBatchIndices π k (ℓ * (k / 2)), d ≠ a ∧ σ d = false)) := by
  by_cases h1 : ∃ b ∈ permBatchIndices π k ((ℓ + 1) * (k / 2)), σ b = false; · exact Or.inl h1
  have hall1 : ∀ v ∈ permBatchIndices π k ((ℓ + 1) * (k / 2)), σ v = true := fun v hv ↦ by
    cases hsv : σ v <;> [exact absurd ⟨v, hv, hsv⟩ h1; rfl]
  refine Or.inr ⟨hall1, ?_, ?_⟩
  · let idx : ℕ → Fin n := fun m ↦ ⟨m % n, Nat.mod_lt _ (by omega)⟩
    let R := (range (k / 2)).filter fun r ↦ σ (π (idx (ℓ * (k / 2) + r))) = false
    have hR_ne : R.Nonempty := by
      obtain ⟨r₀, hr₀, hmod⟩ := mem_batchIndices_iff.mp (mem_permBatchIndices_iff.mp ha)
      exact ⟨r₀, mem_filter.mpr ⟨mem_range.mpr hr₀, by
        rw [show idx (ℓ * (k / 2) + r₀) = π.symm a from Fin.ext hmod,
          π.apply_symm_apply, hσa]⟩⟩
    let rMax := R.max' hR_ne; have hrMax := mem_filter.mp (max'_mem R hR_ne)
    have hrMax_lt := mem_range.mp hrMax.1
    let jIdx := ℓ * (k / 2) + rMax; let vj := π (idx jIdx)
    have hvj : vj ∈ permBatchIndices π k jIdx :=
      mem_permBatchIndices_iff.mpr (mem_batchIndices_iff.mpr ⟨0, by omega, by simp [vj, idx]⟩)
    have hsat_vj := KSATFormula.satisfies_iff.mp hsat _
      (gadgetClause_mem_psi0Perm_clauses π k hk4 hke hkn jIdx hvj)
    have hw_false : evalClause (wClause π k jIdx vj) σ = false := by
      rw [evalClause_wClause_eq_false_iff]; refine ⟨hrMax.2, fun u hu ↦ ?_⟩
      rw [mem_sdiff, mem_singleton, mem_permBatchIndices_iff, mem_batchIndices_iff] at hu
      obtain ⟨⟨s, hs, hmod⟩, hne⟩ := hu; by_contra hsu
      have hsu_f : σ u = false := Bool.eq_false_iff.mpr hsu
      by_cases hrs : rMax + s < k / 2
      · by_cases hs0 : s = 0
        · exact hne (π.symm.injective (Fin.ext (by simp [vj, idx, hs0, ← hmod])))
        · have := le_max' R (rMax + s) (mem_filter.mpr ⟨mem_range.mpr hrs, by
            have : idx (ℓ * (k / 2) + (rMax + s)) = π.symm u :=
              Fin.ext (by simpa [jIdx, add_assoc] using hmod)
            simpa [this] using hsu_f⟩); omega
      · exact h1 ⟨u, mem_permBatchIndices_iff.mpr (mem_batchIndices_iff.mpr ⟨rMax + s - k / 2,
          by omega, by rw [show (ℓ + 1) * (k / 2) + (rMax + s - k / 2) = jIdx + s by
            dsimp [jIdx]; ring_nf; omega, hmod]⟩), hsu_f⟩
    rw [gadgetClause_def, evalClause_union, hw_false, Bool.false_or,
      evalClause_piClause_eq_true_iff] at hsat_vj
    obtain ⟨c, hc, hσc⟩ := hsat_vj
    obtain ⟨s, hs, hmod⟩ := mem_batchIndices_iff.mp (mem_permBatchIndices_iff.mp hc)
    by_cases hge : k / 2 ≤ rMax + s
    · exact ⟨c, mem_permBatchIndices_iff.mpr (mem_batchIndices_iff.mpr ⟨rMax + s - k / 2,
        by omega, by rw [show (ℓ + 2) * (k / 2) + (rMax + s - k / 2) = jIdx + k / 2 + s by
          dsimp [jIdx]; ring_nf; omega, hmod]⟩), hσc⟩
    · exact absurd ⟨c, mem_permBatchIndices_iff.mpr (mem_batchIndices_iff.mpr ⟨rMax + s,
        by omega, by rw [show (ℓ + 1) * (k / 2) + (rMax + s) = jIdx + k / 2 + s by
          dsimp [jIdx]; ring, hmod]⟩), hσc⟩ h1
  · have hsat_a := KSATFormula.satisfies_iff.mp hsat _
      (gadgetClause_mem_psi0Perm_clauses π k hk4 hke hkn (ℓ * (k / 2)) ha)
    have hpi_false : evalClause (piClause π k (ℓ * (k / 2) + k / 2)) σ = false :=
      evalClause_piClause_eq_false_iff.mpr fun v hv ↦
        hall1 v (by rwa [show (ℓ + 1) * (k / 2) = ℓ * (k / 2) + k / 2 by ring])
    rw [gadgetClause_def, evalClause_union, hpi_false, Bool.or_false, evalClause_eq_true_iff]
      at hsat_a
    obtain ⟨lit, hlit, hev⟩ := hsat_a
    rcases mem_wClause_iff.mp hlit with ⟨hp, rfl⟩ | ⟨hp, hd⟩
    · simp [Literal.eval_def, hp, hσa] at hev
    · rw [mem_sdiff, mem_singleton] at hd
      exact ⟨lit.var, hd.1, hd.2, by rw [Literal.eval_def, hp] at hev; cases h : σ _ <;> simp_all⟩

private lemma permBatchIndices_block_mod {n k : ℕ} (π : Equiv.Perm (Fin n)) (hk : 2 ≤ k)
    (hke : Even k) (hdvd : (k / 2) ∣ n) (m : ℕ) :
    permBatchIndices π k ((m % (2 * n / k)) * (k / 2)) = permBatchIndices π k (m * (k / 2)) := by
  have hnq := two_mul_div_eq_mul_quot hk hke hdvd; rw [mul_comm (k / 2) (2 * n / k)] at hnq
  rw [← permBatchIndices_mod, ← permBatchIndices_mod _ _ (m * (k / 2))]; congr 1
  conv_lhs => rhs; rw [hnq]
  rw [Nat.mul_mod_mul_right, Nat.mod_mod, ← Nat.mul_mod_mul_right, ← hnq]

private def nextFin {q : ℕ} (hq : 0 < q) (ℓ : Fin q) : Fin q := ⟨(ℓ.val + 1) % q, Nat.mod_lt _ hq⟩
private def prevFin {q : ℕ} (hq : 0 < q) (ℓ : Fin q) : Fin q :=
  ⟨(ℓ.val + (q - 1)) % q, Nat.mod_lt _ hq⟩

private lemma prevFin_nextFin {q : ℕ} (hq : 0 < q) (ℓ : Fin q) : prevFin hq (nextFin hq ℓ) = ℓ := by
  ext; dsimp [prevFin, nextFin]
  rw [Nat.mod_add_mod, show ℓ.val + 1 + (q - 1) = q + ℓ.val by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt ℓ.isLt]

private lemma nextFin_bijective {q : ℕ} (hq : 0 < q) : Function.Bijective (nextFin hq) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h ↦ by simpa [prevFin_nextFin] using congrArg (prevFin hq) h, rfl⟩

/-- Permuted version of Lemma `lem:CoverGadget` (`arxiv_sub3.tex:589–595`). -/
theorem lem_cover_gadget_perm {n k : ℕ} (π : Equiv.Perm (Fin n)) (hk4 : 4 ≤ k) (hke : Even k)
    (hkn : k ≤ n) (hdvd : (k / 2) ∣ n) {σ : Fin n → Bool}
    (hsat : (psi0Perm π k hk4 hke hkn).Satisfies σ) (hne : σ ≠ allTrue n) :
    (∀ ℓ : ℕ, ℓ < 2 * n / k →
      ∃ v ∈ permBatchIndices π k (ℓ * (k / 2)) ∪ permBatchIndices π k ((ℓ + 1) * (k / 2)),
        σ v = false) ∧ 2 * n / k ≤ falseCount σ := by
  have hq := two_mul_div_pos (by omega) hke hkn hdvd
  let B : Fin (2 * n / k) → Finset (Fin n) :=
    fun ℓ ↦ (permBatchIndices π k (ℓ.val * (k / 2))).filter (fun v ↦ σ v = false)
  have hstep : ∀ ℓ, (B ℓ).Nonempty → B (nextFin hq ℓ) = ∅ →
      2 ≤ (B ℓ).card ∧ (B (nextFin hq (nextFin hq ℓ))).Nonempty := by
    intro ℓ ⟨a, ha⟩ hemp; rw [mem_filter] at ha
    rcases claim_cover_gadget π hk4 hke hkn hsat ℓ.val ha.1 ha.2 with
      ⟨b, hb, hσb⟩ | ⟨_, ⟨c, hc, hσc⟩, ⟨d, hd, hne_da, hσd⟩⟩
    · exact absurd (hemp ▸ mem_filter.mpr
        ⟨by dsimp [nextFin]; rwa [permBatchIndices_block_mod π (by omega) hke hdvd], hσb⟩)
        (notMem_empty b)
    · refine ⟨(card_pair hne_da.symm) ▸ card_le_card (fun x hx ↦ (mem_insert.mp hx).elim
        (fun h ↦ h ▸ mem_filter.mpr ha) (fun h ↦ (mem_singleton.mp h) ▸ mem_filter.mpr ⟨hd, hσd⟩)),
        ⟨c, mem_filter.mpr ⟨by dsimp [nextFin]; rw [Nat.mod_add_mod,
          show ℓ.val + 1 + 1 = ℓ.val + 2 by ring,
          permBatchIndices_block_mod π (by omega) hke hdvd]; exact hc, hσc⟩⟩⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n, σ v = false := by_contra fun hno ↦
    hne (funext fun v ↦ by cases h : σ v <;> [exact absurd ⟨v, h⟩ hno; simp [allTrue_apply]])
  obtain ⟨ℓ₀, hℓ₀, _⟩ := mem_biUnion.mp
    ((biUnion_block_permBatchIndices π (by omega) hke hdvd).symm ▸ mem_univ v)
  let step : ℕ → Fin (2 * n / k) := fun t ↦ ⟨(ℓ₀ + t) % (2 * n / k), Nat.mod_lt _ hq⟩
  have hind : ∀ t : ℕ, (B (step t)).Nonempty ∨ (B (nextFin hq (step t))).Nonempty := by
    intro t; induction t with
    | zero =>
      exact Or.inl ⟨v, mem_filter.mpr ⟨by simpa [step, Nat.mod_eq_of_lt (mem_range.mp hℓ₀)], hv⟩⟩
    | succ t ih =>
      have heq : nextFin hq (step t) = step (t + 1) := by
        ext; simp [nextFin, step, Nat.mod_add_mod, add_assoc]
      rcases ih with h1 | h2
      · by_cases hemp : B (nextFin hq (step t)) = ∅
        · exact Or.inr (heq ▸ (hstep _ h1 hemp).2)
        · exact Or.inl (heq ▸ nonempty_iff_ne_empty.mpr hemp)
      · exact Or.inl (heq ▸ h2)
  have hcons : ∀ ℓ, (B ℓ).Nonempty ∨ (B (nextFin hq ℓ)).Nonempty := fun ℓ ↦ by
    have hℓ₀_lt := mem_range.mp hℓ₀
    have ht_eq : step ((2 * n / k - ℓ₀ + ℓ.val) % (2 * n / k)) = ℓ := by
      ext; dsimp [step]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show ℓ₀ + (2 * n / k - ℓ₀ + ℓ.val) = 2 * n / k + ℓ.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt ℓ.isLt]
    simpa only [ht_eq] using hind ((2 * n / k - ℓ₀ + ℓ.val) % (2 * n / k))
  constructor
  · intro ℓ hℓ; rcases hcons ⟨ℓ, hℓ⟩ with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rw [mem_filter] at hw
    · exact ⟨w, mem_union_left _ hw.1, hw.2⟩
    · dsimp [nextFin] at hw; rw [permBatchIndices_block_mod π (by omega) hke hdvd] at hw
      exact ⟨w, mem_union_right _ hw.1, hw.2⟩
  · have hpart : univ.biUnion B = univ.filter (fun w : Fin n ↦ σ w = false) := by
      ext w; simp only [mem_biUnion, mem_univ, true_and, mem_filter, B]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦
        let ⟨r, hr, hvr⟩ := mem_biUnion.mp
          ((biUnion_block_permBatchIndices π (by omega) hke hdvd).symm ▸ mem_univ w)
        ⟨⟨r, mem_range.mp hr⟩, hvr, h⟩⟩
    have hfc : falseCount σ = ∑ ℓ : Fin (2 * n / k), (B ℓ).card := by
      rw [falseCount_def, ← hpart, card_biUnion fun ℓ₁ _ ℓ₂ _ hne_ℓ ↦
        Disjoint.mono (filter_subset _ _) (filter_subset _ _)
          (pairwiseDisjoint_block_permBatchIndices π (by omega) hke hdvd
            (mem_range.mpr ℓ₁.isLt) (mem_range.mpr ℓ₂.isLt) (Fin.val_ne_of_ne hne_ℓ))]
    have hsum := sum_le_sum (s := univ) fun (ℓ : Fin (2 * n / k)) _ ↦ show
        1 + (if B (nextFin hq ℓ) = ∅ then 1 else 0) ≤ (B ℓ).card + (if B ℓ = ∅ then 1 else 0) by
      by_cases h1 : B ℓ = ∅ <;> by_cases h2 : B (nextFin hq ℓ) = ∅
      · exact (hcons ℓ).elim (fun h ↦ absurd h1 h.ne_empty) (fun h ↦ absurd h2 h.ne_empty)
      · split_ifs; omega
      · have := (hstep ℓ (nonempty_iff_ne_empty.mpr h1) h2).1; split_ifs; omega
      · have := (nonempty_iff_ne_empty.mpr h1).card_pos; split_ifs; omega
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      at hsum
    rw [Fintype.sum_bijective (nextFin hq) (nextFin_bijective hq) _
      (fun ℓ ↦ if B ℓ = ∅ then 1 else 0) (fun _ ↦ rfl), ← hfc] at hsum; omega

/-- Lemma `lem:CoverGadget` (`arxiv_sub3.tex:589–595`). -/
theorem lem_cover_gadget {n k : ℕ} (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n)
    (hdvd : (k / 2) ∣ n) {σ : Fin n → Bool}
    (hsat : (psi0 n k hk4 hke hkn).Satisfies σ) (hne : σ ≠ allTrue n) :
    (∀ ℓ : ℕ, ℓ < 2 * n / k →
      ∃ v ∈ batchIndices n k (ℓ * (k / 2)) ∪ batchIndices n k ((ℓ + 1) * (k / 2)),
        σ v = false) ∧ 2 * n / k ≤ falseCount σ := by
  simpa only [permBatchIndices_one] using
    lem_cover_gadget_perm (1 : Equiv.Perm (Fin n)) hk4 hke hkn hdvd (by rwa [← psi0_def]) hne

/-- Hamming-weight gap property for `psi0Perm` (`arxiv_sub3.tex:528–535, 656–661`). -/
theorem psi0Perm_satisfies_gap {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k)
    (hke : Even k) (hkn : k ≤ n) (hdvd : (k / 2) ∣ n) {σ : Fin n → Bool}
    (hsat : (psi0Perm π k hk4 hke hkn).Satisfies σ) :
    trueCount σ = n ∨ 2 * n / k ≤ falseCount σ := by
  by_cases h : σ = allTrue n <;>
    [exact Or.inl (h ▸ trueCount_allTrue n);
     exact Or.inr (lem_cover_gadget_perm π hk4 hke hkn hdvd hsat h).2]

/-- Hamming-weight gap property for `psi1Perm` (`arxiv_sub3.tex:534–535, 660`). -/
theorem psi1Perm_satisfies_gap {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k)
    (hke : Even k) (hkn : k ≤ n) (hdvd : (k / 2) ∣ n) {σ : Fin n → Bool}
    (hsat : (psi1Perm π k hk4 hke hkn).Satisfies σ) :
    falseCount σ = n ∨ 2 * n / k ≤ trueCount σ := by
  rw [satisfies_psi1Perm_iff] at hsat
  simpa only [trueCount_comp_not, falseCount_comp_not] using
    psi0Perm_satisfies_gap π k hk4 hke hkn hdvd hsat

/-- Lemma `lem: gadget` (`arxiv_sub3.tex:528–535`). -/
theorem lem_gadget {n k d : ℕ} (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n) (hdvd : (k / 2) ∣ n)
    (hd : k ^ 2 / 2 ≤ d) :
    (∃ Ψ₀ : KSATFormula n k, Ψ₀.InClass d ∧ Ψ₀.Satisfies (allTrue n) ∧
      (∀ σ : Fin n → Bool, Ψ₀.Satisfies σ → trueCount σ = n ∨ 2 * n / k ≤ falseCount σ)) ∧
    (∃ Ψ₁ : KSATFormula n k, Ψ₁.InClass d ∧ Ψ₁.Satisfies (allFalse n) ∧
      (∀ σ : Fin n → Bool, Ψ₁.Satisfies σ → falseCount σ = n ∨ 2 * n / k ≤ trueCount σ)) :=
  ⟨⟨psi0 n k hk4 hke hkn, psi0Perm_inClass 1 k hk4 hke hkn hd,
    allTrue_satisfies_psi0Perm 1 k hk4 hke hkn,
    fun _ hσ ↦ psi0Perm_satisfies_gap 1 k hk4 hke hkn hdvd hσ⟩,
   ⟨psi1 n k hk4 hke hkn, psi1Perm_inClass 1 k hk4 hke hkn hd,
    allFalse_satisfies_psi1Perm 1 k hk4 hke hkn,
    fun _ hσ ↦ psi1Perm_satisfies_gap 1 k hk4 hke hkn hdvd hσ⟩⟩

/-- Corollary `cor:CoverGadget` (`arxiv_sub3.tex:702–708`): permuted cover-block lower bound. -/
theorem cor_cover_gadget {n k : ℕ} (π : Equiv.Perm (Fin n)) (hk4 : 4 ≤ k) (hke : Even k)
    (hkn : k ≤ n) (hdvd : (k / 2) ∣ n) {σ : Fin n → Bool}
    (hsat : (psi0Perm π k hk4 hke hkn).Satisfies σ) (hne : σ ≠ allTrue n) :
    ∃ M ⊆ range (2 * n / k), (n : ℝ) / (k : ℝ) ≤ (M.card : ℝ) ∧
      ∀ ℓ ∈ M, ∃ v ∈ permBatchIndices π k (ℓ * (k / 2)), σ v = false := by
  have hq := two_mul_div_pos (by omega) hke hkn hdvd
  let M_fin := (univ : Finset (Fin (2 * n / k))).filter
    fun ℓ ↦ ∃ v ∈ permBatchIndices π k (ℓ.val * (k / 2)), σ v = false
  refine ⟨M_fin.image Fin.val, image_subset_iff.mpr fun ℓ _ ↦ mem_range.mpr ℓ.isLt, ?_,
    fun ℓ hℓ ↦ by obtain ⟨ℓ', hℓ', rfl⟩ := mem_image.mp hℓ; exact (mem_filter.mp hℓ').2⟩
  have hcover : (univ : Finset (Fin (2 * n / k))) ⊆ M_fin ∪ M_fin.image (prevFin hq) := by
    intro ℓ _
    obtain ⟨v, hv, hσv⟩ := (lem_cover_gadget_perm π hk4 hke hkn hdvd hsat hne).1 ℓ.val ℓ.isLt
    rcases mem_union.mp hv with hv | hv
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, v, hv, hσv⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨nextFin hq ℓ, mem_filter.mpr ⟨mem_univ _, v,
        by dsimp [nextFin]; rwa [permBatchIndices_block_mod π (by omega) hke hdvd], hσv⟩,
        prevFin_nextFin hq ℓ⟩)
  have hcard_fin : 2 * n / k ≤ 2 * M_fin.card := by
    have := (card_le_card hcover).trans (card_union_le _ _)
    have := card_image_le (s := M_fin) (f := prevFin hq)
    rw [card_univ, Fintype.card_fin] at *; omega
  have hnq := two_mul_div_eq_mul_quot (by omega) hke hdvd; rcases hke with ⟨m, rfl⟩
  rw [show (m + m) / 2 = m by omega] at hnq
  have hnat : n ≤ (M_fin.image Fin.val).card * (m + m) := by
    rw [card_image_of_injective _ Fin.val_injective]; nlinarith [Nat.mul_le_mul_left m hcard_fin]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hnat)

/-- The finite collection of valid cover block sets from Corollary `cor:CoverGadget`. -/
def validCoverBlockSets {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (σ : Fin n → Bool) :
    Finset (Finset ℕ) :=
  (range (2 * n / k)).powerset.filter fun M ↦
    n ≤ M.card * k ∧ ∀ ℓ ∈ M, ∃ v ∈ permBatchIndices π k (ℓ * (k / 2)), σ v = false

/-- Definitional unfolding of `validCoverBlockSets`. -/
lemma validCoverBlockSets_def {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (σ : Fin n → Bool) :
    validCoverBlockSets π k σ = (range (2 * n / k)).powerset.filter (fun M ↦
      n ≤ M.card * k ∧ ∀ ℓ ∈ M, ∃ v ∈ permBatchIndices π k (ℓ * (k / 2)), σ v = false) := by rfl

/-- Membership characterization for `validCoverBlockSets`. -/
@[grind =] lemma mem_validCoverBlockSets_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {k : ℕ}
    {σ : Fin n → Bool} {M : Finset ℕ} :
    M ∈ validCoverBlockSets π k σ ↔ M ⊆ range (2 * n / k) ∧ n ≤ M.card * k ∧
      ∀ ℓ ∈ M, ∃ v ∈ permBatchIndices π k (ℓ * (k / 2)), σ v = false := by
  rw [validCoverBlockSets_def, mem_filter, mem_powerset]

/-- `validCoverBlockSets π k σ` is nonempty whenever `σ ≠ allTrue n` satisfies `psi0Perm`. -/
lemma validCoverBlockSets_nonempty {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k)
    (hke : Even k) (hkn : k ≤ n) (hdvd : (k / 2) ∣ n) {σ : Fin n → Bool}
    (hsat : (psi0Perm π k hk4 hke hkn).Satisfies σ) (hne : σ ≠ allTrue n) :
    (validCoverBlockSets π k σ).Nonempty := by
  obtain ⟨M, hsub, hcard, hfalse⟩ := cor_cover_gadget π hk4 hke hkn hdvd hsat hne
  exact ⟨M, mem_validCoverBlockSets_iff.mpr ⟨hsub,
    by exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mp hcard, hfalse⟩⟩

private noncomputable def canonicalSelect (S : Finset (Finset ℕ)) : Finset ℕ :=
  if hS : S.Nonempty then
    let minS := S.filter fun M ↦ M.card = (S.image card).min' (hS.image _)
    have hm : minS.Nonempty := by
      obtain ⟨M, hM, hc⟩ := mem_image.mp (min'_mem _ (hS.image card))
      exact ⟨M, mem_filter.mpr ⟨hM, hc⟩⟩
    ((minS.image (fun M : Finset ℕ ↦ M.sort (· ≤ ·))).min' (hm.image _)).toFinset
  else ∅

private lemma canonicalSelect_spec {S : Finset (Finset ℕ)} (hS : S.Nonempty) :
    canonicalSelect S ∈ S ∧ (∀ M ∈ S, (canonicalSelect S).card ≤ M.card) ∧
      (∀ M ∈ S, M.card = (canonicalSelect S).card →
        (canonicalSelect S).sort (· ≤ ·) ≤ M.sort (· ≤ ·)) := by
  let minS := S.filter fun M ↦ M.card = (S.image card).min' (hS.image card)
  obtain ⟨M₁, hM₁, hc₁⟩ := mem_image.mp (min'_mem _ (hS.image card))
  have hm : minS.Nonempty := ⟨M₁, mem_filter.mpr ⟨hM₁, hc₁⟩⟩
  let f : Finset ℕ → List ℕ := fun M ↦ M.sort (· ≤ ·)
  have hsel : canonicalSelect S = ((minS.image f).min' (hm.image f)).toFinset := by
    dsimp only [canonicalSelect]; split_ifs; rfl
  obtain ⟨M₀, hM₀, hMeq⟩ := mem_image.mp (min'_mem _ (hm.image f))
  have hsort : canonicalSelect S = M₀ := by rw [hsel, ← hMeq]; ext x; simp [f]
  obtain ⟨hM₀_mem, hM₀_card⟩ := mem_filter.mp hM₀; rw [hsort]
  refine ⟨hM₀_mem, fun M hM ↦ hM₀_card ▸ min'_le _ _ (mem_image_of_mem _ hM),
    fun M hM hcard ↦ ?_⟩
  change f M₀ ≤ f M; rw [hMeq]
  exact min'_le _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨hM, by rw [hcard, hM₀_card]⟩))

/-- Canonical choice $\mathcal{M}^\pi(\sigma)$ (`arxiv_sub3.tex:709–711`): the lexicographically
smallest minimum-cardinality set in `validCoverBlockSets` (or `∅` if none exists). -/
noncomputable def canonicalCoverBlocks {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ)
    (σ : Fin n → Bool) : Finset ℕ := canonicalSelect (validCoverBlockSets π k σ)

/-- `canonicalCoverBlocks π k σ` belongs to `validCoverBlockSets π k σ` when nonempty. -/
lemma canonicalCoverBlocks_mem_of_nonempty {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ)
    (σ : Fin n → Bool) (hS : (validCoverBlockSets π k σ).Nonempty) :
    canonicalCoverBlocks π k σ ∈ validCoverBlockSets π k σ := (canonicalSelect_spec hS).1

/-- `canonicalCoverBlocks π k σ` is always a subset of `Finset.range (2 * n / k)`. -/
lemma canonicalCoverBlocks_subset {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (σ : Fin n → Bool) :
    canonicalCoverBlocks π k σ ⊆ range (2 * n / k) := by
  by_cases hS : (validCoverBlockSets π k σ).Nonempty
  · exact (mem_validCoverBlockSets_iff.mp (canonicalCoverBlocks_mem_of_nonempty π k σ hS)).1
  · simp [canonicalCoverBlocks, canonicalSelect, hS]

/-- Every block index in `canonicalCoverBlocks π k σ` contains a `false` variable of `σ`. -/
lemma canonicalCoverBlocks_all_block_has_false {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ)
    (σ : Fin n → Bool) : ∀ ℓ ∈ canonicalCoverBlocks π k σ,
      ∃ v ∈ permBatchIndices π k (ℓ * (k / 2)), σ v = false := by
  by_cases hS : (validCoverBlockSets π k σ).Nonempty
  · exact (mem_validCoverBlockSets_iff.mp (canonicalCoverBlocks_mem_of_nonempty π k σ hS)).2.2
  · simp [canonicalCoverBlocks, canonicalSelect, hS]

/-- Lower bound `(n : ℝ) / k ≤ (canonicalCoverBlocks π k σ).card`. -/
lemma canonicalCoverBlocks_card_ge {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (hk4 : 4 ≤ k)
    (hke : Even k) (hkn : k ≤ n) (hdvd : (k / 2) ∣ n) {σ : Fin n → Bool}
    (hsat : (psi0Perm π k hk4 hke hkn).Satisfies σ) (hne : σ ≠ allTrue n) :
    (n : ℝ) / (k : ℝ) ≤ ((canonicalCoverBlocks π k σ).card : ℝ) :=
  (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by
    exact_mod_cast (mem_validCoverBlockSets_iff.mp (canonicalCoverBlocks_mem_of_nonempty π k σ
      (validCoverBlockSets_nonempty π k hk4 hke hkn hdvd hsat hne))).2.1)

/-- Minimum-cardinality property of `canonicalCoverBlocks π k σ` (`arxiv_sub3.tex:709–711`). -/
lemma canonicalCoverBlocks_card_min {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ)
    (σ : Fin n → Bool) {M : Finset ℕ} (hM : M ∈ validCoverBlockSets π k σ) :
    (canonicalCoverBlocks π k σ).card ≤ M.card := (canonicalSelect_spec ⟨M, hM⟩).2.1 M hM

/-- Lexicographic minimality of `canonicalCoverBlocks π k σ` (`arxiv_sub3.tex:709–711`). -/
lemma canonicalCoverBlocks_lex_min {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ)
    (σ : Fin n → Bool) {M : Finset ℕ} (hM : M ∈ validCoverBlockSets π k σ)
    (hcard : M.card = (canonicalCoverBlocks π k σ).card) :
    (canonicalCoverBlocks π k σ).sort (· ≤ ·) ≤ M.sort (· ≤ ·) :=
  (canonicalSelect_spec ⟨M, hM⟩).2.2 M hM hcard

end CoverGadget

end Papers.arxiv_2502_07135
