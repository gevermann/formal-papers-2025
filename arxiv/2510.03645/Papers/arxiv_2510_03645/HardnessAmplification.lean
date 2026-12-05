module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03645.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness Amplification for `NullCodeword`

This module formalizes Section 4 (`HittingProof.tex:152-465`) of Blanc–Koch–Lange–Strassle–Tan
(`arXiv:2510.03645`): the hardness amplification lemma for the Yamakawa–Zhandry `NullCodeword`
search problem against families (forests) of classical query algorithms.

## Main results

* `Papers.arxiv_2510_03645.unifCondProb_biUnion_le`: Proposition `prop:disjoint-conditioning`
  (`HittingProof.tex:254-268`), conditioning on a finite disjoint union of events.
* `Papers.arxiv_2510_03645.card_tQueried_union_queries_le`: Claim `clm:event-small-list`
  (`HittingProof.tex:241-252`), bounding the number of codewords `t`-queried by `S ∪ path(T, O)`.
* `Papers.arxiv_2510_03645.prob_mem_nullCodewords_cond_tQueried_le`: Claim `clm:many-free-bits`
  (`HittingProof.tex:269-296`), bounding `Pr[c ∈ C_O | Q(c, O) ∧ O_S ≡ O_S] ≤ 2^{-(n - t)}`.
* `Papers.arxiv_2510_03645.prob_tree_nullCodewords_sdiff_le`: Lemma `lem:main-lemma`
  (`HittingProof.tex:189-195, 300-325`), hardness of `S`-conditioned `NullCodeword`.
* `Papers.arxiv_2510_03645.prob_wellSpread_and_succeeds_le`: Claim
  `claim:unlikely well spread and all zeroes` (`HittingProof.tex:368-371, 390-412`).
* `Papers.arxiv_2510_03645.exists_wellSpread_of_forestSucceeds`: Claim `clm:well-spread-exists`
  (`HittingProof.tex:373-378, 425-436`).
* `Papers.arxiv_2510_03645.prob_forestSucceeds_le`: Lemma `lem:forest fails` /
  `lem:hardness amplification intro` (`intro.tex:179-187`, `HittingProof.tex:177-183, 380-388`),
  and `Papers.arxiv_2510_03645.prob_forestSucceeds_le_of_depth` for arbitrary (not necessarily
  valid) depth-`q` forests.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib

/-! ### Proposition `prop:disjoint-conditioning` -/

/-- **Disjoint-event conditioning** (`HittingProof.tex:254-268`, Proposition
`prop:disjoint-conditioning`): if `E i` (`i ∈ I`) are pairwise disjoint events and `B` is an upper
bound on `Pr[F | E i]` for every `i ∈ I` (with `0 ≤ B`), then `Pr[F | ∃ i ∈ I, E i] ≤ B`. -/
theorem unifCondProb_exists_le_of_pairwiseDisjoint
    {Ω γ : Type*} [Fintype Ω]
    (I : Finset γ) (E : γ → Ω → Prop) [∀ i, DecidablePred (E i)]
    (F : Ω → Prop) [DecidablePred F]
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ ω, ¬(E i ω ∧ E j ω))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ I, unifCondProb F (E i) ≤ B) :
    unifCondProb F (fun ω => ∃ i ∈ I, E i ω) ≤ B := by
  classical
  simp only [unifCondProb_eq] at hB ⊢
  have hnum : (Finset.univ.filter fun ω => F ω ∧ ∃ i ∈ I, E i ω) =
      I.biUnion fun i => Finset.univ.filter fun ω => F ω ∧ E i ω := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨hF, i, hi, hE⟩ => ⟨i, hi, hF, hE⟩, fun ⟨i, hi, hF, hE⟩ => ⟨hF, i, hi, hE⟩⟩
  have hden : (Finset.univ.filter fun ω => ∃ i ∈ I, E i ω) =
      I.biUnion fun i => Finset.univ.filter fun ω => E i ω := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  have hdisj_den : (I : Set γ).PairwiseDisjoint fun i => Finset.univ.filter fun ω => E i ω := by
    intro i hi j hj hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ω hωi hωj
    exact hdisj i hi j hj hij ω ⟨(Finset.mem_filter.mp hωi).2, (Finset.mem_filter.mp hωj).2⟩
  have hdisj_num : (I : Set γ).PairwiseDisjoint
      fun i => Finset.univ.filter fun ω => F ω ∧ E i ω := by
    intro i hi j hj hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ω hωi hωj
    exact hdisj i hi j hj hij ω ⟨(Finset.mem_filter.mp hωi).2.2, (Finset.mem_filter.mp hωj).2.2⟩
  rw [hnum, hden, Finset.card_biUnion hdisj_num, Finset.card_biUnion hdisj_den,
    Nat.cast_sum, Nat.cast_sum]
  by_cases hden0 : ∑ i ∈ I, ((Finset.univ.filter fun ω => E i ω).card : ℝ) = 0
  · rw [hden0, div_zero]
    exact hB0
  · have hden_pos : 0 < ∑ i ∈ I, ((Finset.univ.filter fun ω => E i ω).card : ℝ) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Ne.symm hden0)
    rw [div_le_iff₀ hden_pos, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hci : (Finset.univ.filter fun ω => E i ω).card = 0
    · have hnumi : (Finset.univ.filter fun ω => F ω ∧ E i ω).card = 0 := by
        have hsub : (Finset.univ.filter fun ω => F ω ∧ E i ω) ⊆
            Finset.univ.filter fun ω => E i ω := fun ω hω =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ ω, (Finset.mem_filter.mp hω).2.2⟩
        exact Nat.eq_zero_of_le_zero ((Finset.card_le_card hsub).trans_eq hci)
      simp [hci, hnumi]
    · have hci_pos : (0 : ℝ) < ((Finset.univ.filter fun ω => E i ω).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hci)
      exact (div_le_iff₀ hci_pos).mp (hB i hi)

/-- Explicit max-over-nonempty-index-set form of Proposition `prop:disjoint-conditioning`
(`HittingProof.tex:254-268`). -/
theorem unifCondProb_exists_le_sup'
    {Ω γ : Type*} [Fintype Ω]
    (I : Finset γ) (hI : I.Nonempty) (E : γ → Ω → Prop) [∀ i, DecidablePred (E i)]
    (F : Ω → Prop) [DecidablePred F]
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ ω, ¬(E i ω ∧ E j ω)) :
    unifCondProb F (fun ω => ∃ i ∈ I, E i ω) ≤ I.sup' hI (fun i => unifCondProb F (E i)) := by
  refine unifCondProb_exists_le_of_pairwiseDisjoint I E F hdisj ?_ ?_
  · obtain ⟨i₀, hi₀⟩ := hI
    exact (unifCondProb_nonneg F (E i₀)).trans (Finset.le_sup' (fun i => unifCondProb F (E i)) hi₀)
  · intro i hi
    exact Finset.le_sup' (fun j => unifCondProb F (E j)) hi

/-! ### Stopping-time bound for Claim `clm:many-free-bits` and Lemma `lem:main-lemma` -/

section MainLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

omit [∀ i, Fintype (α i)] in
/-- **Claim `clm:event-small-list`** (`HittingProof.tex:241-252`): for any `(ℓ, L, t)`-list
recoverable code `C`, depth-`q` tree `T`, symbol set `S` of size `≤ ℓ - q`, and every oracle `O`,
at most `L` codewords of `C` are `t`-queried by `S ∪ T.queries O`. -/
theorem card_tQueried_union_queries_le
    {C : Finset ((i : ι) → α i)} {ℓ L t q : ℕ}
    (hC : IsListRecoverable C ℓ L t)
    (T : DecisionTree (Sigma α) ((i : ι) → α i)) (hT : T.depth ≤ q)
    (S : Finset (Sigma α)) (hS : S.card + q ≤ ℓ) (O : Sigma α → Bool) :
    (tQueried C (S ∪ T.queries O) t).card ≤ L := by
  apply hC.card_tQueried_le
  calc (S ∪ T.queries O).card
      ≤ S.card + (T.queries O).card := Finset.card_union_le _ _
    _ ≤ S.card + T.depth := Nat.add_le_add_left (DecisionTree.card_queries_le_depth T O) _
    _ ≤ S.card + q := Nat.add_le_add_left hT _
    _ ≤ ℓ := hS

/-- Structural induction proving the key probability bound of Claim `clm:many-free-bits`
(`HittingProof.tex:269-296`): for any codeword `c` with `queriedCoordCount c S < t` and any
decision tree `T`, the probability that `c ∈ C_O` and `c` is `t`-queried by `S ∪ T.queries O`
(conditioned on `O` agreeing with `O_S` on `S`) is at most `2^{-(n - t)}` times the probability
that `c` is `t`-queried by `S ∪ T.queries O` (conditioned on `O_S`).

Induction on the tree structure `T` directly mirrors the first-hitting-node (`V`) decomposition in
`HittingProof.tex:277-293` without needing an auxiliary tree-address datatype. -/
private theorem card_null_and_tQueried_le
    (c : (i : ι) → α i) (t : ℕ)
    (T : DecisionTree (Sigma α) ((i : ι) → α i)) :
    ∀ (S : Finset (Sigma α)) (O_S : S → Bool),
      queriedCoordCount c S < t →
      ((Finset.univ.filter fun O : Sigma α → Bool =>
          (∀ i : ι, O ⟨i, c i⟩ = false) ∧
          t ≤ queriedCoordCount c (S ∪ T.queries O) ∧
          ConsistentWith S O_S O).card : ℝ) ≤
        ((2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) *
          ((Finset.univ.filter fun O : Sigma α → Bool =>
            t ≤ queriedCoordCount c (S ∪ T.queries O) ∧
            ConsistentWith S O_S O).card : ℝ) := by
  induction T with
  | leaf b =>
    intro S O_S hS
    have hempty : (Finset.univ.filter fun O : Sigma α → Bool =>
        (∀ i : ι, O ⟨i, c i⟩ = false) ∧
        t ≤ queriedCoordCount c (S ∪ (DecisionTree.leaf b).queries O) ∧
        ConsistentWith S O_S O) = ∅ := by
      ext O
      simp only [DecisionTree.queries_leaf, Finset.union_empty, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro _ ht _
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  | node x t₀ t₁ ih₀ ih₁ =>
    intro S O_S hS
    by_cases hxS : x ∈ S
    · -- `x` is already fixed by `O_S`; take the corresponding child directly.
      have hSU : ∀ U : Finset (Sigma α), S ∪ insert x U = S ∪ U := fun U => by
        ext y
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (hy | rfl | hy)
          · exact Or.inl hy
          · exact Or.inl hxS
          · exact Or.inr hy
        · rintro (hy | hy)
          · exact Or.inl hy
          · exact Or.inr (Or.inr hy)
      cases hb : O_S ⟨x, hxS⟩
      · have hfilt1 : (Finset.univ.filter fun O : Sigma α → Bool =>
            (∀ i : ι, O ⟨i, c i⟩ = false) ∧
            t ≤ queriedCoordCount c (S ∪ (DecisionTree.node x t₀ t₁).queries O) ∧
            ConsistentWith S O_S O) =
            (Finset.univ.filter fun O : Sigma α → Bool =>
              (∀ i : ι, O ⟨i, c i⟩ = false) ∧
              t ≤ queriedCoordCount c (S ∪ t₀.queries O) ∧
              ConsistentWith S O_S O) := by
          ext O
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [DecisionTree.queries_node]
          constructor <;> rintro ⟨h1, h2, h3⟩
          · have hxO : O x = false := by simpa [hb] using h3 ⟨x, hxS⟩
            rw [hxO, Bool.cond_false, hSU] at h2
            exact ⟨h1, h2, h3⟩
          · have hxO : O x = false := by simpa [hb] using h3 ⟨x, hxS⟩
            rw [hxO, Bool.cond_false, hSU]
            exact ⟨h1, h2, h3⟩
        have hfilt2 : (Finset.univ.filter fun O : Sigma α → Bool =>
            t ≤ queriedCoordCount c (S ∪ (DecisionTree.node x t₀ t₁).queries O) ∧
            ConsistentWith S O_S O) =
            (Finset.univ.filter fun O : Sigma α → Bool =>
              t ≤ queriedCoordCount c (S ∪ t₀.queries O) ∧
              ConsistentWith S O_S O) := by
          ext O
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [DecisionTree.queries_node]
          constructor <;> rintro ⟨h2, h3⟩
          · have hxO : O x = false := by simpa [hb] using h3 ⟨x, hxS⟩
            rw [hxO, Bool.cond_false, hSU] at h2
            exact ⟨h2, h3⟩
          · have hxO : O x = false := by simpa [hb] using h3 ⟨x, hxS⟩
            rw [hxO, Bool.cond_false, hSU]
            exact ⟨h2, h3⟩
        rw [hfilt1, hfilt2]
        exact ih₀ S O_S hS
      · have hfilt1 : (Finset.univ.filter fun O : Sigma α → Bool =>
            (∀ i : ι, O ⟨i, c i⟩ = false) ∧
            t ≤ queriedCoordCount c (S ∪ (DecisionTree.node x t₀ t₁).queries O) ∧
            ConsistentWith S O_S O) =
            (Finset.univ.filter fun O : Sigma α → Bool =>
              (∀ i : ι, O ⟨i, c i⟩ = false) ∧
              t ≤ queriedCoordCount c (S ∪ t₁.queries O) ∧
              ConsistentWith S O_S O) := by
          ext O
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [DecisionTree.queries_node]
          constructor <;> rintro ⟨h1, h2, h3⟩
          · have hxO : O x = true := by simpa [hb] using h3 ⟨x, hxS⟩
            rw [hxO, Bool.cond_true, hSU] at h2
            exact ⟨h1, h2, h3⟩
          · have hxO : O x = true := by simpa [hb] using h3 ⟨x, hxS⟩
            rw [hxO, Bool.cond_true, hSU]
            exact ⟨h1, h2, h3⟩
        have hfilt2 : (Finset.univ.filter fun O : Sigma α → Bool =>
            t ≤ queriedCoordCount c (S ∪ (DecisionTree.node x t₀ t₁).queries O) ∧
            ConsistentWith S O_S O) =
            (Finset.univ.filter fun O : Sigma α → Bool =>
              t ≤ queriedCoordCount c (S ∪ t₁.queries O) ∧
              ConsistentWith S O_S O) := by
          ext O
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [DecisionTree.queries_node]
          constructor <;> rintro ⟨h2, h3⟩
          · have hxO : O x = true := by simpa [hb] using h3 ⟨x, hxS⟩
            rw [hxO, Bool.cond_true, hSU] at h2
            exact ⟨h2, h3⟩
          · have hxO : O x = true := by simpa [hb] using h3 ⟨x, hxS⟩
            rw [hxO, Bool.cond_true, hSU]
            exact ⟨h2, h3⟩
        rw [hfilt1, hfilt2]
        exact ih₁ S O_S hS
    · -- `x ∉ S`: split on whether `insert x S` already `t`-queries `c` (stopping node in `V`).
      let S' : Finset (Sigma α) := insert x S
      have hS'_eq : ∀ U : Finset (Sigma α), S ∪ insert x U = S' ∪ U := fun U => by
        ext y
        simp only [S', Finset.mem_union, Finset.mem_insert]
        tauto
      by_cases hhit : t ≤ queriedCoordCount c S'
      · -- Stopping node! Every oracle consistent with `O_S` satisfies `t ≤ queriedCoordCount`.
        have hden_eq : (Finset.univ.filter fun O : Sigma α → Bool =>
            t ≤ queriedCoordCount c (S ∪ (DecisionTree.node x t₀ t₁).queries O) ∧
            ConsistentWith S O_S O) =
            Finset.univ.filter (ConsistentWith S O_S) := by
          ext O
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [DecisionTree.queries_node]
          constructor
          · exact fun h => h.2
          · intro hO
            refine ⟨?_, hO⟩
            rw [hS'_eq]
            exact hhit.trans (queriedCoordCount_mono Finset.subset_union_left c)
        rw [hden_eq, card_consistentWith]
        -- Count how many oracles consistent with `O_S` also vanish on all symbols of `c`.
        let Tset : Finset (Sigma α) := S ∪ codewordSymbols c
        have hsub : (Finset.univ.filter fun O : Sigma α → Bool =>
            (∀ i : ι, O ⟨i, c i⟩ = false) ∧
            t ≤ queriedCoordCount c (S ∪ (DecisionTree.node x t₀ t₁).queries O) ∧
            ConsistentWith S O_S O) ⊆
            Finset.univ.filter (ConsistentWith Tset fun y =>
              if hy : y.1 ∈ S then O_S ⟨y.1, hy⟩ else false) := by
          intro O hO
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
          intro ⟨y, hy⟩
          by_cases hyS : y ∈ S
          · simp only [hyS, ↓reduceDIte]
            exact hO.2.2 ⟨y, hyS⟩
          · simp only [hyS, ↓reduceDIte]
            have hyc : y ∈ codewordSymbols c := by
              rcases Finset.mem_union.mp hy with h | h
              · exact absurd h hyS
              · exact h
            rcases mem_codewordSymbols.mp hyc with ⟨i, rfl⟩
            exact hO.1 i
        have hcard_le := Finset.card_le_card hsub
        rw [card_consistentWith] at hcard_le
        -- Compute `Tset.card = S.card + (Fintype.card ι - queriedCoordCount c S)`.
        have hTcard : Tset.card = S.card + Fintype.card ι - queriedCoordCount c S := by
          have h1 : Tset.card + (S ∩ codewordSymbols c).card =
              S.card + (codewordSymbols c).card :=
            Finset.card_union_add_card_inter S (codewordSymbols c)
          rw [Finset.inter_comm, ← queriedCoordCount_eq_card_inter, card_codewordSymbols] at h1
          have hq : queriedCoordCount c S ≤ Fintype.card ι := queriedCoordCount_le_card c S
          omega
        have hle_exp : Fintype.card (Sigma α) - Tset.card + (Fintype.card ι - t) ≤
            Fintype.card (Sigma α) - S.card := by
          have hTle : Tset.card ≤ Fintype.card (Sigma α) := Finset.card_le_univ Tset
          have hSle : S.card ≤ Tset.card := Finset.card_le_card Finset.subset_union_left
          omega
        calc ((Finset.univ.filter fun O : Sigma α → Bool =>
                (∀ i : ι, O ⟨i, c i⟩ = false) ∧
                t ≤ queriedCoordCount c (S ∪ (DecisionTree.node x t₀ t₁).queries O) ∧
                ConsistentWith S O_S O).card : ℝ)
            ≤ ((2 ^ (Fintype.card (Sigma α) - Tset.card) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hcard_le
          _ = (2 : ℝ) ^ (Fintype.card (Sigma α) - Tset.card) := by push_cast; rfl
          _ = (2 : ℝ)⁻¹ ^ (Fintype.card ι - t) *
                ((2 : ℝ) ^ (Fintype.card (Sigma α) - Tset.card + (Fintype.card ι - t))) := by
              rw [pow_add, inv_pow]
              have hne : (2 : ℝ) ^ (Fintype.card ι - t) ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ (2 : ℝ)⁻¹ ^ (Fintype.card ι - t) *
                (2 : ℝ) ^ (Fintype.card (Sigma α) - S.card) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hle_exp) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ (Fintype.card ι - t) *
                ((2 ^ (Fintype.card (Sigma α) - S.card) : ℕ) : ℝ) := by push_cast; rfl
      · -- Not yet `t`-queried even after querying `x`: split on `O x = false` vs `O x = true`.
        have hS'_lt : queriedCoordCount c S' < t := Nat.lt_of_not_ge hhit
        let extO : Bool → S' → Bool := fun b y =>
          if hy : y.1 ∈ S then O_S ⟨y.1, hy⟩ else b
        have hcons_iff : ∀ (O : Sigma α → Bool) (b : Bool),
            ConsistentWith S' (extO b) O ↔ ConsistentWith S O_S O ∧ O x = b := by
          intro O b
          constructor
          · intro h
            refine ⟨fun y => ?_, ?_⟩
            · have hy' : y.1 ∈ S' := Finset.mem_insert_of_mem y.2
              simpa [extO, y.2] using h ⟨y.1, hy'⟩
            · have hx' : x ∈ S' := Finset.mem_insert_self x S
              simpa [extO, hxS] using h ⟨x, hx'⟩
          · rintro ⟨hS_O, hOx⟩ ⟨y, hy⟩
            rcases Finset.mem_insert.mp hy with rfl | hyS
            · simp [extO, hxS, hOx]
            · simp [extO, hyS, hS_O ⟨y, hyS⟩]
        have hsplit_num :
            (Finset.univ.filter fun O : Sigma α → Bool =>
              (∀ i : ι, O ⟨i, c i⟩ = false) ∧
              t ≤ queriedCoordCount c (S ∪ (DecisionTree.node x t₀ t₁).queries O) ∧
              ConsistentWith S O_S O).card =
            (Finset.univ.filter fun O : Sigma α → Bool =>
              (∀ i : ι, O ⟨i, c i⟩ = false) ∧
              t ≤ queriedCoordCount c (S' ∪ t₀.queries O) ∧
              ConsistentWith S' (extO false) O).card +
            (Finset.univ.filter fun O : Sigma α → Bool =>
              (∀ i : ι, O ⟨i, c i⟩ = false) ∧
              t ≤ queriedCoordCount c (S' ∪ t₁.queries O) ∧
              ConsistentWith S' (extO true) O).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext O
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            simp only [DecisionTree.queries_node, hcons_iff]
            cases hOx : O x <;> simp [hS'_eq]
          · rw [Finset.disjoint_left]
            intro O h0 h1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcons_iff] at h0 h1
            exact Bool.false_ne_true (h0.2.2.2.symm.trans h1.2.2.2)
        have hsplit_den :
            (Finset.univ.filter fun O : Sigma α → Bool =>
              t ≤ queriedCoordCount c (S ∪ (DecisionTree.node x t₀ t₁).queries O) ∧
              ConsistentWith S O_S O).card =
            (Finset.univ.filter fun O : Sigma α → Bool =>
              t ≤ queriedCoordCount c (S' ∪ t₀.queries O) ∧
              ConsistentWith S' (extO false) O).card +
            (Finset.univ.filter fun O : Sigma α → Bool =>
              t ≤ queriedCoordCount c (S' ∪ t₁.queries O) ∧
              ConsistentWith S' (extO true) O).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext O
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            simp only [DecisionTree.queries_node, hcons_iff]
            cases hOx : O x <;> simp [hS'_eq]
          · rw [Finset.disjoint_left]
            intro O h0 h1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcons_iff] at h0 h1
            exact Bool.false_ne_true (h0.2.2.symm.trans h1.2.2)
        rw [hsplit_num, hsplit_den, Nat.cast_add, Nat.cast_add, mul_add]
        exact add_le_add (ih₀ S' (extO false) hS'_lt) (ih₁ S' (extO true) hS'_lt)

/-- **Claim `clm:many-free-bits`** (`HittingProof.tex:269-296`): for any codeword
`c ∈ C \ C[S, t]`, conditioned on `c` being `t`-queried by `S ∪ T.queries O` and `O_S ≡ O_S`,
the probability that `c ∈ C_O` is at most `2^{-(n - t)}`. -/
theorem prob_mem_nullCodewords_cond_tQueried_le
    {C : Finset ((i : ι) → α i)} {t : ℕ}
    (T : DecisionTree (Sigma α) ((i : ι) → α i))
    (S : Finset (Sigma α)) (O_S : S → Bool)
    {c : (i : ι) → α i} (hc : c ∈ C) (hc_not : c ∉ tQueried C S t) :
    unifCondProb
      (fun O : Sigma α → Bool => c ∈ nullCodewords C O)
      (fun O : Sigma α → Bool =>
        t ≤ queriedCoordCount c (S ∪ T.queries O) ∧ ConsistentWith S O_S O) ≤
      (2 : ℝ)⁻¹ ^ (Fintype.card ι - t) := by
  have hS : queriedCoordCount c S < t := by
    rw [mem_tQueried] at hc_not
    push Not at hc_not
    exact hc_not hc
  rw [unifCondProb_eq]
  have hnum_eq : (Finset.univ.filter fun O : Sigma α → Bool =>
      c ∈ nullCodewords C O ∧
      t ≤ queriedCoordCount c (S ∪ T.queries O) ∧ ConsistentWith S O_S O) =
      (Finset.univ.filter fun O : Sigma α → Bool =>
        (∀ i : ι, O ⟨i, c i⟩ = false) ∧
        t ≤ queriedCoordCount c (S ∪ T.queries O) ∧ ConsistentWith S O_S O) := by
    ext O
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nullCodewords, hc]
  rw [hnum_eq]
  by_cases hden : (Finset.univ.filter fun O : Sigma α → Bool =>
      t ≤ queriedCoordCount c (S ∪ T.queries O) ∧ ConsistentWith S O_S O).card = 0
  · rw [hden, Nat.cast_zero, div_zero]
    positivity
  · have hden_pos : (0 : ℝ) < ((Finset.univ.filter fun O : Sigma α → Bool =>
        t ≤ queriedCoordCount c (S ∪ T.queries O) ∧ ConsistentWith S O_S O).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden)
    rw [div_le_iff₀ hden_pos]
    exact card_null_and_tQueried_le c t T S O_S hS

/-- **Lemma `lem:main-lemma`** (`HittingProof.tex:189-195, 300-325`): hardness of `S`-conditioned
`NullCodeword`. For an `(ℓ, L, t)`-list recoverable code `C` (with `t ≤ n`), a valid depth-`q`
decision tree `T`, a symbol set `S` of size `≤ ℓ - q`, and any partial oracle `O_S : S → Bool`,
`Pr[T(O) ∈ C_O \ C[S, t] | O_S ≡ O_S] ≤ L * 2^{-(n - t)}`. -/
theorem prob_tree_nullCodewords_sdiff_le
    {C : Finset ((i : ι) → α i)} {ℓ L t q : ℕ}
    (hC : IsListRecoverable C ℓ L t) (ht : t ≤ Fintype.card ι)
    (T : DecisionTree (Sigma α) ((i : ι) → α i))
    (hvalid : IsValidTree T) (hT : T.depth ≤ q)
    (S : Finset (Sigma α)) (hS : S.card + q ≤ ℓ) (O_S : S → Bool) :
    unifCondProb
      (fun O : Sigma α → Bool => T.eval O ∈ nullCodewords C O \ tQueried C S t)
      (ConsistentWith S O_S) ≤
      (L : ℝ) * (2 : ℝ)⁻¹ ^ (Fintype.card ι - t) := by
  classical
  rw [unifCondProb_eq]
  have hden_pos : (0 : ℝ) < ((Finset.univ.filter (ConsistentWith S O_S)).card : ℝ) := by
    rw [card_consistentWith]
    positivity
  rw [div_le_iff₀ hden_pos]
  let D : Finset ((i : ι) → α i) := C \ tQueried C S t
  -- Partition the event `T(O) ∈ C_O \ C[S, t]` by `c = T(O) ∈ D`.
  have hpart : (Finset.univ.filter fun O : Sigma α → Bool =>
      T.eval O ∈ nullCodewords C O \ tQueried C S t ∧ ConsistentWith S O_S O) =
      D.biUnion fun c => Finset.univ.filter fun O : Sigma α → Bool =>
        T.eval O = c ∧ c ∈ nullCodewords C O ∧ ConsistentWith S O_S O := by
    ext O
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_sdiff, mem_nullCodewords, D]
    constructor
    · rintro ⟨⟨⟨hmem, hzero⟩, hnot⟩, hcons⟩
      exact ⟨T.eval O, ⟨hmem, hnot⟩, rfl, ⟨hmem, hzero⟩, hcons⟩
    · rintro ⟨c, ⟨hmem, hnot⟩, hTc, ⟨_, hzero⟩, hcons⟩
      rw [hTc]
      exact ⟨⟨⟨hmem, hzero⟩, hnot⟩, hcons⟩
  have hdisj : (D : Set ((i : ι) → α i)).PairwiseDisjoint fun c =>
      Finset.univ.filter fun O : Sigma α → Bool =>
        T.eval O = c ∧ c ∈ nullCodewords C O ∧ ConsistentWith S O_S O := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro O h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  -- For each `c ∈ D`, `T(O) = c` implies `c` is `t`-queried by `S ∪ T.queries O` (by validity).
  have hterm : ∀ c ∈ D,
      ((Finset.univ.filter fun O : Sigma α → Bool =>
          T.eval O = c ∧ c ∈ nullCodewords C O ∧ ConsistentWith S O_S O).card : ℝ) ≤
        ((2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) *
          ((Finset.univ.filter fun O : Sigma α → Bool =>
            t ≤ queriedCoordCount c (S ∪ T.queries O) ∧ ConsistentWith S O_S O).card : ℝ) := by
    intro c hc
    have hcC : c ∈ C := (Finset.mem_sdiff.mp hc).1
    have hcNot : c ∉ tQueried C S t := (Finset.mem_sdiff.mp hc).2
    have hlt : queriedCoordCount c S < t := by
      rw [mem_tQueried] at hcNot
      push Not at hcNot
      exact hcNot hcC
    have hsub : (Finset.univ.filter fun O : Sigma α → Bool =>
        T.eval O = c ∧ c ∈ nullCodewords C O ∧ ConsistentWith S O_S O) ⊆
        (Finset.univ.filter fun O : Sigma α → Bool =>
          (∀ i : ι, O ⟨i, c i⟩ = false) ∧
          t ≤ queriedCoordCount c (S ∪ T.queries O) ∧ ConsistentWith S O_S O) := by
      intro O hO
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
      refine ⟨(mem_nullCodewords.mp hO.2.1).2, ?_, hO.2.2⟩
      have hall : queriedCoordCount c (S ∪ T.queries O) = Fintype.card ι := by
        apply le_antisymm (queriedCoordCount_le_card c _)
        have hfilt : (Finset.univ.filter fun i : ι =>
            (⟨i, c i⟩ : Sigma α) ∈ S ∪ T.queries O) = Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Finset.mem_union]
          right
          rw [← hO.1]
          exact hvalid.mem_queries O i
        rw [queriedCoordCount_eq_card_filter, hfilt, Finset.card_univ]
      omega
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_null_and_tQueried_le c t T S O_S hlt)
  -- Sum over `c ∈ D`, swap sums to sum over `O`, and apply `clm:event-small-list`.
  calc ∑ c ∈ D, ((Finset.univ.filter fun O : Sigma α → Bool =>
          T.eval O = c ∧ c ∈ nullCodewords C O ∧ ConsistentWith S O_S O).card : ℝ)
      ≤ ∑ c ∈ D, ((2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) *
          ((Finset.univ.filter fun O : Sigma α → Bool =>
            t ≤ queriedCoordCount c (S ∪ T.queries O) ∧ ConsistentWith S O_S O).card : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ((2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) *
          ∑ c ∈ D, ((Finset.univ.filter fun O : Sigma α → Bool =>
            t ≤ queriedCoordCount c (S ∪ T.queries O) ∧ ConsistentWith S O_S O).card : ℝ) := by
        rw [Finset.mul_sum]
    _ = ((2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) *
          ∑ O ∈ Finset.univ.filter (ConsistentWith S O_S),
            ((D.filter fun c => t ≤ queriedCoordCount c (S ∪ T.queries O)).card : ℝ) := by
        congr 1
        simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        calc ∑ c ∈ D, ∑ O ∈ Finset.univ.filter (fun O : Sigma α → Bool =>
                t ≤ queriedCoordCount c (S ∪ T.queries O) ∧ ConsistentWith S O_S O), (1 : ℝ)
            = ∑ c ∈ D, ∑ O ∈ Finset.univ.filter (ConsistentWith S O_S),
                if t ≤ queriedCoordCount c (S ∪ T.queries O) then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun c _ => ?_
              have hfilt : (Finset.univ.filter fun O : Sigma α → Bool =>
                  t ≤ queriedCoordCount c (S ∪ T.queries O) ∧ ConsistentWith S O_S O) =
                  (Finset.univ.filter (ConsistentWith S O_S)).filter
                    (fun O => t ≤ queriedCoordCount c (S ∪ T.queries O)) := by
                ext O
                simp [and_comm]
              rw [hfilt, Finset.sum_filter]
          _ = ∑ O ∈ Finset.univ.filter (ConsistentWith S O_S),
                ∑ c ∈ D, if t ≤ queriedCoordCount c (S ∪ T.queries O) then (1 : ℝ) else 0 :=
              Finset.sum_comm
          _ = ∑ O ∈ Finset.univ.filter (ConsistentWith S O_S),
                ∑ _c ∈ D.filter (fun c => t ≤ queriedCoordCount c (S ∪ T.queries O)), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun O _ => ?_
              rw [Finset.sum_filter]
    _ ≤ ((2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) *
          ∑ _O ∈ Finset.univ.filter (ConsistentWith S O_S), (L : ℝ) := by
        gcongr with O _
        have hsub : D.filter (fun c => t ≤ queriedCoordCount c (S ∪ T.queries O)) ⊆
            tQueried C (S ∪ T.queries O) t := by
          intro c hc
          rw [Finset.mem_filter] at hc
          exact mem_tQueried.mpr ⟨(Finset.mem_sdiff.mp hc.1).1, hc.2⟩
        exact Nat.cast_le.mpr
          ((Finset.card_le_card hsub).trans (card_tQueried_union_queries_le hC T hT S hS O))
    _ = (L : ℝ) * (2 : ℝ)⁻¹ ^ (Fintype.card ι - t) *
          ((Finset.univ.filter (ConsistentWith S O_S)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end MainLemma

/-! ### Claims `claim:unlikely well spread and all zeroes`, `clm:well-spread-exists`, and
Lemma `lem:forest fails` -/

section ForestHardness

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Prefix truncation of a sequence of `r` trees to its first `k` trees (for `k ≤ r`). -/
private def prefixSeq {r : ℕ} (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i))
    {k : ℕ} (hk : k ≤ r) : Fin k → DecisionTree (Sigma α) ((i : ι) → α i) :=
  fun j => F ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- The partial oracle trace determined by the first `k` trees of `F` on `O`. -/
private def prefixTrace {r : ℕ} (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i))
    (k : ℕ) (O : Sigma α → Bool) : Sigma α → Option Bool :=
  fun x => if x ∈ prefixQueries F k O then some (O x) else none

private def traceDomain (ρ : Sigma α → Option Bool) : Finset (Sigma α) :=
  Finset.univ.filter fun x => (ρ x).isSome

private def traceAssign (ρ : Sigma α → Option Bool) (x : traceDomain ρ) : Bool :=
  (ρ x.1).get (Finset.mem_filter.mp x.2).2

omit [Fintype ι] [∀ i, Fintype (α i)] in
private theorem prefixQueries_eq_of_agree {r : ℕ}
    (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i))
    (k : ℕ) {O₁ O₂ : Sigma α → Bool}
    (h : ∀ x ∈ prefixQueries F k O₁, O₂ x = O₁ x) :
    prefixQueries F k O₂ = prefixQueries F k O₁ := by
  rw [prefixQueries_eq, prefixQueries_eq]
  refine Finset.biUnion_congr rfl fun j hj => ?_
  apply DecisionTree.queries_eq_of_forall_mem_queries
  intro x hx
  exact h x (mem_prefixQueries.mpr ⟨j, (Finset.mem_filter.mp hj).2, hx⟩)

private theorem traceDomain_prefixTrace {r : ℕ}
    (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i)) (k : ℕ) (O : Sigma α → Bool) :
    traceDomain (prefixTrace F k O) = prefixQueries F k O := by
  ext x
  by_cases hx : x ∈ prefixQueries F k O <;> simp [traceDomain, prefixTrace, hx]

private theorem prefixTrace_eq_iff_consistentWith {r : ℕ}
    (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i)) (k : ℕ) (O₀ O : Sigma α → Bool) :
    prefixTrace F k O = prefixTrace F k O₀ ↔
      ConsistentWith (traceDomain (prefixTrace F k O₀))
        (traceAssign (prefixTrace F k O₀)) O := by
  constructor
  · intro heq ⟨x, hx⟩
    have hx' : x ∈ prefixQueries F k O₀ := by rwa [traceDomain_prefixTrace] at hx
    have hval := congrFun heq x
    simp only [prefixTrace, hx', ↓reduceIte] at hval
    by_cases hxO : x ∈ prefixQueries F k O
    · simp only [hxO, ↓reduceIte] at hval
      have hget : O x = O₀ x := Option.some.inj hval
      simpa [traceAssign, prefixTrace, hx'] using hget
    · simp only [hxO, ↓reduceIte] at hval
      cases hval
  · intro hcons
    have hagree : ∀ x ∈ prefixQueries F k O₀, O x = O₀ x := by
      intro x hx
      have hx' : x ∈ traceDomain (prefixTrace F k O₀) := by
        rwa [traceDomain_prefixTrace]
      simpa [traceAssign, prefixTrace, hx] using hcons ⟨x, hx'⟩
    have hq := prefixQueries_eq_of_agree F k hagree
    funext x
    by_cases hx : x ∈ prefixQueries F k O₀
    · simp [prefixTrace, hq, hx, hagree x hx]
    · simp [prefixTrace, hq, hx]

omit [∀ i, Fintype (α i)] in
private theorem prefixEvent_determined_by_trace {r : ℕ}
    {C : Finset ((i : ι) → α i)}
    (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i))
    (hvalid : ∀ j, IsValidTree (F j)) (t : ℕ) {k : ℕ} (hk : k ≤ r)
    {O₁ O₂ : Sigma α → Bool} (htrace : prefixTrace F k O₁ = prefixTrace F k O₂) :
    (IsWellSpread (prefixSeq F hk) t O₁ ∧ ForestSucceeds C (prefixSeq F hk) k O₁) ↔
      (IsWellSpread (prefixSeq F hk) t O₂ ∧ ForestSucceeds C (prefixSeq F hk) k O₂) := by
  have hagree : ∀ x ∈ prefixQueries F k O₁, O₂ x = O₁ x := by
    intro x hx
    have hval := congrFun htrace x
    simp only [prefixTrace, hx, ↓reduceIte] at hval
    by_cases hx2 : x ∈ prefixQueries F k O₂
    · simp only [hx2, ↓reduceIte] at hval
      exact (Option.some.inj hval).symm
    · simp only [hx2, ↓reduceIte] at hval
      cases hval
  have heval : ∀ j : Fin k, (prefixSeq F hk j).eval O₂ = (prefixSeq F hk j).eval O₁ := by
    intro j
    apply DecisionTree.eval_eq_of_forall_mem_queries
    intro x hx
    exact hagree x (mem_prefixQueries.mpr ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, j.isLt, hx⟩)
  have hqueries : ∀ j : Fin k, (prefixSeq F hk j).queries O₂ = (prefixSeq F hk j).queries O₁ := by
    intro j
    apply DecisionTree.queries_eq_of_forall_mem_queries
    intro x hx
    exact hagree x (mem_prefixQueries.mpr ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, j.isLt, hx⟩)
  have hnull : ∀ j : Fin k,
      (prefixSeq F hk j).eval O₂ ∈ nullCodewords C O₂ ↔
        (prefixSeq F hk j).eval O₁ ∈ nullCodewords C O₁ := by
    intro j
    rw [heval j, mem_nullCodewords, mem_nullCodewords]
    refine and_congr_right fun _ => forall_congr' fun idx => ?_
    have hmem : (⟨idx, (prefixSeq F hk j).eval O₁ idx⟩ : Sigma α) ∈
        prefixQueries F k O₁ :=
      mem_prefixQueries.mpr ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, j.isLt,
        (hvalid ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).mem_queries O₁ idx⟩
    rw [hagree _ hmem]
  have hhits : forestHits C (prefixSeq F hk) O₂ = forestHits C (prefixSeq F hk) O₁ := by
    ext c
    simp only [mem_forestHits]
    constructor
    · rintro ⟨⟨j, hj⟩, hc⟩
      have hj1 : (prefixSeq F hk j).eval O₁ = c := (heval j).symm.trans hj
      exact ⟨⟨j, hj1⟩, (hnull j).mp (hj ▸ hc) |> fun h => hj1 ▸ h⟩
    · rintro ⟨⟨j, hj⟩, hc⟩
      have hj2 : (prefixSeq F hk j).eval O₂ = c := (heval j).trans hj
      exact ⟨⟨j, hj2⟩, (hnull j).mpr (hj ▸ hc) |> fun h => hj2 ▸ h⟩
  have hspread : IsWellSpread (prefixSeq F hk) t O₂ ↔ IsWellSpread (prefixSeq F hk) t O₁ := by
    simp only [isWellSpread_iff]
    refine forall_congr' fun j => ?_
    rw [heval j]
    have hpre : prefixQueries (prefixSeq F hk) j.val O₂ =
        prefixQueries (prefixSeq F hk) j.val O₁ := by
      rw [prefixQueries_eq, prefixQueries_eq]
      exact Finset.biUnion_congr rfl fun j' _ => hqueries j'
    rw [hpre]
  simp only [forestSucceeds_iff, hhits, hspread]

/-- **Claim `claim:unlikely well spread and all zeroes`** (`HittingProof.tex:368-371, 390-412`):
for an `(ℓ, L, t)`-list recoverable code `C` (with `t ≤ n`) and a sequence `F` of `r` valid
depth-`q` trees satisfying `q * r ≤ ℓ`, the probability over a uniform oracle `O` that `F` is
`t`-well-spread and `r`-succeeds on `O` is at most `(L * 2^{-(n - t)})^r`. -/
theorem prob_wellSpread_and_succeeds_le
    {C : Finset ((i : ι) → α i)} {ℓ L t q r : ℕ}
    (hC : IsListRecoverable C ℓ L t) (ht : t ≤ Fintype.card ι)
    (F : Fin r → DecisionTree (Sigma α) ((i : ι) → α i))
    (hvalid : ∀ j, IsValidTree (F j)) (hdepth : ∀ j, (F j).depth ≤ q)
    (hqr : q * r ≤ ℓ) :
    unifProb (fun O : Sigma α → Bool => IsWellSpread F t O ∧ ForestSucceeds C F r O) ≤
      ((L : ℝ) * (2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) ^ r := by
  classical
  -- Prove by induction on `k ≤ r` that the `k`-prefix succeeds and is well-spread w.p. `≤ B^k`.
  let B : ℝ := (L : ℝ) * (2 : ℝ)⁻¹ ^ (Fintype.card ι - t)
  have hB0 : 0 ≤ B := by positivity
  suffices hstep : ∀ k (hk : k ≤ r),
      unifProb (fun O : Sigma α → Bool =>
        IsWellSpread (prefixSeq F hk) t O ∧ ForestSucceeds C (prefixSeq F hk) k O) ≤ B ^ k by
    have hfull := hstep r le_rfl
    have heq : prefixSeq F le_rfl = F := rfl
    rwa [heq] at hfull
  intro k
  induction k with
  | zero =>
    intro hk
    rw [pow_zero]
    exact unifProb_le_one _
  | succ k ih =>
    intro hk
    have hk' : k ≤ r := Nat.le_of_succ_le hk
    let E_prev : (Sigma α → Bool) → Prop := fun O =>
      IsWellSpread (prefixSeq F hk') t O ∧ ForestSucceeds C (prefixSeq F hk') k O
    let E_curr : (Sigma α → Bool) → Prop := fun O =>
      IsWellSpread (prefixSeq F hk) t O ∧ ForestSucceeds C (prefixSeq F hk) (k + 1) O
    have himp : ∀ O, E_curr O → E_prev O := by
      intro O ⟨hws, hsuc⟩
      refine ⟨isWellSpread_iff.mpr fun j => ?_, ?_⟩
      · have hwsj := (isWellSpread_iff.mp hws) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        have hpre : prefixQueries (prefixSeq F hk) j.val O =
            prefixQueries (prefixSeq F hk') j.val O := by
          ext x
          simp only [mem_prefixQueries, prefixSeq]
          constructor
          · rintro ⟨⟨a, ha⟩, haj, hx⟩
            exact ⟨⟨a, lt_trans haj j.isLt⟩, haj, hx⟩
          · rintro ⟨⟨a, ha⟩, haj, hx⟩
            exact ⟨⟨a, Nat.lt_succ_of_lt ha⟩, haj, hx⟩
        simpa [prefixSeq, hpre] using hwsj
      · -- Adding the `k`-th tree adds at most 1 hit, so the `k`-prefix hits `≥ k`.
        have hsub : forestHits C (prefixSeq F hk) O ⊆
            insert ((F ⟨k, hk⟩).eval O) (forestHits C (prefixSeq F hk') O) := by
          intro c hc
          rcases mem_forestHits.mp hc with ⟨⟨j, rfl⟩, hnull⟩
          by_cases hjk : j.val < k
          · exact Finset.mem_insert_of_mem
              (mem_forestHits.mpr ⟨⟨⟨j.val, hjk⟩, rfl⟩, hnull⟩)
          · have hjeq : j.val = k := by omega
            have hfeq : prefixSeq F hk j = F ⟨k, hk⟩ := by
              unfold prefixSeq
              congr 1
              exact Fin.ext hjeq
            rw [hfeq]
            exact Finset.mem_insert_self _ _
        have hsuc' : k + 1 ≤ (forestHits C (prefixSeq F hk) O).card :=
          forestSucceeds_iff.mp hsuc
        have hcard := (hsuc'.trans (Finset.card_le_card hsub)).trans (Finset.card_insert_le _ _)
        rw [forestSucceeds_iff]
        omega
    rw [unifProb_congr (E₂ := fun O => E_curr O ∧ E_prev O)
          (fun O => ⟨fun h => ⟨h, himp O h⟩, fun h => h.1⟩),
        unifProb_and_eq_mul_cond, pow_succ]
    refine mul_le_mul (ih hk') ?_ (unifCondProb_nonneg _ _) (pow_nonneg hB0 k)
    -- Partition `E_prev` by `ρ = prefixTrace F k O`, which is a disjoint family of cylinders.
    let I : Finset (Sigma α → Option Bool) :=
      (Finset.univ.filter E_prev).image (prefixTrace F k)
    have hEprev_iff : ∀ O, E_prev O ↔ ∃ ρ ∈ I, prefixTrace F k O = ρ := fun O => by
      constructor
      · intro hO
        exact ⟨prefixTrace F k O, Finset.mem_image.mpr ⟨O, Finset.mem_filter.mpr
          ⟨Finset.mem_univ O, hO⟩, rfl⟩, rfl⟩
      · rintro ⟨ρ, hρ, htr⟩
        rcases Finset.mem_image.mp hρ with ⟨O₀, hO₀, rfl⟩
        exact (prefixEvent_determined_by_trace F hvalid t hk' htr).mpr
          (Finset.mem_filter.mp hO₀).2
    rw [unifCondProb_congr (fun _ => Iff.rfl) hEprev_iff]
    refine unifCondProb_exists_le_of_pairwiseDisjoint I
      (fun ρ O => prefixTrace F k O = ρ) E_curr
      (fun ρ₁ _ ρ₂ _ hne O h => hne (h.1.symm.trans h.2)) hB0 fun ρ hρ => ?_
    rcases Finset.mem_image.mp hρ with ⟨O₀, _, rfl⟩
    let S : Finset (Sigma α) := traceDomain (prefixTrace F k O₀)
    let O_S : S → Bool := traceAssign (prefixTrace F k O₀)
    rw [unifCondProb_congr (fun _ => Iff.rfl) (prefixTrace_eq_iff_consistentWith F k O₀)]
    -- Under `ConsistentWith S O_S`, `E_curr O` implies `F k` outputs in `C_O \ C[S, t]`.
    have hS_eq : S = prefixQueries F k O₀ := traceDomain_prefixTrace F k O₀
    have hS_card : S.card + q ≤ ℓ := by
      rw [hS_eq]
      have h1 := card_prefixQueries_le F hdepth k O₀
      have h2 : (k + 1) * q ≤ q * r := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left q hk
      have h3 : k * q + q = (k + 1) * q := by ring
      omega
    have hcond_le : unifCondProb E_curr (ConsistentWith S O_S) ≤
        unifCondProb
          (fun O : Sigma α → Bool =>
            (F ⟨k, hk⟩).eval O ∈ nullCodewords C O \ tQueried C S t)
          (ConsistentWith S O_S) := by
      rw [unifCondProb_eq, unifCondProb_eq]
      refine div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card ?_)) (Nat.cast_nonneg _)
      intro O hO
      rcases Finset.mem_filter.mp hO with ⟨-, hcurr, hcons⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ O, ?_, hcons⟩
      have htr : prefixTrace F k O = prefixTrace F k O₀ :=
        (prefixTrace_eq_iff_consistentWith F k O₀ O).mpr hcons
      have hq_eq : prefixQueries F k O = S := by
        rw [← traceDomain_prefixTrace F k O, htr]
      have hpre_eq : prefixQueries (prefixSeq F hk) k O = prefixQueries F k O := by
        ext x
        simp only [mem_prefixQueries, prefixSeq]
        constructor
        · rintro ⟨⟨a, ha⟩, hak, hx⟩
          exact ⟨⟨a, lt_of_lt_of_le ha hk⟩, hak, hx⟩
        · rintro ⟨⟨a, ha⟩, hak, hx⟩
          exact ⟨⟨a, Nat.lt_succ_of_lt hak⟩, hak, hx⟩
      have hws_k := (isWellSpread_iff.mp hcurr.1) ⟨k, Nat.lt_succ_self k⟩
      rw [hpre_eq, hq_eq] at hws_k
      -- Also `(F ⟨k, hk⟩).eval O ∈ nullCodewords C O` because `E_curr` `(k+1)`-succeeds!
      have hmem_null : (F ⟨k, hk⟩).eval O ∈ nullCodewords C O := by
        by_contra hnot
        have hsub : forestHits C (prefixSeq F hk) O ⊆
            (Finset.univ : Finset (Fin k)).image (fun j => (prefixSeq F hk' j).eval O) := by
          intro c hc
          rcases mem_forestHits.mp hc with ⟨⟨j, rfl⟩, hnull⟩
          by_cases hjk : j.val < k
          · exact Finset.mem_image.mpr ⟨⟨j.val, hjk⟩, Finset.mem_univ _, rfl⟩
          · have hjeq : j.val = k := by omega
            have hfeq : prefixSeq F hk j = F ⟨k, hk⟩ := by
              unfold prefixSeq; congr 1; exact Fin.ext hjeq
            rw [hfeq] at hnull
            exact absurd hnull hnot
        have hcard1 : (forestHits C (prefixSeq F hk) O).card ≤ k :=
          (Finset.card_le_card hsub).trans
            ((Finset.card_image_le).trans (by simp))
        have hcard2 : k + 1 ≤ (forestHits C (prefixSeq F hk) O).card :=
          forestSucceeds_iff.mp hcurr.2
        omega
      rw [Finset.mem_sdiff, mem_tQueried]
      refine ⟨hmem_null, fun h => ?_⟩
      have hws_k' : queriedCoordCount ((F ⟨k, hk⟩).eval O) S < t := hws_k
      omega
    exact hcond_le.trans
      (prob_tree_nullCodewords_sdiff_le hC ht (F ⟨k, hk⟩) (hvalid ⟨k, hk⟩) (hdepth ⟨k, hk⟩)
        S hS_card O_S)

omit [∀ i, Fintype (α i)] in
/-- **Claim `clm:well-spread-exists`** (`HittingProof.tex:373-378, 425-436`): if `C` is
`(ℓ, L, t)`-list recoverable (`t ≤ n`), `F` is a forest of `m` valid depth-`q` trees that
`(L + 1)`-succeeds on `O`, and `(r - 1) * q ≤ ℓ`, then there exists a tuple `idx : Fin r → Fin m`
such that `fun j => F (idx j)` is `t`-well-spread and `r`-succeeds on `O`. -/
theorem exists_wellSpread_of_forestSucceeds
    {C : Finset ((i : ι) → α i)} {ℓ L t q m r : ℕ}
    (hC : IsListRecoverable C ℓ L t) (ht : t ≤ Fintype.card ι)
    (F : Fin m → DecisionTree (Sigma α) ((i : ι) → α i))
    (hvalid : ∀ j, IsValidTree (F j)) (hdepth : ∀ j, (F j).depth ≤ q)
    (O : Sigma α → Bool) (hsuc : ForestSucceeds C F (L + 1) O)
    (hr : (r - 1) * q ≤ ℓ) :
    ∃ idx : Fin r → Fin m,
      IsWellSpread (fun j => F (idx j)) t O ∧
      ForestSucceeds C (fun j => F (idx j)) r O := by
  classical
  -- Construct the greedy sequence inductively for `k ≤ r`.
  suffices hbuild : ∀ k ≤ r, ∃ idx : Fin k → Fin m,
      (∀ j : Fin k, (F (idx j)).eval O ∈ nullCodewords C O) ∧
      Function.Injective (fun j : Fin k => (F (idx j)).eval O) ∧
      IsWellSpread (fun j : Fin k => F (idx j)) t O by
    obtain ⟨idx, hnull, hinj, hws⟩ := hbuild r le_rfl
    refine ⟨idx, hws, ?_⟩
    rw [forestSucceeds_iff, forestHits_eq]
    have hsub : Finset.univ.image (fun j : Fin r => (F (idx j)).eval O) ⊆
        (Finset.univ.image fun j : Fin r => (F (idx j)).eval O) ∩ nullCodewords C O := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨j, -, rfl⟩
      exact Finset.mem_inter.mpr ⟨hc, hnull j⟩
    have hcard : r = (Finset.univ.image fun j : Fin r => (F (idx j)).eval O).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    exact hcard.le.trans (Finset.card_le_card hsub)
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      isWellSpread_iff.mpr fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro hk
    obtain ⟨idx, hnull, hinj, hws⟩ := ih (Nat.le_of_succ_le hk)
    let S : Finset (Sigma α) := prefixQueries (fun j : Fin k => F (idx j)) k O
    have hS_card : S.card ≤ ℓ := by
      have h1 := card_prefixQueries_le (fun j : Fin k => F (idx j))
        (fun j => hdepth (idx j)) k O
      have h2 : k ≤ r - 1 := by omega
      exact h1.trans ((Nat.mul_le_mul_right q h2).trans hr)
    have hbad : (tQueried C S t).card ≤ L := hC.card_tQueried_le hS_card
    have hdiff_pos : 0 < (forestHits C F O \ tQueried C S t).card := by
      have hle : (forestHits C F O).card ≤
          (forestHits C F O \ tQueried C S t).card + (tQueried C S t).card := by
        have hsub : forestHits C F O ⊆ (forestHits C F O \ tQueried C S t) ∪ tQueried C S t := by
          intro x hx
          by_cases hx' : x ∈ tQueried C S t
          · exact Finset.mem_union_right _ hx'
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hsuc' : L + 1 ≤ (forestHits C F O).card := forestSucceeds_iff.mp hsuc
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hdiff_pos
    rcases Finset.mem_sdiff.mp hc with ⟨hchit, hcnot⟩
    rcases mem_forestHits.mp hchit with ⟨⟨i_new, rfl⟩, hcnull⟩
    let idx' : Fin (k + 1) → Fin m := Fin.snoc idx i_new
    have hlt_t : queriedCoordCount ((F i_new).eval O) S < t := by
      rw [mem_tQueried] at hcnot
      push Not at hcnot
      exact hcnot (mem_nullCodewords.mp hcnull).1
    have hpre_last : prefixQueries (fun j : Fin (k + 1) => F (idx' j)) k O = S := by
      ext x
      simp only [S, mem_prefixQueries]
      constructor
      · rintro ⟨j, hjk, hx⟩
        refine ⟨⟨j.val, hjk⟩, hjk, ?_⟩
        have hsnoc : idx' j = idx ⟨j.val, hjk⟩ :=
          Fin.snoc_castSucc (α := fun _ => Fin m) i_new idx ⟨j.val, hjk⟩
        simpa [hsnoc] using hx
      · rintro ⟨j, -, hx⟩
        refine ⟨Fin.castSucc j, j.isLt, ?_⟩
        simpa [idx', Fin.snoc_castSucc] using hx
    have hne_prev : ∀ j : Fin k, (F (idx j)).eval O ≠ (F i_new).eval O := by
      intro j heq
      -- Since `F (idx j)` is valid, its output is `n`-queried (hence `t`-queried) by `S`.
      have hfull : queriedCoordCount ((F (idx j)).eval O) S = Fintype.card ι := by
        apply le_antisymm (queriedCoordCount_le_card _ _)
        have hfilt : (Finset.univ.filter fun u : ι =>
            (⟨u, (F (idx j)).eval O u⟩ : Sigma α) ∈ S) = Finset.univ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact mem_prefixQueries.mpr ⟨j, j.isLt, (hvalid (idx j)).mem_queries O u⟩
        rw [queriedCoordCount_eq_card_filter, hfilt, Finset.card_univ]
      rw [heq] at hfull
      omega
    refine ⟨idx', ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [idx', Fin.snoc_last] using hcnull
      · intro j₀
        simpa [idx', Fin.snoc_castSucc] using hnull j₀
    · intro j₁ j₂
      refine Fin.lastCases ?_ ?_ j₁
      · refine Fin.lastCases ?_ ?_ j₂
        · intro _; rfl
        · intro j₂' hjeq
          simp only [idx', Fin.snoc_last, Fin.snoc_castSucc] at hjeq
          exact absurd hjeq.symm (hne_prev j₂')
      · intro j₁'
        refine Fin.lastCases ?_ ?_ j₂
        · intro hjeq
          simp only [idx', Fin.snoc_last, Fin.snoc_castSucc] at hjeq
          exact absurd hjeq (hne_prev j₁')
        · intro j₂' hjeq
          simp only [idx', Fin.snoc_castSucc] at hjeq
          exact congrArg Fin.castSucc (hinj hjeq)
    · rw [isWellSpread_iff]
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [idx', Fin.snoc_last, Fin.val_last, hpre_last] using hlt_t
      · intro j₀
        have hpre_j₀ : prefixQueries (fun u : Fin (k + 1) => F (idx' u)) j₀.val O =
            prefixQueries (fun u : Fin k => F (idx u)) j₀.val O := by
          ext x
          simp only [mem_prefixQueries]
          constructor
          · rintro ⟨u, huj, hx⟩
            have huk : u.val < k := lt_trans huj j₀.isLt
            refine ⟨⟨u.val, huk⟩, huj, ?_⟩
            have hsnoc : idx' u = idx ⟨u.val, huk⟩ :=
              Fin.snoc_castSucc (α := fun _ => Fin m) i_new idx ⟨u.val, huk⟩
            simpa [hsnoc] using hx
          · rintro ⟨u, huj, hx⟩
            refine ⟨Fin.castSucc u, huj, ?_⟩
            simpa [idx', Fin.snoc_castSucc] using hx
        simpa [idx', Fin.snoc_castSucc, Fin.val_castSucc, hpre_j₀] using
          (isWellSpread_iff.mp hws) j₀

/-- **Lemma `lem:forest fails` / `lem:hardness amplification intro`** (`intro.tex:179-187`,
`HittingProof.tex:177-183, 380-388`): for an `(ℓ, L, t)`-list recoverable code `C` (with `t ≤ n`)
and a size-`m` forest `F` of valid depth-`q` decision trees,
`Pr[F (L + 1)-succeeds on O] ≤ (m * L * 2^{-(n - t)}) ^ (ℓ / q)`. -/
theorem prob_forestSucceeds_le
    {C : Finset ((i : ι) → α i)} {ℓ L t q m : ℕ}
    (hC : IsListRecoverable C ℓ L t) (ht : t ≤ Fintype.card ι)
    (F : Fin m → DecisionTree (Sigma α) ((i : ι) → α i))
    (hvalid : ∀ j, IsValidTree (F j)) (hdepth : ∀ j, (F j).depth ≤ q) :
    unifProb (fun O : Sigma α → Bool => ForestSucceeds C F (L + 1) O) ≤
      ((m : ℝ) * (L : ℝ) * (2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) ^ (ℓ / q) := by
  classical
  let r : ℕ := ℓ / q
  by_cases hr0 : r = 0
  · rw [show ℓ / q = 0 from hr0, pow_zero]
    exact unifProb_le_one _
  · have hqr : q * r ≤ ℓ := Nat.mul_div_le ℓ q
    have hr1 : (r - 1) * q ≤ ℓ := by
      calc (r - 1) * q ≤ r * q := Nat.mul_le_mul_right q (Nat.sub_le r 1)
        _ = q * r := mul_comm r q
        _ ≤ ℓ := hqr
    -- Union bound over all `idx : Fin r → Fin m`.
    have hsub : (Finset.univ.filter fun O : Sigma α → Bool => ForestSucceeds C F (L + 1) O) ⊆
        (Finset.univ : Finset (Fin r → Fin m)).biUnion fun idx =>
          Finset.univ.filter fun O : Sigma α → Bool =>
            IsWellSpread (fun j => F (idx j)) t O ∧
            ForestSucceeds C (fun j => F (idx j)) r O := by
      intro O hO
      obtain ⟨idx, hws, hsuc⟩ :=
        exists_wellSpread_of_forestSucceeds hC ht F hvalid hdepth O (Finset.mem_filter.mp hO).2 hr1
      exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx,
        Finset.mem_filter.mpr ⟨Finset.mem_univ O, hws, hsuc⟩⟩
    have hcard_le :
        ((Finset.univ.filter fun O : Sigma α → Bool => ForestSucceeds C F (L + 1) O).card : ℝ) ≤
          ∑ idx : Fin r → Fin m,
            ((Finset.univ.filter fun O : Sigma α → Bool =>
              IsWellSpread (fun j => F (idx j)) t O ∧
              ForestSucceeds C (fun j => F (idx j)) r O).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have htot_pos : (0 : ℝ) ≤ (Fintype.card (Sigma α → Bool) : ℝ) := Nat.cast_nonneg _
    calc unifProb (fun O : Sigma α → Bool => ForestSucceeds C F (L + 1) O)
        = ((Finset.univ.filter fun O : Sigma α → Bool => ForestSucceeds C F (L + 1) O).card : ℝ) /
            (Fintype.card (Sigma α → Bool) : ℝ) := by
          rw [unifProb_eq]
      _ ≤ (∑ idx : Fin r → Fin m,
            ((Finset.univ.filter fun O : Sigma α → Bool =>
              IsWellSpread (fun j => F (idx j)) t O ∧
              ForestSucceeds C (fun j => F (idx j)) r O).card : ℝ)) /
            (Fintype.card (Sigma α → Bool) : ℝ) :=
          div_le_div_of_nonneg_right hcard_le htot_pos
      _ = ∑ idx : Fin r → Fin m,
            unifProb (fun O : Sigma α → Bool =>
              IsWellSpread (fun j => F (idx j)) t O ∧
              ForestSucceeds C (fun j => F (idx j)) r O) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [unifProb_eq]
      _ ≤ ∑ _idx : Fin r → Fin m,
            ((L : ℝ) * (2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) ^ r :=
          Finset.sum_le_sum fun idx _ =>
            prob_wellSpread_and_succeeds_le hC ht (fun j => F (idx j))
              (fun j => hvalid (idx j)) (fun j => hdepth (idx j)) hqr
      _ = ((m : ℝ) ^ r) * ((L : ℝ) * (2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) ^ r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ = ((m : ℝ) * (L : ℝ) * (2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) ^ r := by
          rw [← mul_pow, mul_assoc]

/-- Corollary of `prob_forestSucceeds_le` for arbitrary (not necessarily valid) depth-`q` forests,
applying `makeValid` (`Preliminaries.tex:70`) at an additive depth cost of `Fintype.card ι`. -/
theorem prob_forestSucceeds_le_of_depth
    {C : Finset ((i : ι) → α i)} {ℓ L t q m : ℕ}
    (hC : IsListRecoverable C ℓ L t) (ht : t ≤ Fintype.card ι)
    (F : Fin m → DecisionTree (Sigma α) ((i : ι) → α i))
    (hdepth : ∀ j, (F j).depth ≤ q) :
    unifProb (fun O : Sigma α → Bool => ForestSucceeds C F (L + 1) O) ≤
      ((m : ℝ) * (L : ℝ) * (2 : ℝ)⁻¹ ^ (Fintype.card ι - t)) ^ (ℓ / (q + Fintype.card ι)) := by
  let F' : Fin m → DecisionTree (Sigma α) ((i : ι) → α i) := fun j => makeValid (F j)
  have heq : ∀ O : Sigma α → Bool,
      ForestSucceeds C F (L + 1) O ↔ ForestSucceeds C F' (L + 1) O := by
    intro O
    simp only [forestSucceeds_iff, forestHits_eq, F', eval_makeValid]
  rw [unifProb_congr heq]
  exact prob_forestSucceeds_le hC ht F' (fun j => isValidTree_makeValid (F j))
    (fun j => (depth_makeValid_le (F j)).trans (Nat.add_le_add_right (hdepth j) _))

end ForestHardness

end Papers.arxiv_2510_03645
