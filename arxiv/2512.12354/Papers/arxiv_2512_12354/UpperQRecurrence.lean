module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354, https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12354.UpperQLastEvenMap

import Mathlib.Data.Fintype.Sum

/-!
# Combinatorial Recurrence for Upper-Bounded Generalized Carlitz--Arndt Compositions

Formalizes the combinatorial proof of the linear recurrence for `ca_{\le k}(n)` via the
auxiliary compositions `Q_{\le k}(n)` from Section 4 of Brian Hopkins and Aram Tangboonduangjit,
*"Arndt and Carlitz Compositions"* (`ArndtCarlitz.tex`,
`arXiv:2512.12354`), built on `Papers.arxiv_2512_12354.UpperQLastEvenMap`:

- **Trailing-part bijections (`\label{lek}`, `\eqref{last1}`, `\eqref{laste}`)**:
  `Papers.arxiv_2512_12354.upperQLastOneEquiv : UpperQLastOne k (n + 1) ≃ UpperQComposition k n`
  (imported from `Papers.arxiv_2512_12354.UpperQLastEvenMap`),
  `Papers.arxiv_2512_12354.upperQLastEvenSumEquiv` realizing
  `Q^e_{\le k}(n + k + 3) ⊕ 2 Q_{\le k}(n) ≃ 2 Q_{\le k}(n + k + 1)`, and
  `Papers.arxiv_2512_12354.upperQEquivRecurrence` realizing
  `Q_{\le k}(n + k + 3) ⊕ 2 Q_{\le k}(n) ≃ Q_{\le k}(n + k + 2) ⊕ 2 Q_{\le k}(n + k + 1)`.
- **Recurrence relations**:
  `Papers.arxiv_2512_12354.upperQCount_rec_add`,
  `Papers.arxiv_2512_12354.upperQCount_rec_int`,
  `Papers.arxiv_2512_12354.caUpperCount_rec_bij`, and
  `Papers.arxiv_2512_12354.caUpperCount_lek_of_bij` combining the initial values from
  `Papers.arxiv_2512_12354.Compositions` with the combinatorial recurrence.
- **Concrete table verification and counterexample**:
  `Papers.arxiv_2512_12354.upperQ_tabqbij_checks` verifying the counts and all 24 correspondence
  pairs of Table `\label{tabqbij}` (`k = 1, n = 6`) against the corrected targets, and
  `Papers.arxiv_2512_12354.upperQLastOne_six_not_equiv_upperQ_six`.

## Main declarations

- `Papers.arxiv_2512_12354.upperQLastEvenSumEquiv`,
  `Papers.arxiv_2512_12354.upperQLastEvenSumEquiv_apply`,
  `Papers.arxiv_2512_12354.upperQLastEvenSumEquiv_symm_apply`,
  `Papers.arxiv_2512_12354.upperQEquivRecurrence`.
- `Papers.arxiv_2512_12354.upperQCount_rec_add`,
  `Papers.arxiv_2512_12354.upperQCount_rec_int`,
  `Papers.arxiv_2512_12354.caUpperCount_rec_bij`,
  `Papers.arxiv_2512_12354.caUpperCount_lek_of_bij`.
- `Papers.arxiv_2512_12354.mkUpperQLastOne`,
  `Papers.arxiv_2512_12354.mkUpperQLastOne_def`,
  `Papers.arxiv_2512_12354.mkUpperQLastEven`,
  `Papers.arxiv_2512_12354.mkUpperQLastEven_def`,
  `Papers.arxiv_2512_12354.upperQ_tabqbij_checks`,
  `Papers.arxiv_2512_12354.upperQLastOne_six_not_equiv_upperQ_six`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`):

- Section 4 (`\label{lek}`, `\eqref{last1}`, `\eqref{laste}`, Table `\label{tabqbij}`):
  `Papers.arxiv_2512_12354.upperQLastEvenSumEquiv`,
  `Papers.arxiv_2512_12354.upperQEquivRecurrence`,
  `Papers.arxiv_2512_12354.upperQCount_rec_add`,
  `Papers.arxiv_2512_12354.upperQCount_rec_int`,
  `Papers.arxiv_2512_12354.caUpperCount_rec_bij`,
  `Papers.arxiv_2512_12354.caUpperCount_lek_of_bij`,
  `Papers.arxiv_2512_12354.upperQ_tabqbij_checks`,
  `Papers.arxiv_2512_12354.upperQLastOne_six_not_equiv_upperQ_six`.

## Formalization Notes

1. In the caption of Table `\label{tabqbij}` (Section 4), the two bijections are printed as
   `Q^1_{\le 1}(6) ≅ Q_{\le 1}(6)` and `Q^e_{\le 1}(6) ∪ 2Q_{\le 2}(2) ≅ 2Q_{\le 1}(4)` rather
   than `Q^1_{\le 1}(6) ≅ Q_{\le 1}(5)` and `Q^e_{\le 1}(6) ∪ 2Q_{\le 1}(2) ≅ 2Q_{\le 1}(4)`
   (while the table column headers print `Q_{\le 1}(5)` and `2Q_{\le 1}(2)`). Both counts
   (`|Q^1_{\le 1}(6)| = 12 = q_{\le 1}(5) ≠ 20 = q_{\le 1}(6)`) and all entries are verified in
   `Papers.arxiv_2512_12354.upperQ_tabqbij_checks`, and the refutation of the misprinted target
   is proved in `Papers.arxiv_2512_12354.upperQLastOne_six_not_equiv_upperQ_six`.
-/

public section

namespace Papers.arxiv_2512_12354

section UpperRecurrenceBody

private lemma splitTrailing_append_rep_ones_ge {k n : ℕ} (q : UpperQComposition k n) :
    let l := q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one
    l.getLast? = some EvenOnePart.one ∧ ¬ (splitTrailing EvenOnePart.one l).2 ≤ k ∧
      (splitTrailing EvenOnePart.one l).1 ++
        List.replicate ((splitTrailing EvenOnePart.one l).2 - (k + 1)) EvenOnePart.one =
          q.1.blocks := by
  have hlast1 :
      (q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one).getLast? =
        some EvenOnePart.one := by
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_replicate]; simp
  refine ⟨hlast1, ?_⟩
  rcases upperQ_suffix_cases ((isUpperQ_iff k _).mp q.2).1 ((isUpperQ_iff k _).mp q.2).2.1
    ((isUpperQ_iff k _).mp q.2).2.2 with h0 | ⟨_, _, hpre⟩ | ⟨c, v, _, hc1, _, _, _, _, hc⟩
  · have hsplit :
        splitTrailing EvenOnePart.one (q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one) =
          ([], k + 1) := by
      rw [h0, List.nil_append]
      exact splitTrailing_append_replicate EvenOnePart.one (c := []) (by simp) (k + 1)
    rw [hsplit]; simp [h0]
  · have hsplit :
        splitTrailing EvenOnePart.one (q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one) =
          (q.1.blocks, k + 1) :=
      splitTrailing_append_replicate EvenOnePart.one (by rw [hpre]; simp) (k + 1)
    rw [hsplit]; simp
  · have hsplit :
        splitTrailing EvenOnePart.one (q.1.blocks ++ List.replicate (k + 1) EvenOnePart.one) =
          (c, v + (k + 1)) := by
      rw [hc, List.append_assoc, ← List.replicate_add]
      exact splitTrailing_append_replicate EvenOnePart.one hc1 _
    rw [hsplit]; exact ⟨by omega, by simp [hc]⟩

private lemma upperQLastEvenSumFwd_inl_zero_prime {k n : ℕ}
    {q : UpperQLastEven k (n + k + 3)}
    (hlast : q.1.1.blocks.getLast? = some (.evenSucc 0))
    (hp : q.1.1.blocks.dropLast.getLast? = some .onePrime) :
    let p := lastEven_zero_prime_proofs hlast hp
    upperQLastEvenSumFwd k n (Sum.inl q) = Sum.inr ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩ := by
  rw [upperQLastEvenSumFwd_inl]
  split
  · exact dite_eq_left hp
  all_goals rename_i h'; exfalso; rw [hlast] at h'; cases h'

private lemma upperQLastEvenSumFwd_inl_zero_nonPrime {k n : ℕ}
    {q : UpperQLastEven k (n + k + 3)}
    (hlast : q.1.1.blocks.getLast? = some (.evenSucc 0))
    (hp : q.1.1.blocks.dropLast.getLast? ≠ some .onePrime) :
    let p := lastEven_zero_nonPrime_proofs hlast hp
    upperQLastEvenSumFwd k n (Sum.inl q) =
      Sum.inl ⟨⟨q.1.1.blocks.dropLast, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩ := by
  rw [upperQLastEvenSumFwd_inl]
  split
  · exact dite_eq_right hp
  all_goals rename_i h'; exfalso; rw [hlast] at h'; cases h'

private lemma upperQLastEvenSumFwd_inl_succ {k n m' : ℕ}
    {q : UpperQLastEven k (n + k + 3)}
    (hlast : q.1.1.blocks.getLast? = some (.evenSucc (m' + 1))) :
    let p := lastEven_succ_proofs hlast
    upperQLastEvenSumFwd k n (Sum.inl q) =
      Sum.inr ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩ := by
  rw [upperQLastEvenSumFwd_inl]
  split
  · rename_i h'; exfalso; rw [hlast] at h'; cases h'
  · rename_i m'' h'
    have hm : m'' = m' := by rw [hlast] at h'; cases h'; rfl
    subst hm; rfl
  all_goals rename_i h'; exfalso; rw [hlast] at h'; cases h'

private lemma upperQLastEvenSumBwd_inl_evenSucc {k n m : ℕ}
    {q : UpperQComposition k (n + k + 1)}
    (hlast : q.1.blocks.getLast? = some (.evenSucc m)) :
    let p := bwd_even_append_zero_proofs hlast
    upperQLastEvenSumBwd k n (Sum.inl q) =
      Sum.inl ⟨⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩, ⟨0, by simp⟩⟩ := by
  rw [upperQLastEvenSumBwd_inl]
  split
  · rfl
  all_goals rename_i h'; exfalso; rw [hlast] at h'; cases h'

private lemma upperQLastEvenSumBwd_inl_one_le {k n : ℕ}
    {q : UpperQComposition k (n + k + 1)}
    (hlast : q.1.blocks.getLast? = some .one)
    (hv : (splitTrailing .one q.1.blocks).2 ≤ k) :
    let p := bwd_ones_le_proofs hlast hv
    upperQLastEvenSumBwd k n (Sum.inl q) =
      Sum.inl ⟨⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩⟩, ⟨0, by simp⟩⟩ := by
  rw [upperQLastEvenSumBwd_inl]
  split
  · rename_i h'; exfalso; rw [hlast] at h'; cases h'
  · exact dite_eq_left hv
  all_goals rename_i h'; exfalso; rw [hlast] at h'; cases h'

private lemma upperQLastEvenSumBwd_inl_one_gt {k n : ℕ}
    {q : UpperQComposition k (n + k + 1)}
    (hlast : q.1.blocks.getLast? = some .one)
    (hv : ¬ (splitTrailing .one q.1.blocks).2 ≤ k) :
    let p := bwd_ones_gt_proofs hlast hv
    upperQLastEvenSumBwd k n (Sum.inl q) =
      Sum.inr (Sum.inl ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩) := by
  rw [upperQLastEvenSumBwd_inl]
  split
  · rename_i h'; exfalso; rw [hlast] at h'; cases h'
  · exact dite_eq_right hv
  all_goals rename_i h'; exfalso; rw [hlast] at h'; cases h'

private lemma upperQLastEvenSumBwd_inr_evenSucc {k n m : ℕ}
    {q : UpperQComposition k (n + k + 1)}
    (hlast : q.1.blocks.getLast? = some (.evenSucc m)) :
    let p := bwd_inr_even_proofs hlast
    upperQLastEvenSumBwd k n (Sum.inr q) =
      Sum.inl ⟨⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩, ⟨m + 1, by simp⟩⟩ := by
  rw [upperQLastEvenSumBwd_inr]
  split
  · rename_i m' h'
    have hm : m' = m := by rw [hlast] at h'; cases h'; rfl
    subst hm; rfl
  all_goals rename_i h'; exfalso; rw [hlast] at h'; cases h'

private lemma upperQLastEvenSumBwd_inr_one_le {k n : ℕ}
    {q : UpperQComposition k (n + k + 1)}
    (hlast : q.1.blocks.getLast? = some .one)
    (hv : (splitTrailing .one q.1.blocks).2 ≤ k) :
    let p := bwd_ones_le_proofs hlast hv
    upperQLastEvenSumBwd k n (Sum.inr q) =
      Sum.inl ⟨⟨⟨_, bwd_inr_ones_le_sum p.1⟩, (isUpperQ_iff k _).mpr p.2.2.2.2⟩,
        ⟨0, by simp⟩⟩ := by
  rw [upperQLastEvenSumBwd_inr]
  split
  · rename_i h'; exfalso; rw [hlast] at h'; cases h'
  · exact dite_eq_left hv
  all_goals rename_i h'; exfalso; rw [hlast] at h'; cases h'

private lemma upperQLastEvenSumBwd_inr_one_gt {k n : ℕ}
    {q : UpperQComposition k (n + k + 1)}
    (hlast : q.1.blocks.getLast? = some .one)
    (hv : ¬ (splitTrailing .one q.1.blocks).2 ≤ k) :
    let p := bwd_ones_gt_proofs hlast hv
    upperQLastEvenSumBwd k n (Sum.inr q) =
      Sum.inr (Sum.inr ⟨⟨_, p.1⟩, (isUpperQ_iff k _).mpr p.2⟩) := by
  rw [upperQLastEvenSumBwd_inr]
  split
  · rename_i h'; exfalso; rw [hlast] at h'; cases h'
  · exact dite_eq_right hv
  all_goals rename_i h'; exfalso; rw [hlast] at h'; cases h'

private lemma upperQLastEvenSum_left_inv_inl (k n : ℕ) (q : UpperQLastEven k (n + k + 3)) :
    upperQLastEvenSumBwd k n (upperQLastEvenSumFwd k n (Sum.inl q)) = Sum.inl q := by
  rcases q with ⟨⟨⟨blocks, hsum⟩, hq⟩, ⟨m, hlast⟩⟩
  cases m with
  | zero =>
    by_cases hp : blocks.dropLast.getLast? = some EvenOnePart.onePrime
    · rw [upperQLastEvenSumFwd_inl_zero_prime hlast hp]
      have heq := eq_dropLast_append_of_getLast? hlast
      have hq' := (isUpperQ_iff k _).mp hq
      obtain ⟨c, u, hu, huk, hc1, hc', hc_eq, _, _, _, _⟩ :=
        upperQCond_swap_trailing_onePrime_of_append_evenSucc (heq ▸ hq'.1) (heq ▸ hq'.2.1) hp
      have hcu : splitTrailing EvenOnePart.onePrime blocks.dropLast = (c, u) := by
        rw [hc_eq]; exact splitTrailing_append_replicate EvenOnePart.onePrime hc' u
      have hlast1 : ((splitTrailing EvenOnePart.onePrime blocks.dropLast).1 ++
          List.replicate (splitTrailing EvenOnePart.onePrime blocks.dropLast).2
            EvenOnePart.one).getLast? = some EvenOnePart.one := by
        rw [hcu, List.getLast?_append_of_ne_nil _ (by simp [show u ≠ 0 by omega]),
          List.getLast?_replicate]; simp [show u ≠ 0 by omega]
      have hv1 : (splitTrailing EvenOnePart.one
          ((splitTrailing EvenOnePart.onePrime blocks.dropLast).1 ++
            List.replicate (splitTrailing EvenOnePart.onePrime blocks.dropLast).2
              EvenOnePart.one)).2 ≤ k := by
        rw [hcu, splitTrailing_append_replicate EvenOnePart.one hc1 u]; exact huk
      rw [upperQLastEvenSumBwd_inr_one_le]
      · refine congrArg Sum.inl (Subtype.ext (Subtype.ext (EvenOneComposition.ext ?_)))
        dsimp only
        rw [hcu, splitTrailing_append_replicate EvenOnePart.one hc1 u, ← hc_eq, ← heq]
      · exact hlast1
      · exact hv1
    · rw [upperQLastEvenSumFwd_inl_zero_nonPrime hlast hp]
      have heq := eq_dropLast_append_of_getLast? hlast
      have hq' := (isUpperQ_iff k _).mp hq
      have hdrop := upperQCond_of_append_evenSucc_nonPrime (heq ▸ hq'.1) (heq ▸ hq'.2.1) hp
      cases hlast_pre : blocks.dropLast.getLast? with
      | none =>
        have hnil : blocks.dropLast = [] := List.getLast?_eq_none_iff.mp hlast_pre
        dsimp only at heq; rw [hnil, List.nil_append] at heq
        have hsum' : (blocks.map EvenOnePart.val).sum = 2 := by rw [heq]; rfl
        omega
      | some x => cases x with
        | evenSucc m' =>
          rw [upperQLastEvenSumBwd_inl_evenSucc hlast_pre]
          exact congrArg Sum.inl (Subtype.ext (Subtype.ext (EvenOneComposition.ext heq.symm)))
        | one =>
          obtain ⟨c, v, hv, hc1, hcv⟩ := exists_suffix_replicate_of_getLast? hlast_pre
          have hcv_split : splitTrailing EvenOnePart.one blocks.dropLast = (c, v) := by
            rw [hcv]; exact splitTrailing_append_replicate EvenOnePart.one hc1 v
          have hle : (splitTrailing EvenOnePart.one blocks.dropLast).2 ≤ k := by
            have hall := hdrop.2.2.2
            rw [hcv, runLengthEncode_append_replicate_of_ne hv hc1] at hall
            rw [hcv_split]; exact hall (.one, v) (by simp) (Or.inl rfl)
          rw [upperQLastEvenSumBwd_inl_one_le hlast_pre hle]
          exact congrArg Sum.inl (Subtype.ext (Subtype.ext (EvenOneComposition.ext heq.symm)))
        | onePrime => exact absurd hlast_pre hdrop.2.2.1
  | succ m' =>
    rw [upperQLastEvenSumFwd_inl_succ hlast]
    have heq := eq_dropLast_append_of_getLast? hlast
    have hlast' : (blocks.dropLast ++ [EvenOnePart.evenSucc m']).getLast? =
        some (.evenSucc m') := by simp
    rw [upperQLastEvenSumBwd_inr_evenSucc hlast']
    refine congrArg Sum.inl (Subtype.ext (Subtype.ext (EvenOneComposition.ext ?_)))
    simpa [List.dropLast_concat] using heq.symm

private lemma upperQLastEvenSum_left_inv_inr_inl (k n : ℕ) (q : UpperQComposition k n) :
    upperQLastEvenSumBwd k n (upperQLastEvenSumFwd k n (Sum.inr (Sum.inl q))) =
      Sum.inr (Sum.inl q) := by
  obtain ⟨hlast1, hgt, hblocks⟩ := splitTrailing_append_rep_ones_ge q
  rw [upperQLastEvenSumFwd_inr_inl, upperQLastEvenSumBwd_inl_one_gt hlast1 hgt]
  exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (EvenOneComposition.ext hblocks))

private lemma upperQLastEvenSum_left_inv_inr_inr (k n : ℕ) (q : UpperQComposition k n) :
    upperQLastEvenSumBwd k n (upperQLastEvenSumFwd k n (Sum.inr (Sum.inr q))) =
      Sum.inr (Sum.inr q) := by
  obtain ⟨hlast1, hgt, hblocks⟩ := splitTrailing_append_rep_ones_ge q
  rw [upperQLastEvenSumFwd_inr_inr, upperQLastEvenSumBwd_inr_one_gt hlast1 hgt]
  exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (EvenOneComposition.ext hblocks))

private lemma upperQLastEvenSum_right_inv_inl (k n : ℕ) (q : UpperQComposition k (n + k + 1)) :
    upperQLastEvenSumFwd k n (upperQLastEvenSumBwd k n (Sum.inl q)) = Sum.inl q := by
  rcases q with ⟨⟨blocks, hsum⟩, hq⟩
  cases hlast : blocks.getLast? with
  | none =>
    have hnil : blocks = [] := List.getLast?_eq_none_iff.mp hlast
    rw [hnil] at hsum; simp at hsum
  | some x => cases x with
    | onePrime => exact absurd hlast ((isUpperQ_iff k _).mp hq).2.2
    | evenSucc m =>
      rw [upperQLastEvenSumBwd_inl_evenSucc hlast]
      have hlast0 : (blocks ++ [EvenOnePart.evenSucc 0]).getLast? = some (.evenSucc 0) := by simp
      have hnp : (blocks ++ [EvenOnePart.evenSucc 0]).dropLast.getLast? ≠
          some EvenOnePart.onePrime := by simp [hlast]
      rw [upperQLastEvenSumFwd_inl_zero_nonPrime hlast0 hnp]
      exact congrArg Sum.inl (Subtype.ext (EvenOneComposition.ext (by simp)))
    | one =>
      by_cases hv : (splitTrailing EvenOnePart.one blocks).2 ≤ k
      · rw [upperQLastEvenSumBwd_inl_one_le hlast hv]
        have hlast0 : (blocks ++ [EvenOnePart.evenSucc 0]).getLast? =
            some (.evenSucc 0) := by simp
        have hnp : (blocks ++ [EvenOnePart.evenSucc 0]).dropLast.getLast? ≠
            some EvenOnePart.onePrime := by simp [hlast]
        rw [upperQLastEvenSumFwd_inl_zero_nonPrime hlast0 hnp]
        exact congrArg Sum.inl (Subtype.ext (EvenOneComposition.ext (by simp)))
      · rw [upperQLastEvenSumBwd_inl_one_gt hlast hv, upperQLastEvenSumFwd_inr_inl]
        obtain ⟨heq, _⟩ := splitTrailing_spec EvenOnePart.one blocks
        have h1v := one_le_splitTrailing_of_getLast? hlast
        refine congrArg Sum.inl (Subtype.ext (EvenOneComposition.ext ?_))
        dsimp only; rw [List.append_assoc, ← List.replicate_add,
          show (splitTrailing EvenOnePart.one blocks).2 - (k + 1) + (k + 1) =
            (splitTrailing EvenOnePart.one blocks).2 by omega]
        exact heq.symm

private lemma upperQLastEvenSum_right_inv_inr (k n : ℕ) (q : UpperQComposition k (n + k + 1)) :
    upperQLastEvenSumFwd k n (upperQLastEvenSumBwd k n (Sum.inr q)) = Sum.inr q := by
  rcases q with ⟨⟨blocks, hsum⟩, hq⟩
  cases hlast : blocks.getLast? with
  | none =>
    have hnil : blocks = [] := List.getLast?_eq_none_iff.mp hlast
    rw [hnil] at hsum; simp at hsum
  | some x => cases x with
    | onePrime => exact absurd hlast ((isUpperQ_iff k _).mp hq).2.2
    | evenSucc m =>
      rw [upperQLastEvenSumBwd_inr_evenSucc hlast]
      have hlast' : (blocks.dropLast ++ [EvenOnePart.evenSucc (m + 1)]).getLast? =
          some (.evenSucc (m + 1)) := by simp
      rw [upperQLastEvenSumFwd_inl_succ hlast']
      refine congrArg Sum.inr (Subtype.ext (EvenOneComposition.ext ?_))
      simpa [List.dropLast_concat] using (eq_dropLast_append_of_getLast? hlast).symm
    | one =>
      by_cases hv : (splitTrailing EvenOnePart.one blocks).2 ≤ k
      · rw [upperQLastEvenSumBwd_inr_one_le hlast hv]
        obtain ⟨heq, _⟩ := splitTrailing_spec EvenOnePart.one blocks
        have h1v := one_le_splitTrailing_of_getLast? hlast
        have hc' : (splitTrailing EvenOnePart.one blocks).1.getLast? ≠
            some EvenOnePart.onePrime := splitTrailing_one_nonPrime (q := ⟨⟨blocks, hsum⟩, hq⟩)
        have hlast0 : (((splitTrailing EvenOnePart.one blocks).1 ++
            List.replicate (splitTrailing EvenOnePart.one blocks).2 EvenOnePart.onePrime) ++
              [EvenOnePart.evenSucc 0]).getLast? = some (.evenSucc 0) := by simp
        have hlast_prime : (((splitTrailing EvenOnePart.one blocks).1 ++
            List.replicate (splitTrailing EvenOnePart.one blocks).2 EvenOnePart.onePrime) ++
              [EvenOnePart.evenSucc 0]).dropLast.getLast? = some EvenOnePart.onePrime := by
          rw [List.dropLast_concat,
            List.getLast?_append_of_ne_nil _ (by simp [show (splitTrailing .one blocks).2 ≠ 0 by
              omega]), List.getLast?_replicate]
          simp [show (splitTrailing EvenOnePart.one blocks).2 ≠ 0 by omega]
        rw [upperQLastEvenSumFwd_inl_zero_prime hlast0 hlast_prime]
        refine congrArg Sum.inr (Subtype.ext (EvenOneComposition.ext ?_))
        dsimp only; rw [List.dropLast_concat, splitTrailing_append_replicate .onePrime hc']
        exact heq.symm
      · rw [upperQLastEvenSumBwd_inr_one_gt hlast hv, upperQLastEvenSumFwd_inr_inr]
        obtain ⟨heq, _⟩ := splitTrailing_spec EvenOnePart.one blocks
        have h1v := one_le_splitTrailing_of_getLast? hlast
        refine congrArg Sum.inr (Subtype.ext (EvenOneComposition.ext ?_))
        dsimp only; rw [List.append_assoc, ← List.replicate_add,
          show (splitTrailing EvenOnePart.one blocks).2 - (k + 1) + (k + 1) =
            (splitTrailing EvenOnePart.one blocks).2 by omega]
        exact heq.symm

/-- Bijection `\eqref{laste}`:
`Q^e_{\le k}(n + k + 3) ⊕ (Q_{\le k}(n) ⊕ Q_{\le k}(n)) ≃`
`Q_{\le k}(n + k + 1) ⊕ Q_{\le k}(n + k + 1)`. -/
def upperQLastEvenSumEquiv (k n : ℕ) :
    UpperQLastEven k (n + k + 3) ⊕ (UpperQComposition k n ⊕ UpperQComposition k n) ≃
      UpperQComposition k (n + k + 1) ⊕ UpperQComposition k (n + k + 1) where
  toFun := upperQLastEvenSumFwd k n
  invFun := upperQLastEvenSumBwd k n
  left_inv
    | Sum.inl q => upperQLastEvenSum_left_inv_inl k n q
    | Sum.inr (Sum.inl q) => upperQLastEvenSum_left_inv_inr_inl k n q
    | Sum.inr (Sum.inr q) => upperQLastEvenSum_left_inv_inr_inr k n q
  right_inv
    | Sum.inl q => upperQLastEvenSum_right_inv_inl k n q
    | Sum.inr q => upperQLastEvenSum_right_inv_inr k n q

@[simp] theorem upperQLastEvenSumEquiv_apply (k n : ℕ)
    (x : UpperQLastEven k (n + k + 3) ⊕ (UpperQComposition k n ⊕ UpperQComposition k n)) :
    upperQLastEvenSumEquiv k n x = upperQLastEvenSumFwd k n x := by rfl

@[simp] theorem upperQLastEvenSumEquiv_symm_apply (k n : ℕ)
    (y : UpperQComposition k (n + k + 1) ⊕ UpperQComposition k (n + k + 1)) :
    (upperQLastEvenSumEquiv k n).symm y = upperQLastEvenSumBwd k n y := by rfl

/-- Combined bijective recurrence for `Q_{\le k}(n)`:
`Q_{\le k}(n + k + 3) ⊕ 2 Q_{\le k}(n) ≃ Q_{\le k}(n + k + 2) ⊕ 2 Q_{\le k}(n + k + 1)`. -/
def upperQEquivRecurrence (k n : ℕ) :
    UpperQComposition k (n + k + 3) ⊕ (UpperQComposition k n ⊕ UpperQComposition k n) ≃
      UpperQComposition k (n + k + 2) ⊕
        (UpperQComposition k (n + k + 1) ⊕ UpperQComposition k (n + k + 1)) :=
  (Equiv.sumCongr (upperQEquivLastOneSumLastEven (by omega : 1 ≤ n + k + 3))
    (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans <|
      Equiv.sumCongr (upperQLastOneEquiv k (n + k + 2)) (upperQLastEvenSumEquiv k n)

/-- Natural-number recurrence for `upperQCount` proved combinatorially via
`Papers.arxiv_2512_12354.upperQEquivRecurrence`. -/
theorem upperQCount_rec_add (k n : ℕ) :
    upperQCount k (n + k + 3) + 2 * upperQCount k n =
      upperQCount k (n + k + 2) + 2 * upperQCount k (n + k + 1) := by
  have h := Fintype.card_congr (upperQEquivRecurrence k n)
  simp only [Fintype.card_sum, ← upperQCount_def] at h
  omega

/-- Index-shifted integer recurrence for `upperQCount` (`m ≥ k + 3`), proved combinatorially. -/
theorem upperQCount_rec_int {k m : ℕ} (hm : k + 3 ≤ m) :
    (upperQCount k m : ℤ) =
      upperQCount k (m - 1) + 2 * upperQCount k (m - 2) - 2 * upperQCount k (m - k - 3) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := upperQCount_rec_add k n
  rw [show n + (k + 3) = n + k + 3 by omega, show n + k + 3 - 1 = n + k + 2 by omega,
    show n + k + 3 - 2 = n + k + 1 by omega, show n + k + 3 - k - 3 = n by omega]
  omega

/-- Combinatorial proof of the compact recurrence for `caUpperCount` (`m ≥ k + 3`), combining
`\label{acupperQ}` and `\label{lek}`. -/
theorem caUpperCount_rec_bij (k m : ℕ) (hm : k + 3 ≤ m) :
    (caUpperCount k m : ℤ) =
      caUpperCount k (m - 1) + 2 * caUpperCount k (m - 2) - 2 * caUpperCount k (m - k - 3) := by
  simp only [caUpperCount_eq_upperQCount]
  exact upperQCount_rec_int hm

/-- Full statement of `\label{lek}` proved combinatorially: initial values
`ca_{\le k}(n) = 2^{n - 1}` (`n ≤ k + 2`) and `ca_{\le k}(k + 3) = 2^{k + 2} - 2` together with
the recurrence `caUpperCount_rec_bij`. -/
theorem caUpperCount_lek_of_bij (k : ℕ) :
    (∀ n ≤ k + 2, caUpperCount k n = 2 ^ (n - 1)) ∧
      caUpperCount k (k + 3) = 2 ^ (k + 2) - 2 ∧
      ∀ m, k + 3 ≤ m →
        (caUpperCount k m : ℤ) =
          caUpperCount k (m - 1) + 2 * caUpperCount k (m - 2) -
            2 * caUpperCount k (m - k - 3) :=
  ⟨fun _ hn ↦ caUpperCount_eq_two_pow_of_le hn, caUpperCount_add_three k,
    fun _ hm ↦ caUpperCount_rec_bij k _ hm⟩

/-! #### Table `tabqbij` verification (`k = 1`, `n = 6`, repaired caption) -/

/-- Construct an `UpperQLastOne k n` element from a restricted list ending in `.one`. -/
def mkUpperQLastOne (k n : ℕ) (l : List EvenOnePart)
    (hsum : (l.map EvenOnePart.val).sum = n)
    (hcond : upperQCondA l ∧ upperQCondB k l ∧ upperQCondC l)
    (hlast : l.getLast? = some .one) : UpperQLastOne k n :=
  ⟨mkUpperQ k n l hsum hcond, hlast⟩

theorem mkUpperQLastOne_def (k n : ℕ) (l : List EvenOnePart)
    (hsum : (l.map EvenOnePart.val).sum = n)
    (hcond : upperQCondA l ∧ upperQCondB k l ∧ upperQCondC l)
    (hlast : l.getLast? = some .one) :
    mkUpperQLastOne k n l hsum hcond hlast = ⟨mkUpperQ k n l hsum hcond, hlast⟩ := by rfl

/-- Construct an `UpperQLastEven k n` element from a restricted list ending in an even part. -/
def mkUpperQLastEven (k n : ℕ) (l : List EvenOnePart)
    (hsum : (l.map EvenOnePart.val).sum = n)
    (hcond : upperQCondA l ∧ upperQCondB k l ∧ upperQCondC l)
    (hlast : ∃ m, l.getLast? = some (.evenSucc m)) : UpperQLastEven k n :=
  ⟨mkUpperQ k n l hsum hcond, hlast⟩

theorem mkUpperQLastEven_def (k n : ℕ) (l : List EvenOnePart)
    (hsum : (l.map EvenOnePart.val).sum = n)
    (hcond : upperQCondA l ∧ upperQCondB k l ∧ upperQCondC l)
    (hlast : ∃ m, l.getLast? = some (.evenSucc m)) :
    mkUpperQLastEven k n l hsum hcond hlast = ⟨mkUpperQ k n l hsum hcond, hlast⟩ := by rfl

/-- Verification of counts and all pairs of Table `\label{tabqbij}` (`k = 1`, `n = 6`), confirming
the repaired targets `Q^1_{\le 1}(6) ≃ Q_{\le 1}(5)` (size `12`, vs `|Q_{\le 1}(6)| = 20`) and
`Q^e_{\le 1}(6) ⊕ 2 Q_{\le 1}(2) ≃ 2 Q_{\le 1}(4)` (size `8 + 2 * 2 = 2 * 6 = 12`). -/
theorem upperQ_tabqbij_checks :
    (upperQCount 1 5 = 12 ∧ upperQCount 1 6 = 20 ∧
      upperQLastOneCount 1 6 = 12 ∧ upperQLastEvenCount 1 6 = 8) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.evenSucc 1, .one, .one] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.evenSucc 1, .one] (by decide) (by decide)) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.evenSucc 0, .evenSucc 0, .one, .one]
          (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.evenSucc 0, .evenSucc 0, .one] (by decide) (by decide)) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.evenSucc 0, .one, .evenSucc 0, .one]
          (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.evenSucc 0, .one, .evenSucc 0] (by decide) (by decide)) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.evenSucc 0, .onePrime, .evenSucc 0, .one]
          (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.evenSucc 0, .onePrime, .evenSucc 0] (by decide) (by decide)) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.evenSucc 0, .one, .one, .one, .one]
          (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.evenSucc 0, .one, .one, .one] (by decide) (by decide)) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.one, .evenSucc 1, .one] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.one, .evenSucc 1] (by decide) (by decide)) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.one, .evenSucc 0, .evenSucc 0, .one]
          (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.one, .evenSucc 0, .evenSucc 0] (by decide) (by decide)) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.one, .evenSucc 0, .one, .one, .one]
          (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.one, .evenSucc 0, .one, .one] (by decide) (by decide)) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.onePrime, .evenSucc 1, .one] (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.onePrime, .evenSucc 1] (by decide) (by decide)) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.onePrime, .evenSucc 0, .evenSucc 0, .one]
          (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.onePrime, .evenSucc 0, .evenSucc 0] (by decide) (by decide)) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.onePrime, .evenSucc 0, .one, .one, .one]
          (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.onePrime, .evenSucc 0, .one, .one] (by decide) (by decide)) ∧
    (upperQLastOneEquiv 1 5
        (mkUpperQLastOne 1 6 [.one, .one, .one, .one, .one, .one]
          (by decide) (by decide) (by decide)) =
      mkUpperQ 1 5 [.one, .one, .one, .one, .one] (by decide) (by decide)) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inl
        (mkUpperQLastEven 1 6 [.evenSucc 2] (by decide) (by decide) ⟨2, rfl⟩)) =
      Sum.inr (mkUpperQ 1 4 [.evenSucc 1] (by decide) (by decide))) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inl
        (mkUpperQLastEven 1 6 [.evenSucc 1, .evenSucc 0] (by decide) (by decide) ⟨0, rfl⟩)) =
      Sum.inl (mkUpperQ 1 4 [.evenSucc 1] (by decide) (by decide))) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inl
        (mkUpperQLastEven 1 6 [.evenSucc 0, .evenSucc 1] (by decide) (by decide) ⟨1, rfl⟩)) =
      Sum.inr (mkUpperQ 1 4 [.evenSucc 0, .evenSucc 0] (by decide) (by decide))) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inl
        (mkUpperQLastEven 1 6 [.evenSucc 0, .evenSucc 0, .evenSucc 0]
          (by decide) (by decide) ⟨0, rfl⟩)) =
      Sum.inl (mkUpperQ 1 4 [.evenSucc 0, .evenSucc 0] (by decide) (by decide))) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inl
        (mkUpperQLastEven 1 6 [.one, .evenSucc 0, .one, .evenSucc 0]
          (by decide) (by decide) ⟨0, rfl⟩)) =
      Sum.inl (mkUpperQ 1 4 [.one, .evenSucc 0, .one] (by decide) (by decide))) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inl
        (mkUpperQLastEven 1 6 [.one, .evenSucc 0, .onePrime, .evenSucc 0]
          (by decide) (by decide) ⟨0, rfl⟩)) =
      Sum.inr (mkUpperQ 1 4 [.one, .evenSucc 0, .one] (by decide) (by decide))) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inl
        (mkUpperQLastEven 1 6 [.onePrime, .evenSucc 0, .one, .evenSucc 0]
          (by decide) (by decide) ⟨0, rfl⟩)) =
      Sum.inl (mkUpperQ 1 4 [.onePrime, .evenSucc 0, .one] (by decide) (by decide))) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inl
        (mkUpperQLastEven 1 6 [.onePrime, .evenSucc 0, .onePrime, .evenSucc 0]
          (by decide) (by decide) ⟨0, rfl⟩)) =
      Sum.inr (mkUpperQ 1 4 [.onePrime, .evenSucc 0, .one] (by decide) (by decide))) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inr (Sum.inl
        (mkUpperQ 1 2 [.evenSucc 0] (by decide) (by decide)))) =
      Sum.inl (mkUpperQ 1 4 [.evenSucc 0, .one, .one] (by decide) (by decide))) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inr (Sum.inl
        (mkUpperQ 1 2 [.one, .one] (by decide) (by decide)))) =
      Sum.inl (mkUpperQ 1 4 [.one, .one, .one, .one] (by decide) (by decide))) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inr (Sum.inr
        (mkUpperQ 1 2 [.evenSucc 0] (by decide) (by decide)))) =
      Sum.inr (mkUpperQ 1 4 [.evenSucc 0, .one, .one] (by decide) (by decide))) ∧
    (upperQLastEvenSumEquiv 1 2 (Sum.inr (Sum.inr
        (mkUpperQ 1 2 [.one, .one] (by decide) (by decide)))) =
      Sum.inr (mkUpperQ 1 4 [.one, .one, .one, .one] (by decide) (by decide))) := by
  have h5 : upperQCount 1 5 = 12 := by
    have h1 := upperQCount_table_k_one.1
    have h3 := upperQCount_table_k_one.2.2.1
    have h4 := upperQCount_table_k_one.2.2.2
    have hr := upperQCount_rec_add 1 1
    rw [show 1 + 1 + 3 = 5 from rfl, show 1 + 1 + 2 = 4 from rfl,
      show 1 + 1 + 1 = 3 from rfl] at hr
    omega
  have h6 : upperQCount 1 6 = 20 := by
    have h2 := upperQCount_table_k_one.2.1
    have h4 := upperQCount_table_k_one.2.2.2
    have hr := upperQCount_rec_add 1 2
    rw [show 2 + 1 + 3 = 6 from rfl, show 2 + 1 + 2 = 5 from rfl,
      show 2 + 1 + 1 = 4 from rfl] at hr
    omega
  have hl1 : upperQLastOneCount 1 6 = 12 := by
    rw [upperQLastOneCount_succ, h5]
  have hle : upperQLastEvenCount 1 6 = 8 := by
    have hs := upperQCount_eq_lastOne_add_lastEven (k := 1) (n := 6) (by decide); omega
  refine ⟨⟨h5, h6, hl1, hle⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact Subtype.ext (EvenOneComposition.ext rfl)
  · exact congrArg Sum.inr (Subtype.ext (EvenOneComposition.ext rfl))
  · exact congrArg Sum.inl (Subtype.ext (EvenOneComposition.ext rfl))
  · exact congrArg Sum.inr (Subtype.ext (EvenOneComposition.ext rfl))
  · exact congrArg Sum.inl (Subtype.ext (EvenOneComposition.ext rfl))
  · exact congrArg Sum.inl (Subtype.ext (EvenOneComposition.ext rfl))
  · exact congrArg Sum.inr (Subtype.ext (EvenOneComposition.ext rfl))
  · exact congrArg Sum.inl (Subtype.ext (EvenOneComposition.ext rfl))
  · exact congrArg Sum.inr (Subtype.ext (EvenOneComposition.ext rfl))
  · exact congrArg Sum.inl (Subtype.ext (EvenOneComposition.ext rfl))
  · exact congrArg Sum.inl (Subtype.ext (EvenOneComposition.ext rfl))
  · exact congrArg Sum.inr (Subtype.ext (EvenOneComposition.ext rfl))
  · exact congrArg Sum.inr (Subtype.ext (EvenOneComposition.ext rfl))

/-- Counterexample refuting the misprinted bijection `Q^1_{\le 1}(6) ≃ Q_{\le 1}(6)` in the
caption of Table `\label{tabqbij}` (`12 ≠ 20`). -/
theorem upperQLastOne_six_not_equiv_upperQ_six :
    IsEmpty (UpperQLastOne 1 6 ≃ UpperQComposition 1 6) :=
  ⟨fun e ↦ by
    have hcard := Fintype.card_congr e
    have h1 := upperQ_tabqbij_checks.1.2.2.1
    have h2 := upperQ_tabqbij_checks.1.2.1
    rw [← upperQLastOneCount_def, h1, ← upperQCount_def, h2] at hcard
    omega⟩

end UpperRecurrenceBody

end Papers.arxiv_2512_12354
