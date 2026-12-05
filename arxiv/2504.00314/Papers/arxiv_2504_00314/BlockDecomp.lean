module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "The Chung-Graham Expansion",
   arXiv:2504.00314 (v1), https://arxiv.org/abs/2504.00314 (2025). Original paper copyright (c)
   2025 Sungkon Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2504_00314.ProperBlocks

/-!
# Block Classes $\mathcal{E}_\circ$ and $\mathcal{E}$ and Unique Block Decomposition

This module formalizes the block-constructed sequence classes $\mathcal{E}_\circ$ (`InE0`) and
$\mathcal{E}$ (`InE`), their `foldr concatSeq` and `toTuple` characterizations, and unique block
decomposition (`existsUnique_blockList_of_inE`) from Section 5 of Sungkon Chang,
*"The Chung-Graham Expansion"* (`arXiv:2504.00314v1`).

## Main declarations

* `InE0`, `InE`: block-constructed sequence classes $\mathcal{E}_\circ$ and $\mathcal{E}$, with
  `inE0_iff`, `inE_iff`, `InE0.inE`, `inE0_iff_foldr_concatSeq`, `inE_iff_concatSeq`,
  `inE0_iff_toTuple`, and `inE_iff_toTuple`.
* `IsBlockListFor`, `isBlockListFor_iff`, `existsUnique_blockList_of_inE`: unique decomposition
  of every sequence in `InE d` (`2 ≤ d`) into an initial block and a list of upper proper blocks.

## Source correspondence

* `CG-Decomp-public.tex` (`arXiv:2504.00314v1`), Section 5:
  * $\mathcal{E}_\circ$ and $\mathcal{E}$ (lines 636–649, 692–697) — `InE0`, `InE`.
  * Block decomposition uniqueness (lines 700–708) — `IsBlockListFor`,
    `existsUnique_blockList_of_inE`.

## Formalization Notes

* None in this module (see `Blocks.lean` for Section 5 prose discrepancies).
-/

public section

namespace Papers.arxiv_2504_00314

/-! ### The collections `InE0` ($\mathcal{E}_\circ$) and `InE` ($\mathcal{E}$) -/

/-- The class $\mathcal{E}_\circ$: coefficient sequences obtained by concatenating a single
lower proper block with finitely many (possibly zero) upper proper blocks to its right. -/
def InE0 (d : ℕ) (ε : ℕ →₀ ℕ) : Prop :=
  ∃ b₀ : List ℕ, ∃ bs : List (List ℕ),
    IsLowerProperTuple d b₀ ∧ (∀ b ∈ bs, IsUpperProperTuple d b) ∧
      ε = ofTuple (b₀ :: bs).flatten

/-- Unfolding equivalence for `InE0`. -/
theorem inE0_iff {d : ℕ} {ε : ℕ →₀ ℕ} :
    InE0 d ε ↔
      ∃ b₀ : List ℕ, ∃ bs : List (List ℕ),
        IsLowerProperTuple d b₀ ∧ (∀ b ∈ bs, IsUpperProperTuple d b) ∧
          ε = ofTuple (b₀ :: bs).flatten :=
  Iff.rfl

/-- The class $\mathcal{E}$: coefficient sequences either in $\mathcal{E}_\circ$ or of the form
$\beta^{(n)} \vee \mu$ for `n ≥ 1` and `μ` a concatenation of upper proper blocks. -/
def InE (d : ℕ) (ε : ℕ →₀ ℕ) : Prop :=
  InE0 d ε ∨
    ∃ n ≥ 1, ∃ bs : List (List ℕ),
      (∀ b ∈ bs, IsUpperProperTuple d b) ∧
      ε = ofTuple (toTuple (maximalSeq d n) ++ bs.flatten)

/-- Unfolding equivalence for `InE`. -/
theorem inE_iff {d : ℕ} {ε : ℕ →₀ ℕ} :
    InE d ε ↔
      InE0 d ε ∨
        ∃ n ≥ 1, ∃ bs : List (List ℕ),
          (∀ b ∈ bs, IsUpperProperTuple d b) ∧
          ε = ofTuple (toTuple (maximalSeq d n) ++ bs.flatten) :=
  Iff.rfl

/-- Every sequence in `InE0 d` belongs to `InE d`. -/
theorem InE0.inE {d : ℕ} {ε : ℕ →₀ ℕ} (h : InE0 d ε) : InE d ε :=
  Or.inl h

private theorem foldr_concatSeq_ofTuple_upper {d : ℕ} {bs : List (List ℕ)}
    (hbs : ∀ b ∈ bs, IsUpperProperTuple d b) :
    (bs.map ofTuple).foldr concatSeq 0 = ofTuple bs.flatten := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := hbs b List.mem_cons_self
    simp only [List.map_cons, List.foldr_cons, List.flatten_cons]
    rw [ih (fun x hx ↦ hbs x (List.mem_cons_of_mem b hx)),
      concatSeq_ofTuple hb.seqOrd_ofTuple]

private theorem exists_upperTupleList_of_blockList {d : ℕ} {ζs : List (ℕ →₀ ℕ)}
    (hζs : ∀ ζ ∈ ζs, IsUpperProperBlock d ζ) :
    ∃ bs : List (List ℕ), (∀ b ∈ bs, IsUpperProperTuple d b) ∧ bs.map ofTuple = ζs := by
  induction ζs with
  | nil => exact ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, rfl⟩
  | cons ζ ζs' ih =>
    obtain ⟨b, hb, hζb⟩ := isUpperProperBlock_iff.mp (hζs ζ List.mem_cons_self)
    obtain ⟨bs, hbs, heq⟩ := ih (fun x hx ↦ hζs x (List.mem_cons_of_mem ζ hx))
    subst hζb
    refine ⟨b :: bs, fun x hx ↦ ?_, by simp [heq]⟩
    rcases List.mem_cons.mp hx with rfl | hx' <;> [exact hb; exact hbs x hx']

/-- Characterization of `InE0 d ε` via right-folded concatenation `concatSeq` of proper blocks. -/
theorem inE0_iff_foldr_concatSeq {d : ℕ} {ε : ℕ →₀ ℕ} :
    InE0 d ε ↔
      ∃ ζ₀ : ℕ →₀ ℕ, ∃ ζs : List (ℕ →₀ ℕ),
        IsLowerProperBlock d ζ₀ ∧ (∀ ζ ∈ ζs, IsUpperProperBlock d ζ) ∧
          ε = (ζ₀ :: ζs).foldr concatSeq 0 := by
  rw [inE0_iff]
  constructor
  · rintro ⟨b₀, bs, hb₀, hbs, rfl⟩
    refine ⟨ofTuple b₀, bs.map ofTuple, isLowerProperBlock_iff.mpr ⟨b₀, hb₀, rfl⟩, ?_, ?_⟩
    · intro ζ hζ
      rcases List.mem_map.mp hζ with ⟨b, hb, rfl⟩
      exact isUpperProperBlock_iff.mpr ⟨b, hbs b hb, rfl⟩
    · simp only [List.foldr_cons, List.flatten_cons]
      rw [foldr_concatSeq_ofTuple_upper hbs, concatSeq_ofTuple hb₀.seqOrd_ofTuple]
  · rintro ⟨ζ₀, ζs, hζ₀, hζs, rfl⟩
    rcases isLowerProperBlock_iff.mp hζ₀ with ⟨b₀, hb₀, rfl⟩
    rcases exists_upperTupleList_of_blockList hζs with ⟨bs, hbs, rfl⟩
    refine ⟨b₀, bs, hb₀, hbs, ?_⟩
    simp only [List.foldr_cons, List.flatten_cons]
    rw [foldr_concatSeq_ofTuple_upper hbs, concatSeq_ofTuple hb₀.seqOrd_ofTuple]

/-- Characterization of `InE d ε` via `concatSeq` of `maximalSeq d n` and upper proper blocks. -/
theorem inE_iff_concatSeq {d : ℕ} {ε : ℕ →₀ ℕ} :
    InE d ε ↔
      InE0 d ε ∨
        ∃ n ≥ 1, ∃ ζs : List (ℕ →₀ ℕ),
          (∀ ζ ∈ ζs, IsUpperProperBlock d ζ) ∧
          ε = concatSeq (maximalSeq d n) (ζs.foldr concatSeq 0) := by
  rw [inE_iff]
  constructor
  · rintro (h0 | ⟨n, hn, bs, hbs, rfl⟩)
    · exact Or.inl h0
    · refine Or.inr ⟨n, hn, bs.map ofTuple, ?_, ?_⟩
      · intro ζ hζ
        rcases List.mem_map.mp hζ with ⟨b, hb, rfl⟩
        exact isUpperProperBlock_iff.mpr ⟨b, hbs b hb, rfl⟩
      · rw [foldr_concatSeq_ofTuple_upper hbs]
        conv_rhs => rw [← ofTuple_toTuple (maximalSeq d n)]
        rw [concatSeq_ofTuple (by rw [ofTuple_toTuple, toTuple_length])]
  · rintro (h0 | ⟨n, hn, ζs, hζs, rfl⟩)
    · exact Or.inl h0
    · rcases exists_upperTupleList_of_blockList hζs with ⟨bs, hbs, rfl⟩
      refine Or.inr ⟨n, hn, bs, hbs, ?_⟩
      rw [foldr_concatSeq_ofTuple_upper hbs]
      conv_lhs => rw [← ofTuple_toTuple (maximalSeq d n)]
      rw [concatSeq_ofTuple (by rw [ofTuple_toTuple, toTuple_length])]

private theorem flatten_strip_trailing_zero_upper {d : ℕ} (hd : 2 ≤ d)
    {b₀ : List ℕ} (hb₀_ne : b₀ ≠ []) (hb₀_last : b₀ = [0] ∨ b₀.getLast hb₀_ne ≠ 0)
    {bs : List (List ℕ)} (hbs : ∀ b ∈ bs, IsUpperProperTuple d b) :
    ∃ bs' : List (List ℕ), (∀ b ∈ bs', IsUpperProperTuple d b) ∧
      ofTuple (b₀ :: bs).flatten = ofTuple (b₀ :: bs').flatten ∧
      (b₀ :: bs').flatten = toTuple (ofTuple (b₀ :: bs').flatten) := by
  induction bs using List.reverseRecOn with
  | nil =>
    refine ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, rfl, ?_⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    rcases hb₀_last with rfl | hlast
    · simp [ofTuple_singleton]
    · exact (toTuple_ofTuple_eq (seqOrd_ofTuple_eq_of_getLast_ne_zero hb₀_ne hlast)).symm
  | append_singleton bs b ih =>
    have hbs' : ∀ x ∈ bs, IsUpperProperTuple d x := fun x hx ↦ hbs x (List.mem_append_left _ hx)
    have hb : IsUpperProperTuple d b := hbs b (List.mem_append_right _ List.mem_cons_self)
    by_cases hb0 : b = [0]
    · subst hb0
      obtain ⟨bs', hbs'_prop, heq_of, heq_to⟩ := ih hbs'
      refine ⟨bs', hbs'_prop, ?_, heq_to⟩
      rw [← heq_of, List.flatten_cons, List.flatten_append, List.flatten_singleton,
        ← List.append_assoc, ofTuple_append_singleton_zero, List.flatten_cons]
    · have hb_ne : b ≠ [] := by
        rw [isUpperProperTuple_iff hd] at hb
        rcases hb with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
      have hb_last : b.getLast hb_ne ≠ 0 := by
        rw [isUpperProperTuple_iff hd] at hb
        rcases hb with ⟨c, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp only [List.getLast_singleton]
          intro hc0
          subst hc0
          exact hb0 rfl
        · rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
            List.getLast_append_right (List.cons_ne_nil _ _)]
          simpa using Nat.ne_of_gt (one_le_paramA hd)
      refine ⟨bs ++ [b], hbs, rfl, ?_⟩
      have hflat_eq : (b₀ :: (bs ++ [b])).flatten = (b₀ ++ bs.flatten) ++ b := by
        simp [List.flatten_cons, List.flatten_append, ← List.append_assoc]
      have hflat_ne : (b₀ :: (bs ++ [b])).flatten ≠ [] := by
        rw [hflat_eq]
        exact List.append_ne_nil_of_right_ne_nil _ hb_ne
      have hflat_last : (b₀ :: (bs ++ [b])).flatten.getLast hflat_ne ≠ 0 := by
        have hcongr : (b₀ :: (bs ++ [b])).flatten.getLast hflat_ne =
            ((b₀ ++ bs.flatten) ++ b).getLast (List.append_ne_nil_of_right_ne_nil _ hb_ne) := by
          congr 1
        rw [hcongr, List.getLast_append_right hb_ne]
        exact hb_last
      exact (toTuple_ofTuple_eq (seqOrd_ofTuple_eq_of_getLast_ne_zero hflat_ne hflat_last)).symm

/-- Every lower proper tuple `b₀` (`2 ≤ d`) is nonempty and is either `[0]` or ends with a
nonzero entry. -/
theorem lowerProper_ne_and_last {d : ℕ} (hd : 2 ≤ d) {b₀ : List ℕ}
    (hb₀ : IsLowerProperTuple d b₀) : ∃ hne : b₀ ≠ [], b₀ = [0] ∨ b₀.getLast hne ≠ 0 := by
  rw [isLowerProperTuple_iff hd] at hb₀
  rcases hb₀ with ⟨c, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · refine ⟨List.cons_ne_nil _ _, ?_⟩
    by_cases hc : c = 0
    · subst hc
      exact Or.inl rfl
    · exact Or.inr (by simpa using hc)
  · refine ⟨List.cons_ne_nil _ _, Or.inr ?_⟩
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast_append_right (List.cons_ne_nil _ _)]
    simpa using Nat.ne_of_gt (one_le_paramA hd)

/-- For `2 ≤ d`, `InE0 d ε` holds iff `toTuple ε` flattens a lower proper tuple and upper proper
tuples. -/
theorem inE0_iff_toTuple {d : ℕ} (hd : 2 ≤ d) {ε : ℕ →₀ ℕ} :
    InE0 d ε ↔
      ∃ b₀ : List ℕ, ∃ bs : List (List ℕ),
        IsLowerProperTuple d b₀ ∧ (∀ b ∈ bs, IsUpperProperTuple d b) ∧
          (b₀ :: bs).flatten = toTuple ε := by
  rw [inE0_iff]
  constructor
  · rintro ⟨b₀, bs, hb₀, hbs, rfl⟩
    obtain ⟨hb₀_ne, hb₀_last⟩ := lowerProper_ne_and_last hd hb₀
    obtain ⟨bs', hbs', heq_of, heq_to⟩ := flatten_strip_trailing_zero_upper hd hb₀_ne hb₀_last hbs
    exact ⟨b₀, bs', hb₀, hbs', by rw [heq_of, ← heq_to]⟩
  · rintro ⟨b₀, bs, hb₀, hbs, heq⟩
    exact ⟨b₀, bs, hb₀, hbs, by rw [heq, ofTuple_toTuple]⟩

/-- For `2 ≤ d`, `InE d ε` holds iff either `InE0 d ε` or `toTuple ε` flattens
`toTuple (maximalSeq d n)` followed by upper proper tuples. -/
theorem inE_iff_toTuple {d : ℕ} (hd : 2 ≤ d) {ε : ℕ →₀ ℕ} :
    InE d ε ↔
      InE0 d ε ∨
        ∃ n ≥ 1, ∃ bs : List (List ℕ),
          (∀ b ∈ bs, IsUpperProperTuple d b) ∧
          toTuple (maximalSeq d n) ++ bs.flatten = toTuple ε := by
  rw [inE_iff]
  constructor
  · rintro (h0 | ⟨n, hn, bs, hbs, rfl⟩)
    · exact Or.inl h0
    · have hb₀_ne : toTuple (maximalSeq d n) ≠ [] := toTuple_ne_nil _
      obtain ⟨bs', hbs', heq_of, heq_to⟩ := flatten_strip_trailing_zero_upper hd hb₀_ne
        (Or.inr (toTuple_getLast_ne_zero (maximalSeq_ne_zero hd hn))) hbs
      refine Or.inr ⟨n, hn, bs', hbs', ?_⟩
      change (toTuple (maximalSeq d n) :: bs').flatten =
        toTuple (ofTuple (toTuple (maximalSeq d n) ++ bs.flatten))
      have heq_of' : ofTuple (toTuple (maximalSeq d n) ++ bs.flatten) =
          ofTuple (toTuple (maximalSeq d n) :: bs').flatten := by
        simpa [List.flatten_cons] using heq_of
      rw [heq_of', ← heq_to]
  · rintro (h0 | ⟨n, hn, bs, hbs, heq⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨n, hn, bs, hbs, by rw [heq, ofTuple_toTuple]⟩

/-! ### Block decomposition uniqueness -/

/-- `IsBlockListFor d ε b₀ bs` asserts that `(b₀, bs)` is a valid decomposition of `toTuple ε`
into an initial block `b₀` (either a lower proper tuple or a maximal sequence tuple) and a list
`bs` of upper proper tuples. -/
def IsBlockListFor (d : ℕ) (ε : ℕ →₀ ℕ) (b₀ : List ℕ) (bs : List (List ℕ)) : Prop :=
  (IsLowerProperTuple d b₀ ∨ ∃ n ≥ 1, b₀ = toTuple (maximalSeq d n)) ∧
    (∀ b ∈ bs, IsUpperProperTuple d b) ∧ (b₀ :: bs).flatten = toTuple ε

/-- Unfolding equivalence for `IsBlockListFor`. -/
theorem isBlockListFor_iff {d : ℕ} {ε : ℕ →₀ ℕ} {b₀ : List ℕ} {bs : List (List ℕ)} :
    IsBlockListFor d ε b₀ bs ↔
      (IsLowerProperTuple d b₀ ∨ ∃ n ≥ 1, b₀ = toTuple (maximalSeq d n)) ∧
        (∀ b ∈ bs, IsUpperProperTuple d b) ∧ (b₀ :: bs).flatten = toTuple ε :=
  Iff.rfl

private theorem initialBlock_tail_ne_upper {d : ℕ} (hd : 2 ≤ d)
    {b₀ b : List ℕ} (hb₀ : IsLowerProperTuple d b₀ ∨ ∃ n ≥ 1, b₀ = toTuple (maximalSeq d n))
    (hb : IsUpperProperTuple d b) {p : List ℕ} (hp : p ≠ []) (heq : p ++ b = b₀) : False := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  have hB2 : 2 ≤ paramB d := two_le_paramB hd
  have h_not_suffix : ∀ (hlen : 2 ≤ b₀.length),
      (∀ i, 1 ≤ i → i < b₀.length - 1 → ofTuple b₀ i = paramA d - 1) →
      ofTuple b₀ (b₀.length - 1) = paramA d → False := by
    intro hlen hmid hlast
    rw [isUpperProperTuple_iff hd] at hb
    rcases hb with ⟨c, hc, rfl⟩ | ⟨m, c, hc, rfl⟩
    · have hlen_eq : p.length + 1 = b₀.length := by simpa using congrArg List.length heq
      have hp_pos : 1 ≤ p.length := List.length_pos_iff.mpr hp
      have hval : ofTuple b₀ p.length = c := by
        rw [← heq, ofTuple_append_apply]
        simp [ofTuple_singleton]
      rw [show p.length = b₀.length - 1 by omega, hlast] at hval
      omega
    · have hlen_eq : p.length + (m + 2) = b₀.length := by
        have heql := congrArg List.length heq
        simp at heql
        omega
      have hp_pos : 1 ≤ p.length := List.length_pos_iff.mpr hp
      have hmid_val : ofTuple b₀ p.length = paramA d - 1 := hmid p.length hp_pos (by omega)
      have hc_val : ofTuple b₀ p.length = c := by
        rw [← heq, ofTuple_append_apply]
        simp
      omega
  rcases hb₀ with hlow | ⟨n, hn1, rfl⟩
  · rw [isLowerProperTuple_iff hd] at hlow
    rcases hlow with ⟨c₀, _, rfl⟩ | ⟨k, c₀, _, rfl⟩
    · have heql := congrArg List.length heq
      have hp_pos : 1 ≤ p.length := List.length_pos_iff.mpr hp
      have hb_pos : 1 ≤ b.length := by
        rw [isUpperProperTuple_iff hd] at hb
        rcases hb with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
      simp only [List.length_append, List.length_singleton] at heql
      omega
    · refine h_not_suffix (by simp) (fun i hi1 hi_lt ↦ ?_) ?_
      · simp at hi_lt
        rw [ofTuple_longBlock_apply]
        simp [show i ≠ 0 by omega, show i < k + 1 by omega]
      · simp [show k + 1 + 1 - 1 = k + 1 by omega]
  · rcases eq_or_lt_of_le hn1 with rfl | hn2
    · have hlen1 : (toTuple (maximalSeq d 1)).length = 1 := by
        rw [toTuple_length, seqOrd_maximalSeq hd le_rfl]
      have heql := congrArg List.length heq
      have hp_pos : 1 ≤ p.length := List.length_pos_iff.mpr hp
      have hb_pos : 1 ≤ b.length := by
        rw [isUpperProperTuple_iff hd] at hb
        rcases hb with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
      rw [List.length_append, hlen1] at heql
      omega
    · have hlen_n : (toTuple (maximalSeq d n)).length = n := by
        rw [toTuple_length, seqOrd_maximalSeq hd hn1]
      refine h_not_suffix (by omega) (fun i hi1 hi_lt ↦ ?_) ?_
      · rw [ofTuple_toTuple, maximalSeq_apply_of_one_le_lt hi1 (by omega)]
      · rw [ofTuple_toTuple, hlen_n, maximalSeq_apply_pred_of_two_le hn2]

private theorem upperProper_suffix_eq {d : ℕ} (hd : 2 ≤ d)
    {b₁ b₂ : List ℕ} (hb₁ : IsUpperProperTuple d b₁) (hb₂ : IsUpperProperTuple d b₂)
    {p₁ p₂ : List ℕ} (heq : p₁ ++ b₁ = p₂ ++ b₂) : b₁ = b₂ := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  wlog hlen : b₁.length ≤ b₂.length generalizing b₁ b₂ p₁ p₂
  · exact (this hb₂ hb₁ heq.symm (by omega)).symm
  rcases eq_or_lt_of_le hlen with heql | hlt
  · rcases List.append_eq_append_iff.mp heq with ⟨a, _, ha⟩ | ⟨a, _, ha⟩
    · have ha_len := congrArg List.length ha
      simp only [List.length_append, heql] at ha_len
      have ha0 : a = [] := List.length_eq_zero_iff.mp (by omega)
      subst ha0
      simpa using ha
    · have ha_len := congrArg List.length ha
      simp only [List.length_append, heql] at ha_len
      have ha0 : a = [] := List.length_eq_zero_iff.mp (by omega)
      subst ha0
      simpa using ha.symm
  · exfalso
    obtain ⟨q, hq, heq'⟩ : ∃ q, q ≠ [] ∧ q ++ b₁ = b₂ := by
      rcases List.append_eq_append_iff.mp heq with ⟨a, _, ha⟩ | ⟨a, _, ha⟩
      · have ha_len := congrArg List.length ha
        simp only [List.length_append] at ha_len
        omega
      · refine ⟨a, ?_, ha.symm⟩
        intro ha0
        subst ha0
        have ha_len := congrArg List.length ha
        simp at ha_len
        omega
    have hq_pos : 1 ≤ q.length := List.length_pos_iff.mpr hq
    rw [isUpperProperTuple_iff hd] at hb₁ hb₂
    rcases hb₂ with ⟨c₂, _, rfl⟩ | ⟨m₂, c₂, _, rfl⟩
    · have hb₁_pos : 1 ≤ b₁.length := by
        rcases hb₁ with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
      simp only [List.length_singleton] at hlt
      omega
    · rcases hb₁ with ⟨c₁, hc₁, rfl⟩ | ⟨m₁, c₁, hc₁, rfl⟩
      · have hlen' := congrArg List.length heq'
        simp only [List.length_append, List.length_cons, List.length_replicate] at hlen'
        have hlast : ofTuple (c₂ :: (List.replicate m₂ (paramA d - 1) ++ [paramA d])) q.length =
            c₁ := by
          rw [← heq', ofTuple_append_apply]
          simp [ofTuple_singleton]
        rw [ofTuple_longBlock_apply] at hlast
        simp [show q.length = m₂ + 1 by omega] at hlast
        omega
      · have hlen' := congrArg List.length heq'
        simp only [List.length_append, List.length_cons, List.length_replicate] at hlen'
        have hmid : ofTuple (c₂ :: (List.replicate m₂ (paramA d - 1) ++ [paramA d])) q.length =
            paramA d - 1 := by
          rw [ofTuple_longBlock_apply]
          simp [show q.length ≠ 0 by omega, show q.length < m₂ + 1 by omega]
        have hc : ofTuple (c₂ :: (List.replicate m₂ (paramA d - 1) ++ [paramA d])) q.length =
            c₁ := by
          rw [← heq', ofTuple_append_apply]
          simp
        omega

/-- Unique block decomposition for every `ε ∈ InE d` when `2 ≤ d`. -/
theorem existsUnique_blockList_of_inE {d : ℕ} (hd : 2 ≤ d) {ε : ℕ →₀ ℕ} (hε : InE d ε) :
    ∃! p : List ℕ × List (List ℕ), IsBlockListFor d ε p.1 p.2 := by
  have hex : ∃ p : List ℕ × List (List ℕ), IsBlockListFor d ε p.1 p.2 := by
    rw [inE_iff_toTuple hd] at hε
    rcases hε with h0 | ⟨n, hn, bs, hbs, heq⟩
    · rw [inE0_iff_toTuple hd] at h0
      rcases h0 with ⟨b₀, bs, hb₀, hbs, heq⟩
      exact ⟨(b₀, bs), Or.inl hb₀, hbs, heq⟩
    · exact ⟨(toTuple (maximalSeq d n), bs), Or.inr ⟨n, hn, rfl⟩, hbs, heq⟩
  rcases hex with ⟨⟨b₀, bs⟩, hbase⟩
  dsimp only at hbase
  refine ⟨(b₀, bs), hbase, ?_⟩
  rintro ⟨b₀', bs'⟩ hother
  dsimp only at hother
  suffices hpair : ∀ (xs ys : List (List ℕ)),
      (∀ b ∈ xs, IsUpperProperTuple d b) → (∀ b ∈ ys, IsUpperProperTuple d b) →
      (b₀ :: xs).flatten = (b₀' :: ys).flatten → b₀ = b₀' ∧ xs = ys by
    obtain ⟨hb_eq, hbs_eq⟩ := hpair bs bs' hbase.2.1 hother.2.1 (hbase.2.2.trans hother.2.2.symm)
    ext <;> simp [hb_eq, hbs_eq]
  have hne_init : ∀ {b₀' : List ℕ} {ys₁ : List (List ℕ)},
      (IsLowerProperTuple d b₀' ∨ ∃ n ≥ 1, b₀' = toTuple (maximalSeq d n)) →
      (b₀' ++ ys₁.flatten) ≠ [] := by
    intro b₀' ys₁ hb' h0
    have hb₀'_nil := (List.append_eq_nil_iff.mp h0).1
    rcases hb' with hlow | ⟨n, _, hmax⟩
    · exact (lowerProper_ne_and_last hd hlow).1 hb₀'_nil
    · exact toTuple_ne_nil _ (hmax ▸ hb₀'_nil)
  intro xs ys hxs hys hflat
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys using List.reverseRecOn with
    | nil => simpa using hflat
    | append_singleton ys₁ y =>
      exfalso
      have hy := hys y (List.mem_append_right _ List.mem_cons_self)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append,
        ← List.append_assoc] at hflat
      exact initialBlock_tail_ne_upper hd hbase.1 hy (hne_init hother.1) hflat.symm
  | append_singleton xs₁ x ih =>
    cases ys using List.reverseRecOn with
    | nil =>
      exfalso
      have hx := hxs x (List.mem_append_right _ List.mem_cons_self)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append,
        ← List.append_assoc] at hflat
      exact initialBlock_tail_ne_upper hd hother.1 hx (hne_init hbase.1) hflat
    | append_singleton ys₁ y =>
      have hx := hxs x (List.mem_append_right _ List.mem_cons_self)
      have hy := hys y (List.mem_append_right _ List.mem_cons_self)
      have hflat' : (b₀ ++ xs₁.flatten) ++ x = (b₀' ++ ys₁.flatten) ++ y := by
        simpa only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil,
          ← List.append_assoc] using hflat
      have hxy := upperProper_suffix_eq hd hx hy hflat'
      subst hxy
      have hpref : (b₀ :: xs₁).flatten = (b₀' :: ys₁).flatten := by
        simpa only [List.flatten_cons] using List.append_cancel_right hflat'
      obtain ⟨hb_eq, hbs_eq⟩ := ih ys₁ (fun b hb ↦ hxs b (List.mem_append_left _ hb))
        (fun b hb ↦ hys b (List.mem_append_left _ hb)) hpref
      exact ⟨hb_eq, by simp [hbs_eq]⟩

end Papers.arxiv_2504_00314

end
