module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354 (v1), https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12354.AuxiliaryAlphabets
public import Papers.arxiv_2512_12354.RunLengthEncoding
import Mathlib.Data.Fintype.Sum

/-!
# Structural Properties and Table Checks for Auxiliary Alphabets

Formalizes the structural lemmas, equivalences, monotonicity, prefix/suffix decompositions, and
concrete table checks for `P_{\ge k}(n)` and `Q_{\le k}(n)` in Sections 3 and 4 of Brian Hopkins
and Aram Tangboonduangjit, *Arndt and Carlitz Compositions*
(`ArndtCarlitz.tex`, `arXiv:2512.12354`):

- **Restricted Pell compositions `P_{\ge k}(n)` (Section 3)**: `mem_pellCompositionLists_iff`,
  `pellCompositionEquivSubtype`, structural lemmas for `(Pa)`–`(Pd)`, `lowerPellFinset_succ_subset`,
  `lowerPellCount_succ_le`, prefix closure/decomposition (`pellCond_replicate_one`,
  `pellCond_replicate_one_two_append`, `pellCond_replicate_onePrime_two_append`,
  `pellCond_tail_of_prepend`, `lowerPell_prefix_cases`), and Table `\label{pex}` checks
  (`lowerPellCount_table_k_one`, `lowerPellCount_table_k_two`, `lowerPellFinset_table_checks`).
- **Restricted `{1, 1', 2, 4, 6, ...}` compositions `Q_{\le k}(n)` (Section 4)**:
  `mem_evenOneCompositionLists_iff`, `evenOneCompositionEquivSubtype`, structural lemmas for
  `(Qa)`–`(Qc)`, `upperQFinset_subset_succ`, `upperQCount_le_succ`, last-part decomposition
  `upperQEquivLastOneSumLastEven` and `upperQCount_eq_lastOne_add_lastEven`, prefix/suffix closure
  and decomposition lemmas (`upperQ_prefix_cases`, `upperQ_suffix_cases`, etc.), and repaired
  Table `\label{qex}` checks (`upperQCount_table_k_one`, `upperQCount_table_k_two`,
  `upperQFinset_table_checks`, `upperQ_repaired_table_entries_n4`).
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

/-! ### Structural properties of restricted Pell compositions `P_{\ge k}(n)` (Section 3) -/

section PellCompositionProperties

lemma PellComposition.length_le {n : ℕ} (p : PellComposition n) : p.blocks.length ≤ n :=
  (length_le_sum_map PellPart.val PellPart.one_le_val p.blocks).trans_eq p.blocks_sum

@[simp] lemma PellComposition.blocks_eq_nil_iff {n : ℕ} (p : PellComposition n) :
    p.blocks = [] ↔ n = 0 :=
  ⟨fun h ↦ by simpa [h] using p.blocks_sum.symm,
    fun h ↦ (map_val_sum_eq_zero_iff PellPart.val PellPart.one_le_val).mp (h ▸ p.blocks_sum)⟩

lemma PellComposition.blocks_ne_nil_of_pos {n : ℕ} (hn : 0 < n) (p : PellComposition n) :
    p.blocks ≠ [] := fun h ↦ by have := p.blocks_eq_nil_iff.mp h; omega

/-- Characterization of membership in `pellCompositionLists n`. -/
theorem mem_pellCompositionLists_iff {n : ℕ} {l : List PellPart} :
    l ∈ pellCompositionLists n ↔ (l.map PellPart.val).sum = n := mem_pellCompositionListsAux le_rfl

/-- Canonical equivalence between `PellComposition n` and `{ l // l ∈ pellCompositionLists n }`. -/
def pellCompositionEquivSubtype (n : ℕ) :
    PellComposition n ≃ { l : List PellPart // l ∈ pellCompositionLists n } where
  toFun p := ⟨p.blocks, mem_pellCompositionLists_iff.mpr p.blocks_sum⟩
  invFun s := ⟨s.1, mem_pellCompositionLists_iff.mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma pellCompositionEquivSubtype_apply {n : ℕ} (p : PellComposition n) :
    (pellCompositionEquivSubtype n p : List PellPart) = p.blocks := rfl

@[simp] lemma pellCompositionEquivSubtype_symm_apply {n : ℕ}
    (s : { l : List PellPart // l ∈ pellCompositionLists n }) :
    ((pellCompositionEquivSubtype n).symm s).blocks = s.1 := rfl

lemma pellCondA_append_left {l₁ l₂ : List PellPart} (hl₁ : l₁ ≠ []) :
    pellCondA (l₁ ++ l₂) ↔ pellCondA l₁ := by
  rw [pellCondA_def, pellCondA_def, List.head?_append_of_ne_nil _ hl₁]

private lemma pellCondB_eq_noAdjPair (l : List PellPart) : pellCondB l ↔
    noAdjPair (fun a b ↦ ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one))) l := by
  induction l with | nil => simp | cons _ t ih => cases t <;> simp [ih]

/-- Index-based characterization of `pellCondB`. -/
theorem pellCondB_iff_forall_idx (l : List PellPart) : pellCondB l ↔ ∀ i (hi : i + 1 < l.length),
    ¬ ((l[i] = .one ∧ l[i + 1] = .onePrime) ∨ (l[i] = .onePrime ∧ l[i + 1] = .one)) := by
  rw [pellCondB_eq_noAdjPair, noAdjPair_iff_forall_idx]

/-- Append characterization of `pellCondB`. -/
theorem pellCondB_append_iff (l₁ l₂ : List PellPart) :
    pellCondB (l₁ ++ l₂) ↔ pellCondB l₁ ∧ pellCondB l₂ ∧
      ∀ a b, l₁.getLast? = some a → l₂.head? = some b →
        ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one)) := by
  simp only [pellCondB_eq_noAdjPair, noAdjPair_append_iff]

lemma pellCondB_of_append_left {l₁ l₂ : List PellPart} (h : pellCondB (l₁ ++ l₂)) :
    pellCondB l₁ := ((pellCondB_append_iff l₁ l₂).mp h).1

lemma pellCondB_of_append_right {l₁ l₂ : List PellPart} (h : pellCondB (l₁ ++ l₂)) :
    pellCondB l₂ := ((pellCondB_append_iff l₁ l₂).mp h).2.1

@[simp] lemma pellCondB_replicate (g : ℕ) (a : PellPart) : pellCondB (List.replicate g a) := by
  rw [pellCondB_eq_noAdjPair]; exact noAdjPair_replicate (fun x ↦ by cases x <;> decide) g a

@[simp] lemma pellCondC_replicate (k g : ℕ) (a : PellPart) : pellCondC k (List.replicate g a) := by
  rw [pellCondC_def]; simp only [runLengthEncode_replicate]; split_ifs <;> simp

lemma pellCondC.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {l : List PellPart} (hl : pellCondC k₂ l) :
    pellCondC k₁ l := fun p hp h1 ↦ le_trans hk (hl p hp h1)

lemma pellCondD_append_right {l₁ l₂ : List PellPart} (hl₂ : l₂ ≠ []) :
    pellCondD (l₁ ++ l₂) ↔ pellCondD l₂ := by
  rw [pellCondD_def, pellCondD_def, List.getLast?_append_of_ne_nil _ hl₂]

lemma IsLowerPell.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {n : ℕ} {p : PellComposition n}
    (hp : IsLowerPell k₂ p) : IsLowerPell k₁ p := ⟨hp.1, hp.2.1, hp.2.2.1.mono hk, hp.2.2.2⟩

/-- Expresses `lowerPellCount k n` as the cardinality of `lowerPellFinset k n`. -/
theorem lowerPellCount_eq_card_lowerPellFinset (k n : ℕ) :
    lowerPellCount k n = (lowerPellFinset k n).card := by
  rw [lowerPellCount_def, Fintype.card_subtype, lowerPellFinset_def]

/-- Monotonicity of `P_{\ge k}(n)` with respect to `k`: `P_{\ge k+1}(n) ⊆ P_{\ge k}(n)`. -/
theorem lowerPellFinset_succ_subset (k n : ℕ) :
    lowerPellFinset (k + 1) n ⊆ lowerPellFinset k n := fun _ hp ↦ by
  rw [mem_lowerPellFinset_iff] at hp ⊢; exact hp.mono (Nat.le_succ k)

/-- Monotonicity of `p_{\ge k}(n)` with respect to `k`: `p_{\ge k+1}(n) ≤ p_{\ge k}(n)`. -/
theorem lowerPellCount_succ_le (k n : ℕ) :
    lowerPellCount (k + 1) n ≤ lowerPellCount k n := by
  rw [lowerPellCount_eq_card_lowerPellFinset, lowerPellCount_eq_card_lowerPellFinset]
  exact Finset.card_le_card (lowerPellFinset_succ_subset k n)

/-! #### Closure and decomposition lemmas for `P_{\ge k}(n)` -/

/-- Any run `1^f` satisfies all conditions `(Pa)`–`(Pd)`. -/
theorem pellCond_replicate_one (k f : ℕ) :
    pellCondA (List.replicate f .one) ∧ pellCondB (List.replicate f .one) ∧
      pellCondC k (List.replicate f .one) ∧ pellCondD (List.replicate f .one) := by
  refine ⟨?_, pellCondB_replicate f .one, pellCondC_replicate k f .one, ?_⟩
  · cases f with | zero => simp | succ _ => simp [List.replicate_succ]
  · cases f with | zero => simp | succ _ => rw [pellCondD_def]; simp [List.getLast?_replicate]

private lemma pellCond_prepend_aux {k g h : ℕ} {s : PellPart} (hs : s = .one ∨ s = .onePrime)
    (hg : 1 ≤ g) (hkg : k ≤ g) (hh : 1 ≤ h) {rest : List PellPart}
    (hA : pellCondA rest) (hB : pellCondB rest) (hC : pellCondC k rest) (hD : pellCondD rest) :
    let l := List.replicate g s ++ List.replicate h .two ++ rest
    pellCondA l ∧ pellCondB l ∧ pellCondC k l ∧ pellCondD l := by
  intro l
  have hs2 : s ≠ .two := by rcases hs with rfl | rfl <;> decide
  obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' hh
  have hr_head : (List.replicate (h' + 1) PellPart.two ++ rest).head? ≠ some s := by
    simpa [List.replicate_succ] using Ne.symm hs2
  have hrle : runLengthEncode l = (s, g) :: (.two, h' + 1) :: runLengthEncode rest := by
    dsimp [l]; rw [List.append_assoc, runLengthEncode_replicate_append hg s hr_head,
      runLengthEncode_replicate_append (by omega) PellPart.two ((pellCondA_def rest).mp hA)]
  refine ⟨?_, ?_, fun p hp hp1 ↦ ?_, ?_⟩
  · dsimp [l]; rw [List.append_assoc, pellCondA_append_left (by simp [show g ≠ 0 by omega])]
    obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le' hg; simp [List.replicate_succ, hs2]
  · have hB2 : pellCondB (List.replicate (h' + 1) .two ++ rest) :=
      (pellCondB_append_iff _ _).mpr ⟨pellCondB_replicate _ .two, hB, fun a b ha _ ↦ by
        obtain rfl := List.eq_of_mem_replicate (List.mem_of_getLast? ha); cases b <;> decide⟩
    dsimp [l]; rw [List.append_assoc, pellCondB_append_iff]
    refine ⟨pellCondB_replicate g s, hB2, fun a b ha hb ↦ ?_⟩
    obtain rfl := List.eq_of_mem_replicate (List.mem_of_getLast? ha)
    simp only [List.replicate_succ, List.cons_append, List.head?_cons, Option.some.injEq] at hb
    subst hb; rcases hs with rfl | rfl <;> decide
  · rw [hrle] at hp; by_cases hrest : rest = []
    · subst hrest; simp only [runLengthEncode_nil, List.dropLast_cons_of_ne_nil
        (List.cons_ne_nil _ _), List.dropLast_singleton, List.mem_singleton] at hp
      subst hp; exact hkg
    · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.dropLast_cons_of_ne_nil (runLengthEncode_ne_nil_of_ne_nil hrest)] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hkg
      · rcases List.mem_cons.mp hp' with hp1' | hp''
        · rw [hp1'] at hp1; rcases hp1 with h1 | h1 <;> cases h1
        · exact hC p hp'' hp1
  · dsimp [l]; by_cases hrest : rest = []
    · subst hrest; rw [List.append_nil, pellCondD_append_right (by simp), pellCondD_def]
      simp [List.getLast?_replicate]
    · rw [pellCondD_append_right hrest]; exact hD

/-- Prepending `1^g ++ 2^h` (`1 ≤ g`, `k ≤ g`, `1 ≤ h`) preserves `(Pa)`–`(Pd)`. -/
theorem pellCond_replicate_one_two_append {k g h : ℕ} (hg : 1 ≤ g) (hkg : k ≤ g) (hh : 1 ≤ h)
    {rest : List PellPart} (hA : pellCondA rest) (hB : pellCondB rest) (hC : pellCondC k rest)
    (hD : pellCondD rest) :
    let l := List.replicate g .one ++ List.replicate h .two ++ rest
    pellCondA l ∧ pellCondB l ∧ pellCondC k l ∧ pellCondD l :=
  pellCond_prepend_aux (Or.inl rfl) hg hkg hh hA hB hC hD

/-- Prepending `(1')^g ++ 2^h` (`1 ≤ g`, `k ≤ g`, `1 ≤ h`) preserves `(Pa)`–`(Pd)`. -/
theorem pellCond_replicate_onePrime_two_append {k g h : ℕ} (hg : 1 ≤ g) (hkg : k ≤ g)
    (hh : 1 ≤ h) {rest : List PellPart} (hA : pellCondA rest) (hB : pellCondB rest)
    (hC : pellCondC k rest) (hD : pellCondD rest) :
    let l := List.replicate g .onePrime ++ List.replicate h .two ++ rest
    pellCondA l ∧ pellCondB l ∧ pellCondC k l ∧ pellCondD l :=
  pellCond_prepend_aux (Or.inr rfl) hg hkg hh hA hB hC hD

/-- Tail extraction across `s^g ++ 2^h` (`s ∈ {1, 1'}`, `1 ≤ g`, `1 ≤ h`, `rest.head? ≠ 2`). -/
theorem pellCond_tail_of_prepend {k g h : ℕ} {s : PellPart} (hs : s = .one ∨ s = .onePrime)
    (hg : 1 ≤ g) (hh : 1 ≤ h) {rest : List PellPart} (hrest_head : rest.head? ≠ some .two)
    (hB : pellCondB (List.replicate g s ++ List.replicate h .two ++ rest))
    (hC : pellCondC k (List.replicate g s ++ List.replicate h .two ++ rest))
    (hD : pellCondD (List.replicate g s ++ List.replicate h .two ++ rest)) :
    k ≤ g ∧ pellCondA rest ∧ pellCondB rest ∧ pellCondC k rest ∧ pellCondD rest := by
  have hs2 : s ≠ .two := by rcases hs with rfl | rfl <;> decide
  obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' hh
  have hr_head : (List.replicate (h' + 1) PellPart.two ++ rest).head? ≠ some s := by
    simpa [List.replicate_succ] using Ne.symm hs2
  have hrle : runLengthEncode (List.replicate g s ++ List.replicate (h' + 1) .two ++ rest) =
      (s, g) :: (.two, h' + 1) :: runLengthEncode rest := by
    rw [List.append_assoc, runLengthEncode_replicate_append hg s hr_head,
      runLengthEncode_replicate_append (by omega) PellPart.two hrest_head]
  refine ⟨?_, hrest_head,
    pellCondB_of_append_right (pellCondB_of_append_right (by rwa [← List.append_assoc])),
    fun p hp hp1 ↦ ?_, ?_⟩
  · rw [pellCondC_def, hrle] at hC; by_cases h0 : rest = []
    · subst h0; exact hC (s, g) (by simp) hs
    · exact hC (s, g) (by rw [List.dropLast_cons_of_ne_nil (by simp)]; exact List.mem_cons_self) hs
  · by_cases h0 : rest = []
    · subst h0; simp at hp
    · rw [pellCondC_def, hrle, List.dropLast_cons_of_ne_nil (by simp),
        List.dropLast_cons_of_ne_nil (runLengthEncode_ne_nil_of_ne_nil h0)] at hC
      exact hC p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) hp1
  · by_cases h0 : rest = []
    · subst h0; simp
    · rwa [pellCondD_append_right h0] at hD

/-- Every list satisfying `(Pa)`–`(Pd)` is either `[]`, `1^f` (`f ≥ 1`), or
`s^g ++ 2^h ++ rest` (`s ∈ {1, 1'}`, `1 ≤ g`, `k ≤ g`, `1 ≤ h`) with valid `(Pa)`–`(Pd)` tail. -/
theorem lowerPell_prefix_cases {k : ℕ} {l : List PellPart}
    (hA : pellCondA l) (hB : pellCondB l) (hC : pellCondC k l) (hD : pellCondD l) :
    l = [] ∨ (∃ f, 1 ≤ f ∧ l = List.replicate f .one) ∨
      (∃ s g h rest, (s = .one ∨ s = .onePrime) ∧ 1 ≤ g ∧ k ≤ g ∧ 1 ≤ h ∧
        pellCondA rest ∧ pellCondB rest ∧ pellCondC k rest ∧ pellCondD rest ∧
        l = List.replicate g s ++ List.replicate h .two ++ rest) := by
  cases hhead : l.head? with
  | none => left; exact List.head?_eq_none_iff.mp hhead
  | some s =>
    have hs : s = .one ∨ s = .onePrime := by
      cases s with
      | one => exact Or.inl rfl | onePrime => exact Or.inr rfl | two => exact absurd hhead hA
    obtain ⟨g, r, hg, hr_head, rfl⟩ := exists_prefix_replicate_of_head? hhead
    cases hr : r.head? with
    | none =>
      have hr0 := List.head?_eq_none_iff.mp hr; subst hr0; rw [List.append_nil] at hD ⊢
      rcases hs with rfl | rfl
      · exact Or.inr (Or.inl ⟨g, hg, rfl⟩)
      · exact absurd (by simp [List.getLast?_replicate, show g ≠ 0 by omega]) hD
    | some b =>
      have hbs : b ≠ s := fun heq ↦ hr_head (by rw [hr, heq])
      have hb2 : b = .two := by
        have hadj := ((pellCondB_append_iff (List.replicate g s) r).mp hB).2.2 s b
          (by simp [List.getLast?_replicate, show g ≠ 0 by omega]) hr
        cases s <;> cases b <;> simp_all
      subst hb2; obtain ⟨h, rest, hh, hrest_head, rfl⟩ := exists_prefix_replicate_of_head? hr
      rw [← List.append_assoc] at hB hC hD ⊢
      obtain ⟨hkg, hA', hB', hC', hD'⟩ := pellCond_tail_of_prepend hs hg hh hrest_head hB hC hD
      exact Or.inr (Or.inr ⟨s, g, h, rest, hs, hg, hkg, hh, hA', hB', hC', hD', rfl⟩)

/-! #### Concrete Table `pex` verification (`n = 1..4`, `k = 1, 2`) -/

/-- Counts in Table `pex` for `k = 1` and `n = 1, 2, 3, 4`: `1, 1, 3, 5`. -/
theorem lowerPellCount_table_k_one : lowerPellCount 1 1 = 1 ∧ lowerPellCount 1 2 = 1 ∧
    lowerPellCount 1 3 = 3 ∧ lowerPellCount 1 4 = 5 := by decide

/-- Counts in Table `pex` for `k = 2` and `n = 1, 2, 3, 4`: `1, 1, 1, 3`. -/
theorem lowerPellCount_table_k_two : lowerPellCount 2 1 = 1 ∧ lowerPellCount 2 2 = 1 ∧
    lowerPellCount 2 3 = 1 ∧ lowerPellCount 2 4 = 3 := by decide

/-- Exact element lists in Table `pex` for `n = 1..4` and `k = 1, 2`. -/
theorem lowerPellFinset_table_checks :
    (lowerPellFinset 1 1).image PellComposition.blocks = {[.one]} ∧
    (lowerPellFinset 1 2).image PellComposition.blocks = {[.one, .one]} ∧
    (lowerPellFinset 1 3).image PellComposition.blocks =
      {[.one, .two], [.onePrime, .two], [.one, .one, .one]} ∧
    (lowerPellFinset 1 4).image PellComposition.blocks =
      {[.one, .two, .one], [.onePrime, .two, .one],
       [.one, .one, .two], [.onePrime, .onePrime, .two], [.one, .one, .one, .one]} ∧
    (lowerPellFinset 2 1).image PellComposition.blocks = {[.one]} ∧
    (lowerPellFinset 2 2).image PellComposition.blocks = {[.one, .one]} ∧
    (lowerPellFinset 2 3).image PellComposition.blocks = {[.one, .one, .one]} ∧
    (lowerPellFinset 2 4).image PellComposition.blocks =
      {[.one, .one, .two], [.onePrime, .onePrime, .two], [.one, .one, .one, .one]} := by decide

end PellCompositionProperties

/-! ### Structural properties of restricted `{1, 1', 2, 4, 6, ...}` compositions `Q_{\le k}(n)` -/

section EvenOneCompositionProperties

lemma EvenOneComposition.length_le {n : ℕ} (q : EvenOneComposition n) : q.blocks.length ≤ n :=
  (length_le_sum_map EvenOnePart.val EvenOnePart.one_le_val q.blocks).trans_eq q.blocks_sum

@[simp] lemma EvenOneComposition.blocks_eq_nil_iff {n : ℕ} (q : EvenOneComposition n) :
    q.blocks = [] ↔ n = 0 :=
  ⟨fun h ↦ by simpa [h] using q.blocks_sum.symm,
    fun h ↦ (map_val_sum_eq_zero_iff EvenOnePart.val EvenOnePart.one_le_val).mp (h ▸ q.blocks_sum)⟩

lemma EvenOneComposition.blocks_ne_nil_of_pos {n : ℕ} (hn : 0 < n) (q : EvenOneComposition n) :
    q.blocks ≠ [] := fun h ↦ by have := q.blocks_eq_nil_iff.mp h; omega

/-- Characterization of membership in `evenOneCompositionLists n`. -/
theorem mem_evenOneCompositionLists_iff {n : ℕ} {l : List EvenOnePart} :
    l ∈ evenOneCompositionLists n ↔ (l.map EvenOnePart.val).sum = n :=
  mem_evenOneCompositionListsAux le_rfl

/-- Canonical equivalence between `EvenOneComposition n` and
`{ l // l ∈ evenOneCompositionLists n }`. -/
def evenOneCompositionEquivSubtype (n : ℕ) :
    EvenOneComposition n ≃ { l : List EvenOnePart // l ∈ evenOneCompositionLists n } where
  toFun q := ⟨q.blocks, mem_evenOneCompositionLists_iff.mpr q.blocks_sum⟩
  invFun s := ⟨s.1, mem_evenOneCompositionLists_iff.mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma evenOneCompositionEquivSubtype_apply {n : ℕ} (q : EvenOneComposition n) :
    (evenOneCompositionEquivSubtype n q : List EvenOnePart) = q.blocks := rfl

@[simp] lemma evenOneCompositionEquivSubtype_symm_apply {n : ℕ}
    (s : { l : List EvenOnePart // l ∈ evenOneCompositionLists n }) :
    ((evenOneCompositionEquivSubtype n).symm s).blocks = s.1 := rfl

private lemma upperQCondA_eq_noAdjPair (l : List EvenOnePart) : upperQCondA l ↔
    noAdjPair (fun a b ↦ ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one))) l := by
  induction l with | nil => simp | cons _ t ih => cases t <;> simp [ih]

/-- Index-based characterization of `upperQCondA`. -/
theorem upperQCondA_iff_forall_idx (l : List EvenOnePart) :
    upperQCondA l ↔ ∀ i (hi : i + 1 < l.length),
      ¬ ((l[i] = .one ∧ l[i + 1] = .onePrime) ∨ (l[i] = .onePrime ∧ l[i + 1] = .one)) := by
  rw [upperQCondA_eq_noAdjPair, noAdjPair_iff_forall_idx]

/-- Append characterization of `upperQCondA`. -/
theorem upperQCondA_append_iff (l₁ l₂ : List EvenOnePart) :
    upperQCondA (l₁ ++ l₂) ↔ upperQCondA l₁ ∧ upperQCondA l₂ ∧
      ∀ a b, l₁.getLast? = some a → l₂.head? = some b →
        ¬ ((a = .one ∧ b = .onePrime) ∨ (a = .onePrime ∧ b = .one)) := by
  simp only [upperQCondA_eq_noAdjPair, noAdjPair_append_iff]

lemma upperQCondA_of_append_left {l₁ l₂ : List EvenOnePart} (h : upperQCondA (l₁ ++ l₂)) :
    upperQCondA l₁ := ((upperQCondA_append_iff l₁ l₂).mp h).1

lemma upperQCondA_of_append_right {l₁ l₂ : List EvenOnePart} (h : upperQCondA (l₁ ++ l₂)) :
    upperQCondA l₂ := ((upperQCondA_append_iff l₁ l₂).mp h).2.1

@[simp] lemma upperQCondA_replicate (g : ℕ) (a : EvenOnePart) :
    upperQCondA (List.replicate g a) := by
  rw [upperQCondA_eq_noAdjPair]; exact noAdjPair_replicate (fun x ↦ by cases x <;> simp) g a

@[simp] lemma upperQCondB_replicate (k g : ℕ) (a : EvenOnePart) :
    upperQCondB k (List.replicate g a) := by
  rw [upperQCondB_def]; simp only [runLengthEncode_replicate]; split_ifs <;> simp

lemma upperQCondB.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {l : List EvenOnePart}
    (hl : upperQCondB k₁ l) : upperQCondB k₂ l := fun p hp h1 ↦ le_trans (hl p hp h1) hk

lemma upperQCondC_append_right {l₁ l₂ : List EvenOnePart} (hl₂ : l₂ ≠ []) :
    upperQCondC (l₁ ++ l₂) ↔ upperQCondC l₂ := by
  rw [upperQCondC_def, upperQCondC_def, List.getLast?_append_of_ne_nil _ hl₂]

lemma IsUpperQ.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {n : ℕ} {q : EvenOneComposition n}
    (hq : IsUpperQ k₁ q) : IsUpperQ k₂ q := ⟨hq.1, hq.2.1.mono hk, hq.2.2⟩

/-- Expresses `upperQCount k n` as the cardinality of `upperQFinset k n`. -/
theorem upperQCount_eq_card_upperQFinset (k n : ℕ) :
    upperQCount k n = (upperQFinset k n).card := by
  rw [upperQCount_def, Fintype.card_subtype, upperQFinset_def]

/-- Monotonicity of `Q_{\le k}(n)` with respect to `k`: `Q_{\le k}(n) ⊆ Q_{\le k+1}(n)`. -/
theorem upperQFinset_subset_succ (k n : ℕ) :
    upperQFinset k n ⊆ upperQFinset (k + 1) n := fun _ hq ↦ by
  rw [mem_upperQFinset_iff] at hq ⊢; exact hq.mono (Nat.le_succ k)

/-- Monotonicity of `q_{\le k}(n)` with respect to `k`: `q_{\le k}(n) ≤ q_{\le k+1}(n)`. -/
theorem upperQCount_le_succ (k n : ℕ) :
    upperQCount k n ≤ upperQCount (k + 1) n := by
  rw [upperQCount_eq_card_upperQFinset, upperQCount_eq_card_upperQFinset]
  exact Finset.card_le_card (upperQFinset_subset_succ k n)

/-! #### Last-part partition `Q_{\le k}(n) = Q^1_{\le k}(n) ⊔ Q^e_{\le k}(n)` -/

/-- For `n ≥ 1`, every composition in `Q_{\le k}(n)` ends either in `1` or in an even part,
yielding `Q_{\le k}(n) ≃ Q^1_{\le k}(n) ⊕ Q^e_{\le k}(n)`. -/
def upperQEquivLastOneSumLastEven {k n : ℕ} (hn : 1 ≤ n) :
    UpperQComposition k n ≃ UpperQLastOne k n ⊕ UpperQLastEven k n where
  toFun q :=
    if h1 : q.1.blocks.getLast? = some .one then Sum.inl ⟨q, h1⟩
    else Sum.inr ⟨q, by
      have hne := q.1.blocks_ne_nil_of_pos hn
      cases hlast : q.1.blocks.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
      | some x => cases x with
        | one => exact absurd hlast h1
        | onePrime => exact absurd hlast (isUpperQ_iff k q.1 |>.mp q.2).2.2
        | evenSucc m => exact ⟨m, rfl⟩⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv q := by by_cases h1 : q.1.blocks.getLast? = some .one <;> simp [h1]
  right_inv s := by
    rcases s with ⟨q, h1⟩ | ⟨q, m, hm⟩
    · simp [h1]
    · simp [show q.1.blocks.getLast? ≠ some .one by simp [hm]]

@[simp] lemma upperQEquivLastOneSumLastEven_apply_of_lastOne {k n : ℕ} (hn : 1 ≤ n)
    (q : UpperQComposition k n) (h : q.1.blocks.getLast? = some .one) :
    upperQEquivLastOneSumLastEven hn q = Sum.inl ⟨q, h⟩ := by
  simp [upperQEquivLastOneSumLastEven, h]

@[simp] lemma upperQEquivLastOneSumLastEven_apply_of_lastEven {k n : ℕ} (hn : 1 ≤ n)
    (q : UpperQComposition k n) {m : ℕ} (h : q.1.blocks.getLast? = some (.evenSucc m)) :
    upperQEquivLastOneSumLastEven hn q = Sum.inr ⟨q, ⟨m, h⟩⟩ := by
  simp [upperQEquivLastOneSumLastEven, show q.1.blocks.getLast? ≠ some .one by simp [h]]

@[simp] lemma upperQEquivLastOneSumLastEven_symm_inl {k n : ℕ} (hn : 1 ≤ n)
    (q : UpperQLastOne k n) : (upperQEquivLastOneSumLastEven hn).symm (Sum.inl q) = q.1 := rfl

@[simp] lemma upperQEquivLastOneSumLastEven_symm_inr {k n : ℕ} (hn : 1 ≤ n)
    (q : UpperQLastEven k n) : (upperQEquivLastOneSumLastEven hn).symm (Sum.inr q) = q.1 := rfl

/-- For `n ≥ 1`, `q_{\le k}(n) = |Q^1_{\le k}(n)| + |Q^e_{\le k}(n)|`. -/
theorem upperQCount_eq_lastOne_add_lastEven {k n : ℕ} (hn : 1 ≤ n) :
    upperQCount k n = upperQLastOneCount k n + upperQLastEvenCount k n := by
  rw [upperQCount_def, upperQLastOneCount_def, upperQLastEvenCount_def,
    Fintype.card_congr (upperQEquivLastOneSumLastEven hn), Fintype.card_sum]

/-! #### Prefix-building and suffix-manipulation lemmas for `Q_{\le k}(n)` -/

/-- Any run `1^f` satisfies conditions `(Qa)`–`(Qc)`. -/
theorem upperQCond_replicate_one (k f : ℕ) :
    upperQCondA (List.replicate f .one) ∧ upperQCondB k (List.replicate f .one) ∧
      upperQCondC (List.replicate f .one) := by
  refine ⟨upperQCondA_replicate f .one, upperQCondB_replicate k f .one, ?_⟩
  cases f with | zero => simp | succ _ => rw [upperQCondC_def]; simp [List.getLast?_replicate]

private lemma mem_dropLast_rle_cons_evenSucc_iff {m : ℕ} {rest : List EvenOnePart}
    {p : EvenOnePart × ℕ} (hp1 : p.1 = .one ∨ p.1 = .onePrime) :
    p ∈ (runLengthEncode (.evenSucc m :: rest)).dropLast ↔
      p ∈ (runLengthEncode rest).dropLast := by
  cases hr : runLengthEncode rest with
  | nil => rw [runLengthEncode_cons_nil hr]; simp
  | cons q r' =>
    rcases q with ⟨b, c⟩; rw [runLengthEncode_cons_cons hr]
    have hp_ne : ∀ k, p ≠ (.evenSucc m, k) := fun k h ↦ by
      subst h; rcases hp1 with h | h <;> cases h
    split_ifs with hmb
    · subst hmb; cases r' with
      | nil => simp
      | cons _ _ => simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), hp_ne]
    · simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), hp_ne]

private lemma upperQCondA_append_evenSucc {l : List EvenOnePart} (m : ℕ) (hA : upperQCondA l) :
    upperQCondA (l ++ [.evenSucc m]) := by
  rw [upperQCondA_append_iff]; refine ⟨hA, upperQCondA_singleton _, fun _ _ _ hb ↦ ?_⟩
  simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h

/-- Prepending an even part `.evenSucc m` preserves `(Qa)`–`(Qc)`. -/
theorem upperQCond_cons_evenSucc (k m : ℕ) {rest : List EvenOnePart}
    (hA : upperQCondA rest) (hB : upperQCondB k rest) (hC : upperQCondC rest) :
    upperQCondA (.evenSucc m :: rest) ∧ upperQCondB k (.evenSucc m :: rest) ∧
      upperQCondC (.evenSucc m :: rest) := by
  refine ⟨?_, fun p hp hp1 ↦ hB p ((mem_dropLast_rle_cons_evenSucc_iff hp1).mp hp) hp1, ?_⟩
  · cases rest with
    | nil => simp
    | cons _ _ => refine ⟨?_, hA⟩; rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> cases h0
  · cases rest with | nil => simp | cons _ _ => exact hC

/-- Tail extraction across a leading even part `.evenSucc m`. -/
theorem upperQCond_tail_of_cons_evenSucc {k m : ℕ} {rest : List EvenOnePart}
    (hA : upperQCondA (.evenSucc m :: rest)) (hB : upperQCondB k (.evenSucc m :: rest))
    (hC : upperQCondC (.evenSucc m :: rest)) :
    upperQCondA rest ∧ upperQCondB k rest ∧ upperQCondC rest :=
  ⟨upperQCondA_of_append_right (l₁ := [.evenSucc m]) hA,
    fun p hp hp1 ↦ hB p ((mem_dropLast_rle_cons_evenSucc_iff hp1).mpr hp) hp1,
    by cases rest with | nil => simp | cons _ _ => exact hC⟩

private theorem upperQCond_replicate_prepend {k g m : ℕ} {s : EvenOnePart}
    (hs : s = .one ∨ s = .onePrime) (hg : 1 ≤ g) (hgk : g ≤ k) {rest : List EvenOnePart}
    (hA : upperQCondA rest) (hB : upperQCondB k rest) (hC : upperQCondC rest) :
    let l := List.replicate g s ++ .evenSucc m :: rest
    upperQCondA l ∧ upperQCondB k l ∧ upperQCondC l := by
  intro l; have hcons := upperQCond_cons_evenSucc k m hA hB hC
  have hs_ne : s ≠ .evenSucc m := by rintro rfl; rcases hs with h | h <;> cases h
  refine ⟨?_, fun p hp hp1 ↦ ?_, (upperQCondC_append_right (by simp)).mpr hcons.2.2⟩
  · dsimp [l]; rw [upperQCondA_append_iff]
    refine ⟨upperQCondA_replicate g s, hcons.1, fun _ _ _ hb ↦ ?_⟩
    simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
  · have hhead : (EvenOnePart.evenSucc m :: rest).head? ≠ some s := by
      simp only [List.head?_cons, ne_eq, Option.some.injEq]; exact Ne.symm hs_ne
    rw [show l = List.replicate g s ++ (EvenOnePart.evenSucc m :: rest) from rfl,
      dropLast_runLengthEncode_replicate_append_of_ne hg s hhead (by simp)] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hgk
    · exact hcons.2.1 p hp' hp1

/-- Prepending `1^g ++ [2*(m+1)]` (`1 ≤ g ≤ k`) preserves `(Qa)`–`(Qc)`. -/
theorem upperQCond_replicate_one_evenSucc_append {k g m : ℕ} (hg : 1 ≤ g) (hgk : g ≤ k)
    {rest : List EvenOnePart} (hA : upperQCondA rest) (hB : upperQCondB k rest)
    (hC : upperQCondC rest) :
    let l := List.replicate g .one ++ .evenSucc m :: rest
    upperQCondA l ∧ upperQCondB k l ∧ upperQCondC l :=
  upperQCond_replicate_prepend (Or.inl rfl) hg hgk hA hB hC

/-- Prepending `(1')^g ++ [2*(m+1)]` (`1 ≤ g ≤ k`) preserves `(Qa)`–`(Qc)`. -/
theorem upperQCond_replicate_onePrime_evenSucc_append {k g m : ℕ} (hg : 1 ≤ g) (hgk : g ≤ k)
    {rest : List EvenOnePart} (hA : upperQCondA rest) (hB : upperQCondB k rest)
    (hC : upperQCondC rest) :
    let l := List.replicate g .onePrime ++ .evenSucc m :: rest
    upperQCondA l ∧ upperQCondB k l ∧ upperQCondC l :=
  upperQCond_replicate_prepend (Or.inr rfl) hg hgk hA hB hC

private lemma upperQ_prefix_one_aux {k : ℕ} {l : List EvenOnePart} {s : EvenOnePart}
    (hs : s = .one ∨ s = .onePrime) (hhead : l.head? = some s)
    (hA : upperQCondA l) (hB : upperQCondB k l) (hC : upperQCondC l) :
    (∃ f, 1 ≤ f ∧ l = List.replicate f .one) ∨
      (∃ s' g m rest, (s' = .one ∨ s' = .onePrime) ∧ 1 ≤ g ∧ g ≤ k ∧
        upperQCondA rest ∧ upperQCondB k rest ∧ upperQCondC rest ∧
        l = List.replicate g s' ++ .evenSucc m :: rest) := by
  obtain ⟨g, r, hg, hr_head, rfl⟩ := exists_prefix_replicate_of_head? hhead
  cases hr : r.head? with
  | none =>
    have hr0 := List.head?_eq_none_iff.mp hr; subst hr0; rw [List.append_nil] at hC ⊢
    rcases hs with rfl | rfl
    · exact Or.inl ⟨g, hg, rfl⟩
    · exact absurd (by simp [List.getLast?_replicate, show g ≠ 0 by omega]) hC
  | some b =>
    have hbs : b ≠ s := fun heq ↦ hr_head (by rw [hr, heq])
    have hadj := ((upperQCondA_append_iff (List.replicate g s) r).mp hA).2.2 s b
      (by simp [List.getLast?_replicate, show g ≠ 0 by omega]) hr
    have hm : ∃ m, b = .evenSucc m := by rcases hs with rfl | rfl <;> cases b <;> simp_all
    obtain ⟨m, rfl⟩ := hm; cases r with
    | nil => simp at hr
    | cons _ rest =>
      simp only [List.head?_cons, Option.some.injEq] at hr; subst hr
      rw [upperQCondB_def,
        dropLast_runLengthEncode_replicate_append_of_ne hg s hr_head (by simp)] at hB
      obtain ⟨hA', hB', hC'⟩ := upperQCond_tail_of_cons_evenSucc
        (upperQCondA_of_append_right hA) (fun p hp ↦ hB p (List.mem_cons_of_mem _ hp))
        ((upperQCondC_append_right (by simp)).mp hC)
      exact Or.inr ⟨s, g, m, rest, hs, hg, hB (s, g) List.mem_cons_self hs, hA', hB', hC', rfl⟩

/-- Prefix case analysis for lists satisfying `(Qa)`–`(Qc)`. -/
theorem upperQ_prefix_cases {k : ℕ} {l : List EvenOnePart}
    (hA : upperQCondA l) (hB : upperQCondB k l) (hC : upperQCondC l) :
    l = [] ∨ (∃ f, 1 ≤ f ∧ l = List.replicate f .one) ∨
      (∃ m rest, upperQCondA rest ∧ upperQCondB k rest ∧ upperQCondC rest ∧
        l = .evenSucc m :: rest) ∨
      (∃ s g m rest, (s = .one ∨ s = .onePrime) ∧ 1 ≤ g ∧ g ≤ k ∧
        upperQCondA rest ∧ upperQCondB k rest ∧ upperQCondC rest ∧
        l = List.replicate g s ++ .evenSucc m :: rest) := by
  cases hhead : l.head? with
  | none => left; exact List.head?_eq_none_iff.mp hhead
  | some s => cases s with
    | one => exact Or.inr (by
        rcases upperQ_prefix_one_aux (Or.inl rfl) hhead hA hB hC with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2))
    | onePrime => exact Or.inr (by
        rcases upperQ_prefix_one_aux (Or.inr rfl) hhead hA hB hC with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2))
    | evenSucc m => cases l with
      | nil => simp at hhead
      | cons _ rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        obtain ⟨hA', hB', hC'⟩ := upperQCond_tail_of_cons_evenSucc hA hB hC
        exact Or.inr (Or.inr (Or.inl ⟨m, rest, hA', hB', hC', rfl⟩))

/-- Appending `g ≥ 1` copies of `1` preserves `(Qa)`–`(Qc)`. -/
theorem upperQCond_append_replicate_one {k g : ℕ} (hg : 1 ≤ g) {l : List EvenOnePart}
    (hA : upperQCondA l) (hB : upperQCondB k l) (hC : upperQCondC l) :
    upperQCondA (l ++ List.replicate g .one) ∧ upperQCondB k (l ++ List.replicate g .one) ∧
      upperQCondC (l ++ List.replicate g .one) := by
  refine ⟨?_, fun p hp hp1 ↦ ?_, (upperQCondC_append_right (by simp [show g ≠ 0 by omega])).mpr
    (by rw [upperQCondC_def]; simp [List.getLast?_replicate, show g ≠ 0 by omega])⟩
  · rw [upperQCondA_append_iff]; refine ⟨hA, upperQCondA_replicate g .one, fun a b ha hb ↦ ?_⟩
    obtain rfl := List.eq_of_mem_replicate (List.mem_of_head? hb)
    rintro (⟨_, h⟩ | ⟨rfl, _⟩)
    · cases h
    · exact hC ha
  · by_cases hlast : l.getLast? = some .one
    · rw [dropLast_runLengthEncode_append_replicate_of_getLast? hlast] at hp; exact hB p hp hp1
    · rw [dropLast_runLengthEncode_append_replicate_of_ne hg hlast] at hp
      rcases mem_dropLast_or_eq_getLast? hp with hp' | hplast
      · exact hB p hp' hp1
      · have hfst := getLast?_fst_runLengthEncode l; rw [hplast] at hfst
        simp only [Option.map_some] at hfst
        rcases hp1 with h1 | h1
        · exact absurd (hfst.symm.trans (congrArg some h1)) hlast
        · exact absurd (hfst.symm.trans (congrArg some h1)) hC

/-- Appending a single `1` preserves `(Qa)`–`(Qc)`. -/
theorem upperQCond_append_one {k : ℕ} {l : List EvenOnePart}
    (hA : upperQCondA l) (hB : upperQCondB k l) (hC : upperQCondC l) :
    upperQCondA (l ++ [.one]) ∧ upperQCondB k (l ++ [.one]) ∧ upperQCondC (l ++ [.one]) := by
  simpa using upperQCond_append_replicate_one (g := 1) le_rfl hA hB hC

/-- Dropping a trailing `1` preserves `(Qa)`–`(Qc)`. -/
theorem upperQCond_dropLast_of_append_one {k : ℕ} {pre : List EvenOnePart}
    (hA : upperQCondA (pre ++ [.one])) (hB : upperQCondB k (pre ++ [.one])) :
    upperQCondA pre ∧ upperQCondB k pre ∧ upperQCondC pre :=
  ⟨upperQCondA_of_append_left hA, fun p hp hp1 ↦
    hB p (dropLast_runLengthEncode_subset_of_append_singleton pre .one p hp) hp1,
    fun hlast ↦ ((upperQCondA_append_iff pre [.one]).mp hA).2.2 .onePrime .one hlast rfl
      (Or.inr ⟨rfl, rfl⟩)⟩

private lemma upperQCondB_all_of_append_evenSucc {k m : ℕ} {pre : List EvenOnePart}
    (hB : upperQCondB k (pre ++ [.evenSucc m])) :
    ∀ p ∈ runLengthEncode pre, (p.1 = .one ∨ p.1 = .onePrime) → p.2 ≤ k := by
  intro p hp hp1; by_cases hm_last : pre.getLast? = some (.evenSucc m)
  · rcases mem_dropLast_or_eq_getLast? hp with hp' | hplast
    · rw [← dropLast_runLengthEncode_concat_of_getLast? hm_last] at hp'; exact hB p hp' hp1
    · have hfst := getLast?_fst_runLengthEncode pre; rw [hplast] at hfst
      simp only [Option.map_some] at hfst
      rcases hp1 with h1 | h1 <;> (rw [h1] at hfst; cases hfst.trans hm_last)
  · rw [← List.dropLast_concat (l₁ := runLengthEncode pre) (b := (.evenSucc m, 1)),
      ← runLengthEncode_concat_of_ne hm_last] at hp; exact hB p hp hp1

/-- Replacing a trailing even part `2*(m+1)` by `2*(m'+1)` preserves `(Qa)`–`(Qc)`. -/
theorem upperQCond_append_evenSucc_of_append_evenSucc {k m m' : ℕ} {pre : List EvenOnePart}
    (hA : upperQCondA (pre ++ [.evenSucc m])) (hB : upperQCondB k (pre ++ [.evenSucc m])) :
    upperQCondA (pre ++ [.evenSucc m']) ∧ upperQCondB k (pre ++ [.evenSucc m']) ∧
      upperQCondC (pre ++ [.evenSucc m']) := by
  have hall := upperQCondB_all_of_append_evenSucc hB
  refine ⟨upperQCondA_append_evenSucc m' (upperQCondA_of_append_left hA),
    fun p hp hp1 ↦ ?_, (upperQCondC_append_right (by simp)).mpr (by simp)⟩
  by_cases hp_last : pre.getLast? = some (.evenSucc m')
  · rw [dropLast_runLengthEncode_concat_of_getLast? hp_last] at hp
    exact hall p (List.mem_of_mem_dropLast hp) hp1
  · rw [runLengthEncode_concat_of_ne hp_last, List.dropLast_concat] at hp; exact hall p hp hp1

/-- Dropping a trailing even part when the prefix does not end in `1'` preserves `(Qa)`–`(Qc)`,
and bounds every run of `1` or `1'` in `pre` by `k`. -/
theorem upperQCond_of_append_evenSucc_nonPrime {k m : ℕ} {pre : List EvenOnePart}
    (hA : upperQCondA (pre ++ [.evenSucc m])) (hB : upperQCondB k (pre ++ [.evenSucc m]))
    (hpre : pre.getLast? ≠ some .onePrime) :
    upperQCondA pre ∧ upperQCondB k pre ∧ upperQCondC pre ∧
      (∀ p ∈ runLengthEncode pre, (p.1 = .one ∨ p.1 = .onePrime) → p.2 ≤ k) :=
  let hall := upperQCondB_all_of_append_evenSucc hB
  ⟨upperQCondA_of_append_left hA, fun p hp hp1 ↦ hall p (List.mem_of_mem_dropLast hp) hp1,
    hpre, hall⟩

/-- When `pre ++ [.evenSucc m]` satisfies `(Qa)`–`(Qc)` and `pre` ends in `1'`, the trailing run
`(1')^u` has `1 ≤ u ≤ k` and replacing it with `1^u` gives a valid `(Qa)`–`(Qc)` list. -/
theorem upperQCond_swap_trailing_onePrime_of_append_evenSucc {k m : ℕ} {pre : List EvenOnePart}
    (hA : upperQCondA (pre ++ [.evenSucc m])) (hB : upperQCondB k (pre ++ [.evenSucc m]))
    (hpre : pre.getLast? = some .onePrime) :
    ∃ c u, 1 ≤ u ∧ u ≤ k ∧ c.getLast? ≠ some .one ∧ c.getLast? ≠ some .onePrime ∧
      pre = c ++ List.replicate u .onePrime ∧ upperQCondA c ∧ upperQCondB k c ∧ upperQCondC c ∧
      upperQCondA (c ++ List.replicate u .one) ∧ upperQCondB k (c ++ List.replicate u .one) ∧
      upperQCondC (c ++ List.replicate u .one) := by
  obtain ⟨c, u, hu, hc_ne_prime, rfl⟩ := exists_suffix_replicate_of_getLast? hpre
  have hA_pre := upperQCondA_of_append_left hA
  have hc_ne_one : c.getLast? ≠ some .one := fun hc1 ↦ by
    obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' hu
    exact ((upperQCondA_append_iff c (List.replicate (u' + 1) .onePrime)).mp hA_pre).2.2
      .one .onePrime hc1 (by simp [List.replicate_succ]) (Or.inl ⟨rfl, rfl⟩)
  have hall := upperQCondB_all_of_append_evenSucc hB
  rw [runLengthEncode_append_replicate_of_ne hu hc_ne_prime] at hall
  have hA_c := upperQCondA_of_append_left hA_pre
  have hB_c : upperQCondB k c := fun p hp hp1 ↦
    hall p (List.mem_append_left _ (List.mem_of_mem_dropLast hp)) hp1
  exact ⟨c, u, hu, hall (.onePrime, u) (by simp) (Or.inr rfl), hc_ne_one, hc_ne_prime, rfl,
    hA_c, hB_c, hc_ne_prime, upperQCond_append_replicate_one hu hA_c hB_c hc_ne_prime⟩

/-- Replacing a trailing run of `1` by `1^{v'}` preserves `(Qa)`–`(Qc)`. -/
theorem upperQCond_replace_trailing_ones {k v : ℕ} (hv : 1 ≤ v) (v' : ℕ)
    {c : List EvenOnePart} (hc_ne_one : c.getLast? ≠ some .one)
    (hc_ne_prime : c.getLast? ≠ some .onePrime)
    (hA : upperQCondA (c ++ List.replicate v .one))
    (hB : upperQCondB k (c ++ List.replicate v .one)) :
    upperQCondA (c ++ List.replicate v' .one) ∧ upperQCondB k (c ++ List.replicate v' .one) ∧
      upperQCondC (c ++ List.replicate v' .one) := by
  have hA_c := upperQCondA_of_append_left hA
  have hB_c : upperQCondB k c := fun p hp hp1 ↦ by
    rw [← dropLast_runLengthEncode_append_replicate_of_ne hv hc_ne_one] at hp
    exact hB p (List.mem_of_mem_dropLast hp) hp1
  cases v' with
  | zero => simpa using ⟨hA_c, hB_c, hc_ne_prime⟩
  | succ _ => exact upperQCond_append_replicate_one (by omega) hA_c hB_c hc_ne_prime

private lemma upperQCond_append_evenSucc_of_trailing_run {k v m : ℕ} (hv : 1 ≤ v) (hvk : v ≤ k)
    {c : List EvenOnePart} {s : EvenOnePart} (hs : s = .one ∨ s = .onePrime)
    (hc_ne_one : c.getLast? ≠ some .one) (hc_ne_prime : c.getLast? ≠ some .onePrime)
    (hA_c : upperQCondA c)
    (hB_c_all : ∀ p ∈ runLengthEncode c, (p.1 = .one ∨ p.1 = .onePrime) → p.2 ≤ k) :
    upperQCondA ((c ++ List.replicate v s) ++ [.evenSucc m]) ∧
      upperQCondB k ((c ++ List.replicate v s) ++ [.evenSucc m]) ∧
      upperQCondC ((c ++ List.replicate v s) ++ [.evenSucc m]) := by
  have hA_s := upperQCondA_append_evenSucc m ((upperQCondA_append_iff c _).mpr
    ⟨hA_c, upperQCondA_replicate v s, fun a b ha hb ↦ by
      obtain rfl := List.eq_of_mem_replicate (List.mem_of_head? hb)
      rcases hs with rfl | rfl <;> [rintro (⟨_, h⟩ | ⟨rfl, _⟩); rintro (⟨rfl, _⟩ | ⟨_, h⟩)]
      · cases h
      · exact hc_ne_prime ha
      · exact hc_ne_one ha
      · cases h⟩)
  have hc_ne_s : c.getLast? ≠ some s := by rcases hs with rfl | rfl <;> assumption
  have hlast_ne : (c ++ List.replicate v s).getLast? ≠ some (.evenSucc m) := by
    rw [List.getLast?_append_of_ne_nil _ (by simp [show v ≠ 0 by omega]), List.getLast?_replicate]
    rcases hs with rfl | rfl <;> simp [show v ≠ 0 by omega]
  refine ⟨hA_s, fun p hp hp1 ↦ ?_, (upperQCondC_append_right (by simp)).mpr (by simp)⟩
  rw [runLengthEncode_concat_of_ne hlast_ne, List.dropLast_concat,
    runLengthEncode_append_replicate_of_ne hv hc_ne_s] at hp
  rcases List.mem_append.mp hp with hp' | hp'
  · exact hB_c_all p hp' hp1
  · simp only [List.mem_singleton] at hp'; subst hp'; exact hvk

/-- Given `c ++ 1^v` satisfying `(Qa)`–`(Qc)` with `1 ≤ v ≤ k` and `c` not ending in `1` or `1'`,
appending `.evenSucc m` to either `c ++ 1^v` or `c ++ (1')^v` satisfies `(Qa)`–`(Qc)`. -/
theorem upperQCond_append_evenSucc_of_trailing_ones_le {k v m : ℕ} (hv : 1 ≤ v) (hvk : v ≤ k)
    {c : List EvenOnePart} (hc_ne_one : c.getLast? ≠ some .one)
    (hc_ne_prime : c.getLast? ≠ some .onePrime)
    (hA : upperQCondA (c ++ List.replicate v .one))
    (hB : upperQCondB k (c ++ List.replicate v .one)) :
    (upperQCondA ((c ++ List.replicate v .one) ++ [.evenSucc m]) ∧
      upperQCondB k ((c ++ List.replicate v .one) ++ [.evenSucc m]) ∧
      upperQCondC ((c ++ List.replicate v .one) ++ [.evenSucc m])) ∧
    (upperQCondA ((c ++ List.replicate v .onePrime) ++ [.evenSucc m]) ∧
      upperQCondB k ((c ++ List.replicate v .onePrime) ++ [.evenSucc m]) ∧
      upperQCondC ((c ++ List.replicate v .onePrime) ++ [.evenSucc m])) :=
  let hA_c := upperQCondA_of_append_left hA
  let hB_c : ∀ p ∈ runLengthEncode c, (p.1 = .one ∨ p.1 = .onePrime) → p.2 ≤ k := fun p hp ↦
    hB p (by rwa [dropLast_runLengthEncode_append_replicate_of_ne hv hc_ne_one])
  ⟨upperQCond_append_evenSucc_of_trailing_run hv hvk (Or.inl rfl) hc_ne_one hc_ne_prime hA_c hB_c,
    upperQCond_append_evenSucc_of_trailing_run hv hvk (Or.inr rfl) hc_ne_one hc_ne_prime hA_c hB_c⟩

/-- Appending `.evenSucc m'` to `pre ++ [.evenSucc m]` preserves `(Qa)`–`(Qc)`. -/
theorem upperQCond_append_evenSucc_of_even {k m m' : ℕ} {pre : List EvenOnePart}
    (hA : upperQCondA (pre ++ [.evenSucc m])) (hB : upperQCondB k (pre ++ [.evenSucc m])) :
    upperQCondA ((pre ++ [.evenSucc m]) ++ [.evenSucc m']) ∧
      upperQCondB k ((pre ++ [.evenSucc m]) ++ [.evenSucc m']) ∧
      upperQCondC ((pre ++ [.evenSucc m]) ++ [.evenSucc m']) := by
  refine ⟨upperQCondA_append_evenSucc m' hA, fun p hp hp1 ↦ ?_,
    (upperQCondC_append_right (by simp)).mpr (by simp)⟩
  by_cases hmm : m = m'
  · subst hmm; rw [dropLast_runLengthEncode_concat_of_getLast? (by simp)] at hp; exact hB p hp hp1
  · have hlast : (pre ++ [EvenOnePart.evenSucc m]).getLast? ≠ some (.evenSucc m') := by simp [hmm]
    rw [runLengthEncode_concat_of_ne hlast, List.dropLast_concat] at hp
    rcases mem_dropLast_or_eq_getLast? hp with hp' | hplast
    · exact hB p hp' hp1
    · have hfst := getLast?_fst_runLengthEncode (pre ++ [.evenSucc m]); rw [hplast] at hfst
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.map_some] at hfst
      rcases hp1 with h1 | h1 <;> rw [h1] at hfst <;> cases hfst

/-- Suffix case analysis for lists satisfying `(Qa)`–`(Qc)`. -/
theorem upperQ_suffix_cases {k : ℕ} {l : List EvenOnePart}
    (hA : upperQCondA l) (hB : upperQCondB k l) (hC : upperQCondC l) :
    l = [] ∨ (∃ pre m, l = pre ++ [.evenSucc m]) ∨
      (∃ c v, 1 ≤ v ∧ c.getLast? ≠ some .one ∧ c.getLast? ≠ some .onePrime ∧
        upperQCondA c ∧ upperQCondB k c ∧ upperQCondC c ∧ l = c ++ List.replicate v .one) := by
  cases l using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton pre x => cases x with
    | onePrime =>
      exact absurd (by simp : (pre ++ [EvenOnePart.onePrime]).getLast? = some .onePrime) hC
    | evenSucc m => exact Or.inr (Or.inl ⟨pre, m, rfl⟩)
    | one =>
      have hlast : (pre ++ [EvenOnePart.one]).getLast? = some .one := by simp
      obtain ⟨c, v, hv, hc_ne_one, heq⟩ := exists_suffix_replicate_of_getLast? hlast
      rw [heq] at hA hB; have hA_c := upperQCondA_of_append_left hA
      have hc_ne_prime : c.getLast? ≠ some .onePrime := fun hc' ↦ by
        obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le' hv
        exact ((upperQCondA_append_iff c (List.replicate (v' + 1) .one)).mp hA).2.2
          .onePrime .one hc' (by simp [List.replicate_succ]) (Or.inr ⟨rfl, rfl⟩)
      have hB_c : upperQCondB k c := fun p hp hp1 ↦ by
        rw [← dropLast_runLengthEncode_append_replicate_of_ne hv hc_ne_one] at hp
        exact hB p (List.mem_of_mem_dropLast hp) hp1
      exact Or.inr (Or.inr ⟨c, v, hv, hc_ne_one, hc_ne_prime, hA_c, hB_c, hc_ne_prime, heq⟩)

/-! #### Concrete Table `qex` verification (repaired entries, `n = 1..4`, `k = 1, 2`) -/

/-- Counts in Table `qex` for `k = 1` and `n = 1, 2, 3, 4`: `1, 2, 4, 6`. -/
theorem upperQCount_table_k_one : upperQCount 1 1 = 1 ∧ upperQCount 1 2 = 2 ∧
    upperQCount 1 3 = 4 ∧ upperQCount 1 4 = 6 := by decide

/-- Counts in Table `qex` for `k = 2` and `n = 1, 2, 3, 4`: `1, 2, 4, 8`. -/
theorem upperQCount_table_k_two : upperQCount 2 1 = 1 ∧ upperQCount 2 2 = 2 ∧
    upperQCount 2 3 = 4 ∧ upperQCount 2 4 = 8 := by decide

/-- Exact element lists in the repaired Table `qex` for `n = 1..4` and `k = 1, 2`. -/
theorem upperQFinset_table_checks :
    (upperQFinset 1 1).image EvenOneComposition.blocks = {[.one]} ∧
    (upperQFinset 1 2).image EvenOneComposition.blocks = {[.evenSucc 0], [.one, .one]} ∧
    (upperQFinset 1 3).image EvenOneComposition.blocks =
      {[.evenSucc 0, .one], [.one, .evenSucc 0], [.onePrime, .evenSucc 0], [.one, .one, .one]} ∧
    (upperQFinset 1 4).image EvenOneComposition.blocks =
      {[.evenSucc 1], [.evenSucc 0, .evenSucc 0], [.evenSucc 0, .one, .one],
       [.one, .evenSucc 0, .one], [.onePrime, .evenSucc 0, .one],
       [.one, .one, .one, .one]} ∧
    (upperQFinset 2 1).image EvenOneComposition.blocks = {[.one]} ∧
    (upperQFinset 2 2).image EvenOneComposition.blocks = {[.evenSucc 0], [.one, .one]} ∧
    (upperQFinset 2 3).image EvenOneComposition.blocks =
      {[.evenSucc 0, .one], [.one, .evenSucc 0], [.onePrime, .evenSucc 0], [.one, .one, .one]} ∧
    (upperQFinset 2 4).image EvenOneComposition.blocks =
      {[.evenSucc 1], [.evenSucc 0, .evenSucc 0], [.evenSucc 0, .one, .one],
       [.one, .evenSucc 0, .one], [.onePrime, .evenSucc 0, .one],
       [.one, .one, .evenSucc 0], [.onePrime, .onePrime, .evenSucc 0],
       [.one, .one, .one, .one]} := by decide

/-- Verification that `[.one, .evenSucc 0, .one]` (`121`) and `[.onePrime, .evenSucc 0, .one]`
(`1'21`) belong to `Q_{\le 1}(4)` (and `Q_{\le 2}(4)`), whereas the strings with `4 = .evenSucc 1`
in place of `2 = .evenSucc 0` have sum `6`. -/
theorem upperQ_repaired_table_entries_n4 :
    (∃ q₁ q₂ : UpperQComposition 1 4,
      q₁.1.blocks = [.one, .evenSucc 0, .one] ∧
      q₂.1.blocks = [.onePrime, .evenSucc 0, .one]) ∧
    ([.one, .evenSucc 1, .one].map EvenOnePart.val).sum = 6 ∧
    ([.onePrime, .evenSucc 1, .one].map EvenOnePart.val).sum = 6 := by
  refine ⟨⟨⟨⟨[.one, .evenSucc 0, .one], by decide⟩, by decide⟩,
    ⟨⟨[.onePrime, .evenSucc 0, .one], by decide⟩, by decide⟩, rfl, rfl⟩, rfl, rfl⟩

end EvenOneCompositionProperties

end Papers.arxiv_2512_12354
