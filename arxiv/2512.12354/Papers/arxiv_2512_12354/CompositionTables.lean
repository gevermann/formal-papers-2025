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

public import Papers.arxiv_2512_12354.Compositions

/-!
# Structural Inclusions, Initial Values, and Small-`n` Tables

Formalizes the structural inclusions, monotonicity in `k`, `k = 0` and `k = 1` identifications,
initial counts, and small-`n` enumeration tables from Brian Hopkins and Aram Tangboonduangjit,
*"Arndt and Carlitz Compositions"* (`arXiv:2512.12354`, Sections 2–4), built on
`Papers.arxiv_2512_12354.Compositions`:

- **Monotonicity and `k = 0, 1` identifications**:
  `Papers.arxiv_2512_12354.IsLowerCarlitzArndt.mono`,
  `Papers.arxiv_2512_12354.carlitzArndtEquivLowerOne`,
  `Papers.arxiv_2512_12354.caLowerCount_one_eq`,
  `Papers.arxiv_2512_12354.caLowerCount_zero_left`, and
  `Papers.arxiv_2512_12354.IsUpperCarlitzArndt.mono`.
- **Initial values**: `Papers.arxiv_2512_12354.caLowerCount_eq_one_of_le`,
  `Papers.arxiv_2512_12354.caLowerCount_add_two`,
  `Papers.arxiv_2512_12354.caUpperCount_eq_two_pow_of_le`, and
  `Papers.arxiv_2512_12354.caUpperCount_add_three`.
- **Small-`n` table evaluations**: `Papers.arxiv_2512_12354.caCount_table`,
  `Papers.arxiv_2512_12354.noAdjOneCount_table`,
  `Papers.arxiv_2512_12354.caLowerCount_table`, and
  `Papers.arxiv_2512_12354.caUpperCount_table`.

## Main declarations

- `Papers.arxiv_2512_12354.IsLowerCarlitzArndt.mono`,
  `Papers.arxiv_2512_12354.carlitzArndtEquivLowerOne`,
  `Papers.arxiv_2512_12354.caLowerCount_one_eq`,
  `Papers.arxiv_2512_12354.caLowerCount_zero_left`.
- `Papers.arxiv_2512_12354.IsUpperCarlitzArndt.mono`,
  `Papers.arxiv_2512_12354.isUpperCarlitzArndt_of_le_add_two`,
  `Papers.arxiv_2512_12354.not_isUpperCarlitzArndt_add_three_iff`.
- `Papers.arxiv_2512_12354.caLowerCount_eq_one_of_le`,
  `Papers.arxiv_2512_12354.caLowerCount_add_two`,
  `Papers.arxiv_2512_12354.caUpperCount_eq_two_pow_of_le`,
  `Papers.arxiv_2512_12354.caUpperCount_add_three`.
- `Papers.arxiv_2512_12354.caCount_table`, `Papers.arxiv_2512_12354.noAdjOneCount_table`,
  `Papers.arxiv_2512_12354.caLowerCount_table`,
  `Papers.arxiv_2512_12354.caUpperCount_table`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`):

- Section 2 (Table `\label{tabca}`): `Papers.arxiv_2512_12354.caCount_table`.
- Section 2 (Table `\label{tabno11}`): `Papers.arxiv_2512_12354.noAdjOneCount_table`.
- Section 3 (Table `\label{tabcalowerex}`, initial values of `\label{gek}`):
  `Papers.arxiv_2512_12354.caLowerCount_eq_one_of_le`,
  `Papers.arxiv_2512_12354.caLowerCount_add_two`,
  `Papers.arxiv_2512_12354.caLowerCount_table`.
- Section 4 (Table `\label{tabcaupperex}`, initial values of `\label{lek}`):
  `Papers.arxiv_2512_12354.isUpperCarlitzArndt_of_le_add_two`,
  `Papers.arxiv_2512_12354.caUpperCount_eq_two_pow_of_le`,
  `Papers.arxiv_2512_12354.caUpperCount_add_three`,
  `Papers.arxiv_2512_12354.caUpperCount_table`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

open scoped Finset
open Combinatorics

/-! ### Structural inclusions and initial counts -/

/-- Anti-monotonicity of `IsLowerCarlitzArndt k` in `k`. -/
theorem IsLowerCarlitzArndt.mono {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) {c : Composition n}
    (hc : IsLowerCarlitzArndt k₂ c) : IsLowerCarlitzArndt k₁ c :=
  (isLowerCarlitzArndt_iff k₁).mpr
    (((isLowerCarlitzArndt_iff k₂).mp hc).mono fun h ↦ diffGe_mono hk h)

/-- Nested inclusion `CA_{\ge k+1}(n) ⊆ CA_{\ge k}(n)`. -/
theorem lowerCarlitzArndtFinset_succ_subset (k n : ℕ) :
    lowerCarlitzArndtFinset (k + 1) n ⊆ lowerCarlitzArndtFinset k n := fun _ hc ↦
  mem_lowerCarlitzArndtFinset_iff.mpr ((mem_lowerCarlitzArndtFinset_iff.mp hc).mono (Nat.le_succ k))

/-- `CA_{\ge 1}(n)` coincides predicate-wise with `CA(n)`. -/
theorem isLowerCarlitzArndt_one_iff {n : ℕ} {c : Composition n} :
    IsLowerCarlitzArndt 1 c ↔ IsCarlitzArndt c := by
  simp only [isLowerCarlitzArndt_iff, isCarlitzArndt_iff]
  rw [show diffGe 1 = (· ≠ ·) by funext a b; exact propext (diffGe_one_iff a b)]

/-- Canonical identification `CA(n) ≃ CA_{\ge 1}(n)`. -/
def carlitzArndtEquivLowerOne (n : ℕ) : CarlitzArndt n ≃ LowerCarlitzArndt 1 n where
  toFun c := ⟨c.1, isLowerCarlitzArndt_one_iff.mpr c.2⟩
  invFun c := ⟨c.1, isLowerCarlitzArndt_one_iff.mp c.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem carlitzArndtEquivLowerOne_apply (n : ℕ) (c : CarlitzArndt n) :
    (carlitzArndtEquivLowerOne n c).1 = c.1 := rfl

@[simp] theorem carlitzArndtEquivLowerOne_symm_apply (n : ℕ) (c : LowerCarlitzArndt 1 n) :
    ((carlitzArndtEquivLowerOne n).symm c).1 = c.1 := rfl

/-- `ca_{\ge 1}(n) = ca(n)`. -/
theorem caLowerCount_one_eq (n : ℕ) : caLowerCount 1 n = caCount n := by
  rw [caLowerCount_def, caCount_def, Fintype.card_congr (carlitzArndtEquivLowerOne n).symm]

/-- Allowing `k = 0` imposes no restriction: every composition satisfies `IsLowerCarlitzArndt 0`. -/
theorem isLowerCarlitzArndt_zero {n : ℕ} (c : Composition n) : IsLowerCarlitzArndt 0 c :=
  (isLowerCarlitzArndt_iff 0).mpr (PairwiseEvenRel.of_rel diffGe_zero c.blocks)

/-- `CA_{\ge 0}(n) = C(n)`. -/
theorem lowerCarlitzArndtFinset_zero_left (n : ℕ) :
    lowerCarlitzArndtFinset 0 n = Finset.univ := by
  ext c
  rw [mem_lowerCarlitzArndtFinset_iff]
  simpa using isLowerCarlitzArndt_zero c

/-- Allowing `k = 0` gives `ca_{\ge 0}(n) = 2^{n-1}`. -/
theorem caLowerCount_zero_left (n : ℕ) : caLowerCount 0 n = 2 ^ (n - 1) := by
  rw [caLowerCount_eq_card_finset, lowerCarlitzArndtFinset_zero_left, Finset.card_univ,
    composition_card]

/-- Monotonicity of `IsUpperCarlitzArndt k` in `k`. -/
theorem IsUpperCarlitzArndt.mono {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) {c : Composition n}
    (hc : IsUpperCarlitzArndt k₁ c) : IsUpperCarlitzArndt k₂ c :=
  (isUpperCarlitzArndt_iff k₂).mpr
    (((isUpperCarlitzArndt_iff k₁).mp hc).mono fun h ↦ diffLe_mono hk h)

/-- Nested inclusion `CA_{\le k}(n) ⊆ CA_{\le k+1}(n)`. -/
theorem upperCarlitzArndtFinset_subset_succ (k n : ℕ) :
    upperCarlitzArndtFinset k n ⊆ upperCarlitzArndtFinset (k + 1) n := fun _ hc ↦
  mem_upperCarlitzArndtFinset_iff.mpr ((mem_upperCarlitzArndtFinset_iff.mp hc).mono (Nat.le_succ k))

/-- Empty composition count `ca_{\ge k}(0) = 1`. -/
theorem caLowerCount_zero (k : ℕ) : caLowerCount k 0 = 1 := by
  rw [caLowerCount_eq_card_posCompositions_filter, posCompositions_zero]
  simp only [Finset.filter_singleton, pairwiseEvenRel_nil, ↓reduceIte, Finset.card_singleton]

/-- For `0 < n ≤ k + 1`, every composition in `CA_{\ge k}(n)` is `Composition.single n hn_pos`. -/
theorem eq_single_of_isLowerCarlitzArndt {k n : ℕ} (hn_pos : 0 < n) (hn : n ≤ k + 1)
    {c : Composition n} (hc : IsLowerCarlitzArndt k c) : c = Composition.single n hn_pos := by
  rw [isLowerCarlitzArndt_iff] at hc
  cases hblocks : c.blocks with
  | nil =>
    have hsum := c.blocks_sum
    rw [hblocks, List.sum_nil] at hsum; omega
  | cons a t =>
    cases t with
    | nil =>
      ext1
      have hsum := c.blocks_sum
      rw [hblocks, List.sum_singleton] at hsum
      simp [hblocks, hsum]
    | cons b t' =>
      rw [hblocks, pairwiseEvenRel_cons_cons, diffGe_def] at hc
      have ha : 1 ≤ a := c.one_le_blocks (by simp [hblocks])
      have hb : 1 ≤ b := c.one_le_blocks (by simp [hblocks])
      have hsum := c.blocks_sum
      rw [hblocks, List.sum_cons, List.sum_cons] at hsum; omega

/-- Initial values `ca_{\ge k}(n) = 1` for `n ≤ k + 1`. -/
theorem caLowerCount_eq_one_of_le {k n : ℕ} (hn : n ≤ k + 1) : caLowerCount k n = 1 := by
  cases n with
  | zero => exact caLowerCount_zero k
  | succ m =>
    have hm_pos : 0 < m + 1 := Nat.succ_pos m
    have huniq : lowerCarlitzArndtFinset k (m + 1) = {Composition.single (m + 1) hm_pos} := by
      ext c
      simp only [mem_lowerCarlitzArndtFinset_iff, Finset.mem_singleton]
      refine ⟨fun hc ↦ eq_single_of_isLowerCarlitzArndt hm_pos hn hc, fun hc ↦ ?_⟩
      subst hc; simp [isLowerCarlitzArndt_iff]
    rw [caLowerCount_eq_card_finset, huniq, Finset.card_singleton]

/-- Explicit block-list characterization of `CA_{\ge k}(k + 2)`:
`[k + 2]`, `[k + 1, 1]`, and `[1, k + 1]`. -/
theorem lowerCarlitzArndtBlocks_add_two (k : ℕ) :
    (posCompositions (k + 2)).filter (PairwiseEvenRel (diffGe k)) =
      {[k + 2], [k + 1, 1], [1, k + 1]} := by
  ext K
  simp only [Finset.mem_filter, mem_posCompositions_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hpos, hsum⟩, hrel⟩
    rcases K with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hsum
    · simp only [List.sum_singleton] at hsum; exact Or.inl (by simp [hsum])
    · rw [pairwiseEvenRel_cons_cons, diffGe_def] at hrel
      have ha : 1 ≤ a := hpos a (by simp)
      have hb : 1 ≤ b := hpos b (by simp)
      simp only [List.sum_cons] at hsum
      have ht_len : t.length = 0 := by
        have := length_le_sum_of_forall_pos (K := t) fun x hx ↦ hpos x (by simp [hx])
        omega
      obtain rfl : t = [] := List.length_eq_zero_iff.mp ht_len
      rcases hrel.1 with hab | hba
      · exact Or.inr (Or.inr (by simp [show a = 1 by omega, show b = k + 1 by omega]))
      · exact Or.inr (Or.inl (by simp [show a = k + 1 by omega, show b = 1 by omega]))
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨fun x hx ↦ ?_, by simp⟩, by simp⟩
      simp only [List.mem_singleton] at hx; omega
    · refine ⟨⟨fun x hx ↦ ?_, by simp⟩, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega
      · simp [diffGe_def]; omega
    · refine ⟨⟨fun x hx ↦ ?_, by simp; omega⟩, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega
      · simp [diffGe_def]; omega

/-- Initial value `ca_{\ge k}(k + 2) = 3` for `1 ≤ k`. -/
theorem caLowerCount_add_two {k : ℕ} (hk : 1 ≤ k) : caLowerCount k (k + 2) = 3 := by
  rw [caLowerCount_eq_card_posCompositions_filter, lowerCarlitzArndtBlocks_add_two]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp; omega
  · simp

private theorem pairwiseEvenRel_diffLe_of_forall_pos_sum_le {k : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → l.sum ≤ k + 2 → PairwiseEvenRel (diffLe k) l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: t, hpos, hsum => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    simp only [List.sum_cons] at hsum
    exact ⟨⟨by omega, by omega⟩,
      pairwiseEvenRel_diffLe_of_forall_pos_sum_le (fun x hx ↦ hpos x (by simp [hx])) (by omega)⟩

/-- For `n ≤ k + 2`, every composition of `n` lies in `CA_{\le k}(n)`. -/
theorem isUpperCarlitzArndt_of_le_add_two {k n : ℕ} (hn : n ≤ k + 2) (c : Composition n) :
    IsUpperCarlitzArndt k c :=
  (isUpperCarlitzArndt_iff k).mpr
    (pairwiseEvenRel_diffLe_of_forall_pos_sum_le (fun _ hx ↦ c.one_le_blocks hx)
      (c.blocks_sum.le.trans hn))

/-- Initial values `ca_{\le k}(n) = 2^{n-1}` for `n ≤ k + 2`. -/
theorem caUpperCount_eq_two_pow_of_le {k n : ℕ} (hn : n ≤ k + 2) :
    caUpperCount k n = 2 ^ (n - 1) := by
  have huniv : upperCarlitzArndtFinset k n = Finset.univ := by
    ext c
    rw [mem_upperCarlitzArndtFinset_iff]
    simpa using isUpperCarlitzArndt_of_le_add_two hn c
  rw [caUpperCount_eq_card_finset, huniv, Finset.card_univ, composition_card]

private theorem not_pairwiseEvenRel_diffLe_add_three_iff (k : ℕ) :
    ∀ {K : List ℕ}, (∀ x ∈ K, 1 ≤ x) → K.sum = k + 3 →
      (¬PairwiseEvenRel (diffLe k) K ↔ K = [k + 2, 1] ∨ K = [1, k + 2])
  | [], _, hsum => by simp at hsum
  | [a], _, _ => by simp
  | a :: b :: t, hpos, hsum => by
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    simp only [List.sum_cons] at hsum
    have ht : PairwiseEvenRel (diffLe k) t :=
      pairwiseEvenRel_diffLe_of_forall_pos_sum_le (fun x hx ↦ hpos x (by simp [hx])) (by omega)
    rw [pairwiseEvenRel_cons_cons, not_and_or, iff_true_intro ht, not_true_eq_false, or_false,
      not_diffLe_iff]
    constructor
    · intro hbad
      have ht_len : t.length = 0 := by
        have := length_le_sum_of_forall_pos (K := t) fun x hx ↦ hpos x (by simp [hx])
        omega
      obtain rfl : t = [] := List.length_eq_zero_iff.mp ht_len
      rcases hbad with h1 | h2
      · exact Or.inl (by simp [show b = 1 by omega, show a = k + 2 by omega])
      · exact Or.inr (by simp [show a = 1 by omega, show b = k + 2 by omega])
    · rintro (h1 | h2)
      · rcases List.cons.inj h1 with ⟨rfl, h1'⟩; rcases List.cons.inj h1' with ⟨rfl, _⟩
        exact Or.inl (by omega)
      · rcases List.cons.inj h2 with ⟨rfl, h2'⟩; rcases List.cons.inj h2' with ⟨rfl, _⟩
        exact Or.inr (by omega)

/-- For `n = k + 3`, a composition fails `IsUpperCarlitzArndt k` if and only if its block list is
`[k + 2, 1]` or `[1, k + 2]`. -/
theorem not_isUpperCarlitzArndt_add_three_iff {k : ℕ} {c : Composition (k + 3)} :
    ¬IsUpperCarlitzArndt k c ↔ c.blocks = [k + 2, 1] ∨ c.blocks = [1, k + 2] := by
  rw [isUpperCarlitzArndt_iff]
  exact not_pairwiseEvenRel_diffLe_add_three_iff k (fun _ hx ↦ c.one_le_blocks hx) c.blocks_sum

/-- Initial value `ca_{\le k}(k + 3) = 2^{k+2} - 2`. -/
theorem caUpperCount_add_three (k : ℕ) : caUpperCount k (k + 3) = 2 ^ (k + 2) - 2 := by
  have hexcl :
      (posCompositions (k + 3)).filter (fun K ↦ ¬PairwiseEvenRel (diffLe k) K) =
        {[k + 2, 1], [1, k + 2]} := by
    ext K
    simp only [Finset.mem_filter, mem_posCompositions_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hpos, hsum⟩, hnot⟩
      exact (not_pairwiseEvenRel_diffLe_add_three_iff k hpos hsum).mp hnot
    · rintro (rfl | rfl)
      · refine ⟨⟨fun x hx ↦ ?_, by simp⟩, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        · simp [diffLe_def]; omega
      · refine ⟨⟨fun x hx ↦ ?_, by simp; omega⟩, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        · simp [diffLe_def]; omega
  have hsum_card :=
    Finset.card_filter_add_card_filter_not (PairwiseEvenRel (diffLe k))
      (s := posCompositions (k + 3))
  rw [← caUpperCount_eq_card_posCompositions_filter, hexcl,
    Finset.card_pair (by simp), card_posCompositions] at hsum_card
  have hsub : k + 3 - 1 = k + 2 := by omega
  rw [hsub] at hsum_card; omega

/-! ### Small-`n` table evaluations -/

private def posCompListAux : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | _ + 1, 0 => [[]]
  | fuel + 1, n + 1 =>
    (List.finRange (n + 1)).reverse.flatMap fun i ↦
      (posCompListAux fuel (n - i.1)).map ((i.1 + 1) :: ·)

private def posCompList (n : ℕ) : List (List ℕ) :=
  posCompListAux (n + 1) n

private theorem mem_posCompListAux_iff :
    ∀ {fuel n : ℕ}, n < fuel → ∀ {K : List ℕ},
      K ∈ posCompListAux fuel n ↔ (∀ x ∈ K, 1 ≤ x) ∧ K.sum = n
  | 0, _, hn, _ => by omega
  | _ + 1, 0, _, K => by
    simp only [posCompListAux, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hpos, hsum⟩
      cases K with
      | nil => rfl
      | cons a t =>
        have ha : 1 ≤ a := hpos a (by simp)
        simp only [List.sum_cons] at hsum
        omega
  | fuel + 1, n + 1, hn, K => by
    simp only [posCompListAux, List.mem_flatMap, List.mem_reverse, List.mem_finRange, true_and,
      List.mem_map]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      obtain ⟨ht_pos, ht_sum⟩ := (mem_posCompListAux_iff (fuel := fuel) (by omega)).mp ht
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact ht_pos x hx
      · simp only [List.sum_cons, ht_sum]; omega
    · rintro ⟨hpos, hsum⟩
      cases K with
      | nil => simp at hsum
      | cons a t =>
        have ha : 1 ≤ a := hpos a (by simp)
        simp only [List.sum_cons] at hsum
        have hlt : n - (a - 1) < fuel := by omega
        refine ⟨⟨a - 1, by omega⟩, t, (mem_posCompListAux_iff hlt).mpr ⟨?_, ?_⟩, ?_⟩
        · exact fun x hx ↦ hpos x (by simp [hx])
        · omega
        · simp; omega

private theorem mem_posCompList_iff {n : ℕ} {K : List ℕ} :
    K ∈ posCompList n ↔ (∀ x ∈ K, 1 ≤ x) ∧ K.sum = n :=
  mem_posCompListAux_iff (Nat.lt_succ_self n)

private theorem posCompListAux_nodup : ∀ (fuel n : ℕ), (posCompListAux fuel n).Nodup
  | 0, _ => by simp [posCompListAux]
  | _ + 1, 0 => by simp [posCompListAux]
  | fuel + 1, n + 1 => by
    simp only [posCompListAux]
    refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
    · exact (posCompListAux_nodup fuel (n - i.1)).map (fun _ _ h ↦ (List.cons.inj h).2)
    · refine (List.nodup_reverse.mpr (List.nodup_finRange (n + 1))).imp ?_
      intro i j hij
      simp only [List.Disjoint, List.mem_map]
      rintro x ⟨t₁, _, rfl⟩ ⟨t₂, _, hcons⟩
      have hhead := (List.cons.inj hcons).1
      exact hij (Fin.ext (by omega))

private theorem posCompList_nodup (n : ℕ) : (posCompList n).Nodup :=
  posCompListAux_nodup (n + 1) n

private theorem posCompositions_eq_toFinset (n : ℕ) :
    posCompositions n = (posCompList n).toFinset := by
  ext K
  simp [mem_posCompositions_iff, mem_posCompList_iff]

private theorem filter_posCompositions_eq_toFinset (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    (posCompositions n).filter P = ((posCompList n).filter (fun K ↦ decide (P K))).toFinset := by
  ext K
  simp [posCompositions_eq_toFinset]

private theorem card_filter_posCompositions_eq (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    ((posCompositions n).filter P).card =
      ((posCompList n).filter (fun K ↦ decide (P K))).length := by
  rw [filter_posCompositions_eq_toFinset, List.toFinset_card_of_nodup]
  exact (posCompList_nodup n).filter _

private theorem caCount_eval_eq (n m : ℕ)
    (h : ((posCompList n).filter (fun K ↦ decide (PairwiseEvenRel (· ≠ ·) K))).length = m) :
    caCount n = m := by
  rwa [caCount_eq_card_posCompositions_filter, card_filter_posCompositions_eq]

private theorem noAdjOneCount_eval_eq (n m : ℕ)
    (h : ((posCompList n).filter (fun K ↦ decide (NoAdjOneList K))).length = m) :
    noAdjOneCount n = m := by
  rwa [noAdjOneCount_eq_card_posCompositions_filter, card_filter_posCompositions_eq]

private theorem caLowerCount_eval_eq (k n m : ℕ)
    (h : ((posCompList n).filter (fun K ↦ decide (PairwiseEvenRel (diffGe k) K))).length = m) :
    caLowerCount k n = m := by
  rwa [caLowerCount_eq_card_posCompositions_filter, card_filter_posCompositions_eq]

private theorem caUpperCount_eval_eq (k n m : ℕ)
    (h : ((posCompList n).filter (fun K ↦ decide (PairwiseEvenRel (diffLe k) K))).length = m) :
    caUpperCount k n = m := by
  rwa [caUpperCount_eq_card_posCompositions_filter, card_filter_posCompositions_eq]

/-- Concrete counts `ca(1..6) = (1, 1, 3, 5, 9, 17)` and explicit element list for `n = 6`. -/
theorem caCount_table :
    caCount 1 = 1 ∧ caCount 2 = 1 ∧ caCount 3 = 3 ∧
      caCount 4 = 5 ∧ caCount 5 = 9 ∧ caCount 6 = 17 ∧
      (posCompositions 6).filter (PairwiseEvenRel (· ≠ ·)) =
        {[6], [5, 1], [4, 2], [4, 1, 1], [3, 2, 1], [3, 1, 2], [2, 4], [2, 3, 1], [2, 1, 3],
          [2, 1, 2, 1], [2, 1, 1, 2], [1, 5], [1, 4, 1], [1, 3, 2], [1, 2, 3], [1, 2, 2, 1],
          [1, 2, 1, 2]} := by
  refine ⟨caCount_eval_eq 1 1 (by decide), caCount_eval_eq 2 1 (by decide),
    caCount_eval_eq 3 3 (by decide), caCount_eval_eq 4 5 (by decide),
    caCount_eval_eq 5 9 (by decide), caCount_eval_eq 6 17 (by decide), ?_⟩
  rw [filter_posCompositions_eq_toFinset]
  have hlist : (posCompList 6).filter (fun K ↦ decide (PairwiseEvenRel (· ≠ ·) K)) =
      [[6], [5, 1], [4, 2], [4, 1, 1], [3, 2, 1], [3, 1, 2], [2, 4], [2, 3, 1], [2, 1, 3],
        [2, 1, 2, 1], [2, 1, 1, 2], [1, 5], [1, 4, 1], [1, 3, 2], [1, 2, 3], [1, 2, 2, 1],
        [1, 2, 1, 2]] := by decide
  rw [hlist]
  simp [List.toFinset_cons, List.toFinset_nil]

/-- Concrete counts `c_{\widehat{1,1}}(1..5) = (1, 1, 3, 5, 9)` and explicit `n = 5` list. -/
theorem noAdjOneCount_table :
    noAdjOneCount 1 = 1 ∧ noAdjOneCount 2 = 1 ∧ noAdjOneCount 3 = 3 ∧
      noAdjOneCount 4 = 5 ∧ noAdjOneCount 5 = 9 ∧
      (posCompositions 5).filter NoAdjOneList =
        {[5], [4, 1], [3, 2], [2, 3], [2, 2, 1], [2, 1, 2], [1, 4], [1, 3, 1], [1, 2, 2]} := by
  refine ⟨noAdjOneCount_eval_eq 1 1 (by decide), noAdjOneCount_eval_eq 2 1 (by decide),
    noAdjOneCount_eval_eq 3 3 (by decide), noAdjOneCount_eval_eq 4 5 (by decide),
    noAdjOneCount_eval_eq 5 9 (by decide), ?_⟩
  rw [filter_posCompositions_eq_toFinset]
  have hlist : (posCompList 5).filter (fun K ↦ decide (NoAdjOneList K)) =
      [[5], [4, 1], [3, 2], [2, 3], [2, 2, 1], [2, 1, 2], [1, 4], [1, 3, 1], [1, 2, 2]] := by
    decide
  rw [hlist]
  simp [List.toFinset_cons, List.toFinset_nil]

/-- Concrete counts and `n = 6` lists for `CA_{\ge 2}` and `CA_{\ge 3}` on `n = 1..6`. -/
theorem caLowerCount_table :
    (caLowerCount 2 1 = 1 ∧ caLowerCount 2 2 = 1 ∧ caLowerCount 2 3 = 1 ∧
      caLowerCount 2 4 = 3 ∧ caLowerCount 2 5 = 5 ∧ caLowerCount 2 6 = 9) ∧
      (caLowerCount 3 1 = 1 ∧ caLowerCount 3 2 = 1 ∧ caLowerCount 3 3 = 1 ∧
        caLowerCount 3 4 = 1 ∧ caLowerCount 3 5 = 3 ∧ caLowerCount 3 6 = 5) ∧
      (posCompositions 6).filter (PairwiseEvenRel (diffGe 2)) =
        {[6], [5, 1], [4, 2], [4, 1, 1], [3, 1, 2], [2, 4], [1, 5], [1, 4, 1], [1, 3, 2]} ∧
      (posCompositions 6).filter (PairwiseEvenRel (diffGe 3)) =
        {[6], [5, 1], [4, 1, 1], [1, 5], [1, 4, 1]} := by
  refine ⟨⟨caLowerCount_eval_eq 2 1 1 (by decide), caLowerCount_eval_eq 2 2 1 (by decide),
      caLowerCount_eval_eq 2 3 1 (by decide), caLowerCount_eval_eq 2 4 3 (by decide),
      caLowerCount_eval_eq 2 5 5 (by decide), caLowerCount_eval_eq 2 6 9 (by decide)⟩,
    ⟨caLowerCount_eval_eq 3 1 1 (by decide), caLowerCount_eval_eq 3 2 1 (by decide),
      caLowerCount_eval_eq 3 3 1 (by decide), caLowerCount_eval_eq 3 4 1 (by decide),
      caLowerCount_eval_eq 3 5 3 (by decide), caLowerCount_eval_eq 3 6 5 (by decide)⟩, ?_, ?_⟩
  · rw [filter_posCompositions_eq_toFinset]
    have hlist : (posCompList 6).filter (fun K ↦ decide (PairwiseEvenRel (diffGe 2) K)) =
        [[6], [5, 1], [4, 2], [4, 1, 1], [3, 1, 2], [2, 4], [1, 5], [1, 4, 1], [1, 3, 2]] := by
      decide
    rw [hlist]; simp [List.toFinset_cons, List.toFinset_nil]
  · rw [filter_posCompositions_eq_toFinset]
    have hlist : (posCompList 6).filter (fun K ↦ decide (PairwiseEvenRel (diffGe 3) K)) =
        [[6], [5, 1], [4, 1, 1], [1, 5], [1, 4, 1]] := by
      decide
    rw [hlist]; simp [List.toFinset_cons, List.toFinset_nil]

/-- Concrete counts and `n = 4` lists for `CA_{\le 1}` and `CA_{\le 2}` on `n = 1..4`. -/
theorem caUpperCount_table :
    (caUpperCount 1 1 = 1 ∧ caUpperCount 1 2 = 2 ∧
      caUpperCount 1 3 = 4 ∧ caUpperCount 1 4 = 6) ∧
      (caUpperCount 2 1 = 1 ∧ caUpperCount 2 2 = 2 ∧
        caUpperCount 2 3 = 4 ∧ caUpperCount 2 4 = 8) ∧
      (posCompositions 4).filter (PairwiseEvenRel (diffLe 1)) =
        {[4], [2, 2], [2, 1, 1], [1, 2, 1], [1, 1, 2], [1, 1, 1, 1]} ∧
      (posCompositions 4).filter (PairwiseEvenRel (diffLe 2)) =
        {[4], [3, 1], [2, 2], [2, 1, 1], [1, 3], [1, 2, 1], [1, 1, 2], [1, 1, 1, 1]} := by
  refine ⟨⟨caUpperCount_eval_eq 1 1 1 (by decide), caUpperCount_eval_eq 1 2 2 (by decide),
      caUpperCount_eval_eq 1 3 4 (by decide), caUpperCount_eval_eq 1 4 6 (by decide)⟩,
    ⟨caUpperCount_eval_eq 2 1 1 (by decide), caUpperCount_eval_eq 2 2 2 (by decide),
      caUpperCount_eval_eq 2 3 4 (by decide), caUpperCount_eval_eq 2 4 8 (by decide)⟩, ?_, ?_⟩
  · rw [filter_posCompositions_eq_toFinset]
    have hlist : (posCompList 4).filter (fun K ↦ decide (PairwiseEvenRel (diffLe 1) K)) =
        [[4], [2, 2], [2, 1, 1], [1, 2, 1], [1, 1, 2], [1, 1, 1, 1]] := by
      decide
    rw [hlist]; simp [List.toFinset_cons, List.toFinset_nil]
  · rw [filter_posCompositions_eq_toFinset]
    have hlist : (posCompList 4).filter (fun K ↦ decide (PairwiseEvenRel (diffLe 2) K)) =
        [[4], [3, 1], [2, 2], [2, 1, 1], [1, 3], [1, 2, 1], [1, 1, 2], [1, 1, 1, 1]] := by
      decide
    rw [hlist]; simp [List.toFinset_cons, List.toFinset_nil]

end Papers.arxiv_2512_12354
