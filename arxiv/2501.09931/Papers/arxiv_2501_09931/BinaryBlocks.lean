module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Further Results for the
   Capacity Statistic Distribution on Compositions of 1's and 2's", arXiv:2501.09931 (v1),
   https://arxiv.org/abs/2501.09931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09931.Defs

/-!
# Binary `{1, 2}`-Compositions: Block Decompositions and Capacity Weights

Shared `{1, 2}`-composition decomposition infrastructure, canonical compositions `onesComp` and
`singleTwoEndComp`, and subset capacity-weight polynomials `capWeight` for Mark Shattuck,
*Further Results for the Capacity Statistic Distribution on Compositions of 1's and 2's*
(`arXiv:2501.09931v1`), formalized under standard Lean axioms.

## Main declarations

* `capWeight`, `capWeight_def`, `capWeight_empty`, `capWeight_singleton`,
  `capWeight_binCompositions`, `capWeight_union_disjoint`, `capWeight_union`,
  `capWeight_sdiff_singleton`: subset capacity weight polynomials and set-algebraic identities.
* `onesComp`, `onesComp_def`, `blocks_onesComp`, `onesComp_mem_binCompositions`, `cap_onesComp`,
  `eq_onesComp_of_blocks_replicate`, `eq_onesComp_of_two_notMem`: canonical all-`1`s binary
  composition `1^m`.
* `singleTwoEndComp`, `singleTwoEndComp_def`, `blocks_singleTwoEndComp`,
  `singleTwoEndComp_mem_binCompositions`, `cap_singleTwoEndComp`: canonical binary composition
  `1^(m - 2) 2` with a single terminal `2`.
* `binList_trailing_ones`, `binCompositions_trailing_ones`, `append_two_replicate_one_inj`,
  `binCompositions_two_twos_decomp`, `binList_two_twos_inj`,
  `binCompositions_outer_ones_two_mid_two`, `outer_ones_two_mid_two_inj`,
  `cap_outer_ones_two_mid_two`, `cap_insert_one_before_last_two`, `cap_insert_two_after_last_two`:
  canonical `{1, 2}`-block decompositions, uniqueness lemmas, and capacity-insertion laws.
* `card_binCompositions_count_two_le_one`, `capWeight_filter_count_two_ge_two`: enumeration of
  `{1, 2}`-compositions with at most one `2` and capacity weight of the complementary subset with
  at least two `2`s.

## Source correspondence

* Section 1 (`main.tex`, lines 57–132): `onesComp`, `singleTwoEndComp`, `capWeight`.
* Section 2.2–2.4 (`main.tex`, lines 175–221, 300–379): `binList_trailing_ones`,
  `binCompositions_trailing_ones`, `binCompositions_two_twos_decomp`,
  `binCompositions_outer_ones_two_mid_two`, `cap_insert_one_before_last_two`,
  `cap_insert_two_after_last_two`, `card_binCompositions_count_two_le_one`,
  `capWeight_filter_count_two_ge_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

/-! ### Internal `{1, 2}`-list helpers -/

private lemma binList_pos {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2) : ∀ b ∈ l, 0 < b :=
  fun b hb ↦ by rcases hl b hb with rfl | rfl <;> omega

private lemma isBinList_append {l₁ l₂ : List ℕ}
    (h₁ : ∀ b ∈ l₁, b = 1 ∨ b = 2) (h₂ : ∀ b ∈ l₂, b = 1 ∨ b = 2) :
    ∀ b ∈ l₁ ++ l₂, b = 1 ∨ b = 2 :=
  fun b hb ↦ (List.mem_append.mp hb).elim (h₁ b) (h₂ b)

private lemma isBinList_replicate_one (m : ℕ) : ∀ b ∈ List.replicate m 1, b = 1 ∨ b = 2 :=
  fun _ hb ↦ Or.inl (List.eq_of_mem_replicate hb)

private lemma isBinList_two : ∀ b ∈ ([2] : List ℕ), b = 1 ∨ b = 2 := by decide

private lemma isBinList_two_two : ∀ b ∈ ([2, 2] : List ℕ), b = 1 ∨ b = 2 := by decide

private lemma count_two_replicate_one (z : ℕ) : (List.replicate z 1).count 2 = 0 := by
  simp [List.count_replicate]

private lemma replicate_append_not_head_inj {α : Type*} {x : α} :
    ∀ {m₁ m₂ : ℕ} {r₁ r₂ : List α},
      (∀ h, r₁.head? = some h → h ≠ x) → (∀ h, r₂.head? = some h → h ≠ x) →
      List.replicate m₁ x ++ r₁ = List.replicate m₂ x ++ r₂ → m₁ = m₂ ∧ r₁ = r₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, by simpa using heq⟩
  | 0, m₂ + 1, _, _, hr₁, _, heq => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
    subst heq; exact absurd rfl (hr₁ x rfl)
  | m₁ + 1, 0, _, _, _, hr₂, heq => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
    exact absurd rfl (hr₂ x (by simp [← heq]))
  | m₁ + 1, m₂ + 1, _, _, hr₁, hr₂, heq => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
    obtain ⟨hm, hr⟩ := replicate_append_not_head_inj hr₁ hr₂ heq
    exact ⟨congrArg Nat.succ hm, hr⟩

/-! ### Subset capacity weights -/

/-- Capacity weight polynomial $\sum_{\pi \in S} y^{\mathrm{cap}(\pi)}$ of a finite subset
`S : Finset (Composition n)` over a commutative semiring `R`. -/
noncomputable def capWeight (R : Type*) [CommSemiring R] {n : ℕ}
    (S : Finset (Composition n)) : Polynomial R :=
  ∑ π ∈ S, Polynomial.X ^ cap π

/-- Unfolding equation for `capWeight`. -/
theorem capWeight_def (R : Type*) [CommSemiring R] {n : ℕ} (S : Finset (Composition n)) :
    capWeight R S = ∑ π ∈ S, Polynomial.X ^ cap π := by rfl

/-- Capacity weight of the empty subset is `0`. -/
@[simp, grind =] theorem capWeight_empty (R : Type*) [CommSemiring R] {n : ℕ} :
    capWeight R (∅ : Finset (Composition n)) = 0 := by simp [capWeight_def]

/-- Capacity weight of a singleton `{π}` is `X ^ cap π`. -/
@[simp, grind =] theorem capWeight_singleton (R : Type*) [CommSemiring R] {n : ℕ}
    (π : Composition n) : capWeight R ({π} : Finset (Composition n)) = Polynomial.X ^ cap π := by
  simp [capWeight_def]

/-- Capacity weight of all of `binCompositions n` coincides with `capDistPoly R n`. -/
@[simp] theorem capWeight_binCompositions (R : Type*) [CommSemiring R] (n : ℕ) :
    capWeight R (binCompositions n) = capDistPoly R n := by rw [capWeight_def, capDistPoly_def]

/-- Additivity of `capWeight` over disjoint unions. -/
theorem capWeight_union_disjoint (R : Type*) [CommSemiring R] {n : ℕ}
    {S T : Finset (Composition n)} (h : Disjoint S T) :
    capWeight R (S ∪ T) = capWeight R S + capWeight R T := by
  rw [capWeight_def, Finset.sum_union h, ← capWeight_def, ← capWeight_def]

/-- Inclusion-exclusion identity for `capWeight` over a commutative ring `R`. -/
theorem capWeight_union (R : Type*) [CommRing R] {n : ℕ} (S T : Finset (Composition n)) :
    capWeight R (S ∪ T) = capWeight R S + capWeight R T - capWeight R (S ∩ T) := by
  rw [capWeight_def, capWeight_def, capWeight_def, capWeight_def]
  exact eq_sub_of_add_eq Finset.sum_union_inter

/-- Removing an element `π ∈ S` subtracts `X ^ cap π` from `capWeight R S`. -/
theorem capWeight_sdiff_singleton (R : Type*) [CommRing R] {n : ℕ}
    {S : Finset (Composition n)} {π : Composition n} (hπ : π ∈ S) :
    capWeight R (S \ {π}) = capWeight R S - Polynomial.X ^ cap π := by
  have hunion : (S \ {π}) ∪ {π} = S := Finset.sdiff_union_self_eq_union.trans
    (Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hπ))
  have h := capWeight_union_disjoint R (Finset.sdiff_disjoint (s := {π}) (t := S))
  rw [hunion, capWeight_singleton] at h
  exact eq_sub_of_add_eq h.symm

/-! ### Canonical `{1, 2}`-compositions `onesComp` and `singleTwoEndComp` -/

/-- The all-`1`s `{1, 2}`-composition `1^m` of `m`. -/
def onesComp (m : ℕ) : Composition m :=
  mkComposition (List.replicate m 1) (binList_pos (isBinList_replicate_one m)) (by simp)

/-- Unfolding equation for `onesComp`. -/
theorem onesComp_def (m : ℕ) :
    onesComp m = mkComposition (List.replicate m 1)
      (fun _ h ↦ (List.eq_of_mem_replicate h).symm ▸ Nat.one_pos) (by simp) := by rfl

/-- The block list of `onesComp m` is `List.replicate m 1`. -/
@[simp] theorem blocks_onesComp (m : ℕ) : (onesComp m).blocks = List.replicate m 1 := by rfl

/-- The all-`1`s composition `onesComp m` belongs to `binCompositions m`. -/
theorem onesComp_mem_binCompositions (m : ℕ) : onesComp m ∈ binCompositions m :=
  (mem_binCompositions_iff _).mpr (isBinList_replicate_one m)

/-- The all-`1`s composition `onesComp m` has zero water capacity. -/
@[simp] theorem cap_onesComp (m : ℕ) : cap (onesComp m) = 0 := by
  rw [cap_eq_listCap, blocks_onesComp]
  exact listCap_eq_zero_of_count_two_le_one (isBinList_replicate_one m)
    (by simp [count_two_replicate_one])

/-- Any composition `π : Composition m` whose blocks are all `1`s equals `onesComp m`. -/
theorem eq_onesComp_of_blocks_replicate {m : ℕ} {π : Composition m}
    (hp : π.blocks = List.replicate π.blocks.length 1) : π = onesComp m := by
  apply Composition.ext
  have hs := congrArg List.sum hp
  rw [π.blocks_sum, List.sum_replicate, smul_eq_mul, mul_one] at hs
  rw [hp, ← hs, blocks_onesComp]

/-- Any `{1, 2}`-composition `π ∈ binCompositions m` containing no `2` equals `onesComp m`. -/
theorem eq_onesComp_of_two_notMem {m : ℕ} {π : Composition m}
    (hπ : π ∈ binCompositions m) (h2 : 2 ∉ π.blocks) : π = onesComp m := by
  apply eq_onesComp_of_blocks_replicate
  rw [mem_binCompositions_iff] at hπ
  have h1 : ∀ b ∈ π.blocks, b = 1 := fun b hb ↦
    (hπ b hb).resolve_right fun hb2 ↦ h2 (hb2 ▸ hb)
  exact List.eq_replicate_iff.mpr ⟨rfl, h1⟩

/-- The `{1, 2}`-composition `1^(m - 2) 2` of `m` ending in a single `2`, for `2 ≤ m`. -/
def singleTwoEndComp {m : ℕ} (hm : 2 ≤ m) : Composition m :=
  mkComposition (List.replicate (m - 2) 1 ++ [2])
    (binList_pos (isBinList_append (isBinList_replicate_one _) isBinList_two)) (by simp; omega)

/-- Unfolding equation for `singleTwoEndComp`. -/
theorem singleTwoEndComp_def {m : ℕ} (hm : 2 ≤ m) :
    singleTwoEndComp hm = mkComposition (List.replicate (m - 2) 1 ++ [2])
      (fun _ h ↦ (List.mem_append.mp h).elim
        (fun hr ↦ (List.eq_of_mem_replicate hr).symm ▸ Nat.one_pos)
        (fun hs ↦ (List.mem_singleton.mp hs).symm ▸ Nat.zero_lt_two)) (by simp; omega) := by rfl

/-- The block list of `singleTwoEndComp hm` is `List.replicate (m - 2) 1 ++ [2]`. -/
@[simp] theorem blocks_singleTwoEndComp {m : ℕ} (hm : 2 ≤ m) :
    (singleTwoEndComp hm).blocks = List.replicate (m - 2) 1 ++ [2] := by rfl

/-- The composition `singleTwoEndComp hm` belongs to `binCompositions m`. -/
theorem singleTwoEndComp_mem_binCompositions {m : ℕ} (hm : 2 ≤ m) :
    singleTwoEndComp hm ∈ binCompositions m :=
  (mem_binCompositions_iff _).mpr (isBinList_append (isBinList_replicate_one _) isBinList_two)

/-- The composition `singleTwoEndComp hm` has zero water capacity. -/
@[simp] theorem cap_singleTwoEndComp {m : ℕ} (hm : 2 ≤ m) : cap (singleTwoEndComp hm) = 0 := by
  rw [cap_eq_listCap, blocks_singleTwoEndComp]
  exact listCap_eq_zero_of_count_two_le_one
    (isBinList_append (isBinList_replicate_one _) isBinList_two)
    (by simp [count_two_replicate_one])

/-! ### `{1, 2}`-block decompositions, injectivity, and capacity-insertion laws -/

/-- Every `{1, 2}`-list `l` is either an all-`1`s list `List.replicate l.length 1` with
`l.count 2 = 0`, or decomposes around its last `2` as `l' ++ [2] ++ List.replicate z 1` for a
`{1, 2}`-list `l'` satisfying `l'.count 2 + 1 = l.count 2`. -/
theorem binList_trailing_ones (l : List ℕ) (hl : ∀ b ∈ l, b = 1 ∨ b = 2) :
    (l = List.replicate l.length 1 ∧ l.count 2 = 0) ∨
      ∃ (l' : List ℕ) (z : ℕ), l = l' ++ [2] ++ List.replicate z 1 ∧
        (∀ b ∈ l', b = 1 ∨ b = 2) ∧ l'.count 2 + 1 = l.count 2 := by
  induction l using List.reverseRecOn with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | append_singleton p b ih =>
    have hp_bin : ∀ x ∈ p, x = 1 ∨ x = 2 := fun x hx ↦ hl x (List.mem_append_left _ hx)
    rcases hl b (List.mem_append_right _ (List.mem_singleton_self b)) with rfl | rfl
    · rcases ih hp_bin with ⟨hp1, hc0⟩ | ⟨l', z, rfl, hl', hc⟩
      · exact Or.inl ⟨by rw [List.length_append, List.length_singleton, List.replicate_succ',
          ← hp1], by simp [hc0]⟩
      · exact Or.inr ⟨l', z + 1, by rw [List.replicate_succ', ← List.append_assoc], hl',
          by simp [count_two_replicate_one] at hc ⊢⟩
    · exact Or.inr ⟨p, 0, by simp, hp_bin, by simp⟩

/-- Every `{1, 2}`-composition `π ∈ binCompositions n` either equals `onesComp n` or decomposes
around its last `2` as `π.blocks = l' ++ [2] ++ List.replicate z 1` for a `{1, 2}`-list `l'`
satisfying `l'.count 2 + 1 = π.blocks.count 2`. -/
theorem binCompositions_trailing_ones {n : ℕ} {π : Composition n} (hπ : π ∈ binCompositions n) :
    π = onesComp n ∨
      ∃ (l' : List ℕ) (z : ℕ), π.blocks = l' ++ [2] ++ List.replicate z 1 ∧
        (∀ b ∈ l', b = 1 ∨ b = 2) ∧ l'.count 2 + 1 = π.blocks.count 2 := by
  rcases binList_trailing_ones π.blocks ((mem_binCompositions_iff π).mp hπ) with
    ⟨hp1, _⟩ | hdecomp
  · exact Or.inl (eq_onesComp_of_blocks_replicate hp1)
  · exact Or.inr hdecomp

/-- Uniqueness of the decomposition around the rightmost `2` followed by trailing `1`s: if
`l₀ ++ [2] ++ List.replicate r 1 = l₀' ++ [2] ++ List.replicate r' 1`, then `l₀ = l₀'` and
`r = r'`. -/
theorem append_two_replicate_one_inj {l₀ l₀' : List ℕ} {r r' : ℕ}
    (h : l₀ ++ [2] ++ List.replicate r 1 = l₀' ++ [2] ++ List.replicate r' 1) :
    l₀ = l₀' ∧ r = r' := by
  induction r generalizing r' with
  | zero =>
    rcases r' with _ | r'
    · simp only [List.replicate_zero, List.append_nil] at h
      exact ⟨(List.append_inj_left' h rfl), rfl⟩
    · rw [List.replicate_zero, List.append_nil, List.replicate_succ', ← List.append_assoc] at h
      have hlast := List.append_inj_right' h rfl
      simp at hlast
  | succ r ih =>
    rcases r' with _ | r'
    · rw [List.replicate_zero, List.append_nil, List.replicate_succ', ← List.append_assoc] at h
      have hlast := List.append_inj_right' h rfl
      simp at hlast
    · rw [List.replicate_succ', List.replicate_succ', ← List.append_assoc,
        ← List.append_assoc] at h
      obtain ⟨hl, rfl⟩ := ih (List.append_inj_left' h rfl)
      exact ⟨hl, rfl⟩

/-- Every `{1, 2}`-composition `π ∈ binCompositions n` containing at least two `2`s decomposes
around its rightmost two `2`s as
`π.blocks = α ++ [2] ++ List.replicate x 1 ++ [2] ++ List.replicate y 1` for a `{1, 2}`-list
`α`. -/
theorem binCompositions_two_twos_decomp {n : ℕ} {π : Composition n}
    (hπ : π ∈ binCompositions n) (hc : 2 ≤ π.blocks.count 2) :
    ∃ (α : List ℕ) (x y : ℕ),
      π.blocks = α ++ [2] ++ List.replicate x 1 ++ [2] ++ List.replicate y 1 ∧
        (∀ b ∈ α, b = 1 ∨ b = 2) := by
  rcases binList_trailing_ones π.blocks ((mem_binCompositions_iff π).mp hπ) with
    ⟨_, hc0⟩ | ⟨l', y, hblk, hl', hc1⟩
  · omega
  · rcases binList_trailing_ones l' hl' with ⟨_, hc0'⟩ | ⟨α, x, rfl, hα, _⟩
    · omega
    · exact ⟨α, x, y, by simp [hblk, List.append_assoc], hα⟩

/-- Uniqueness of the decomposition around the rightmost two `2`s: if
`α₁ ++ [2] ++ List.replicate x₁ 1 ++ [2] ++ List.replicate y₁ 1 =`
`α₂ ++ [2] ++ List.replicate x₂ 1 ++ [2] ++ List.replicate y₂ 1`, then `α₁ = α₂`, `x₁ = x₂`, and
`y₁ = y₂`. -/
theorem binList_two_twos_inj {α₁ α₂ : List ℕ} {x₁ y₁ x₂ y₂ : ℕ}
    (heq : α₁ ++ [2] ++ List.replicate x₁ 1 ++ [2] ++ List.replicate y₁ 1 =
      α₂ ++ [2] ++ List.replicate x₂ 1 ++ [2] ++ List.replicate y₂ 1) :
    α₁ = α₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨hmid, rfl⟩ := append_two_replicate_one_inj heq
  obtain ⟨rfl, rfl⟩ := append_two_replicate_one_inj hmid
  exact ⟨rfl, rfl, rfl⟩

/-- Every `{1, 2}`-composition `π ∈ binCompositions n` containing at least two `2`s decomposes
between its first and last `2`s as
`π.blocks = List.replicate a 1 ++ [2] ++ α ++ [2] ++ List.replicate b 1` for a `{1, 2}`-list
`α`. -/
theorem binCompositions_outer_ones_two_mid_two {n : ℕ} {π : Composition n}
    (hπ : π ∈ binCompositions n) (hc : 2 ≤ π.blocks.count 2) :
    ∃ (a b : ℕ) (α : List ℕ),
      π.blocks = List.replicate a 1 ++ [2] ++ α ++ [2] ++ List.replicate b 1 ∧
        (∀ c ∈ α, c = 1 ∨ c = 2) := by
  rcases binList_trailing_ones π.blocks ((mem_binCompositions_iff π).mp hπ) with
    ⟨_, hc0⟩ | ⟨l', b, hblk, hl', hc1⟩
  · omega
  · have hl'_rev : ∀ c ∈ l'.reverse, c = 1 ∨ c = 2 := fun c hc ↦ hl' c (List.mem_reverse.mp hc)
    rcases binList_trailing_ones l'.reverse hl'_rev with
      ⟨_, hc0'⟩ | ⟨αr, a, hrev, hαr, _⟩
    · rw [List.count_reverse] at hc0'; omega
    · have hl'_eq : l' = List.replicate a 1 ++ [2] ++ αr.reverse := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_append, List.append_assoc] using this
      exact ⟨a, b, αr.reverse, by simp [hblk, hl'_eq, List.append_assoc],
        fun c hc ↦ hαr c (List.mem_reverse.mp hc)⟩

/-- Uniqueness of the outer-ones and inner-segment decomposition around the first and last `2`s:
equal lists of the form `1^a ++ [2] ++ α ++ [2] ++ 1^b` have equal `a`, `b`, and `α`. -/
theorem outer_ones_two_mid_two_inj {a₁ a₂ b₁ b₂ : ℕ} {α₁ α₂ : List ℕ}
    (h : List.replicate a₁ 1 ++ [2] ++ α₁ ++ [2] ++ List.replicate b₁ 1 =
      List.replicate a₂ 1 ++ [2] ++ α₂ ++ [2] ++ List.replicate b₂ 1) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ α₁ = α₂ := by
  have hre : List.replicate a₁ 1 ++ (2 :: (α₁ ++ [2] ++ List.replicate b₁ 1)) =
      List.replicate a₂ 1 ++ (2 :: (α₂ ++ [2] ++ List.replicate b₂ 1)) := by
    simpa [List.append_assoc] using h
  obtain ⟨rfl, htail⟩ := replicate_append_not_head_inj
    (fun _ hb ↦ by simp at hb; omega) (fun _ hb ↦ by simp at hb; omega) hre
  obtain ⟨rfl, rfl⟩ := append_two_replicate_one_inj (List.cons.inj htail).2
  exact ⟨rfl, rfl, rfl⟩

/-- The water capacity of a `{1, 2}`-composition written in the outer-ones decomposition
`1^a ++ [2] ++ α ++ [2] ++ 1^b` equals `α.count 1`. -/
theorem cap_outer_ones_two_mid_two {n : ℕ} {π : Composition n} {a b : ℕ} {α : List ℕ}
    (hα : ∀ c ∈ α, c = 1 ∨ c = 2)
    (hblk : π.blocks = List.replicate a 1 ++ [2] ++ α ++ [2] ++ List.replicate b 1) :
    cap π = α.count 1 := by
  rw [cap_eq_listCap, hblk, listCap_two_mid_two hα]

/-- Inserting a `1` immediately before the last `2` in a `{1, 2}`-list with at least two `2`s
increases `listCap` by `1`. -/
theorem cap_insert_one_before_last_two {α : List ℕ} (hα : ∀ b ∈ α, b = 1 ∨ b = 2) (x y : ℕ) :
    listCap (α ++ [2] ++ List.replicate (x + 1) 1 ++ [2] ++ List.replicate y 1) =
      listCap (α ++ [2] ++ List.replicate x 1 ++ [2] ++ List.replicate y 1) + 1 := by
  have hleft := isBinList_append (isBinList_append hα isBinList_two) (isBinList_replicate_one x)
  rw [listCap_append_replicate_one
      (isBinList_append (isBinList_append (isBinList_append hα isBinList_two)
        (isBinList_replicate_one (x + 1))) isBinList_two) y,
    listCap_append_replicate_one (isBinList_append hleft isBinList_two) y,
    List.replicate_succ', ← List.append_assoc (α ++ [2]) (List.replicate x 1) [1],
    List.append_assoc (α ++ [2] ++ List.replicate x 1) [1] [2],
    show ([1] : List ℕ) ++ [2] = [1, 2] from rfl,
    listCap_append_one_two hleft (by simp)]

/-- Duplicating the last `2` in a `{1, 2}`-list leaves `listCap` unchanged. -/
theorem cap_insert_two_after_last_two {α : List ℕ} (hα : ∀ b ∈ α, b = 1 ∨ b = 2) (y : ℕ) :
    listCap (α ++ [2, 2] ++ List.replicate y 1) = listCap (α ++ [2] ++ List.replicate y 1) := by
  rw [listCap_append_replicate_one (isBinList_append hα isBinList_two_two) y,
    listCap_append_replicate_one (isBinList_append hα isBinList_two) y,
    listCap_append_two_two hα]

/-! ### Low-two-count enumeration and complementary capacity weight -/

/-- For `1 ≤ m`, there are exactly `m` `{1, 2}`-compositions of `m` with at most one `2`. -/
theorem card_binCompositions_count_two_le_one {m : ℕ} (hm : 1 ≤ m) :
    ((binCompositions m).filter fun π ↦ π.blocks.count 2 ≤ 1).card = m := by
  have hpart : ((binCompositions m).filter fun π ↦ π.blocks.count 2 ≤ 1) =
      {onesComp m} ∪ ((binCompositions m).filter fun π ↦ π.blocks.count 2 = 1) := by
    ext π
    simp only [Finset.mem_filter, mem_binCompositions_iff, Finset.mem_union, Finset.mem_singleton]
    refine ⟨fun ⟨hbin, hc⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases binList_trailing_ones π.blocks hbin with ⟨hp1, _⟩ | ⟨_, _, hblk, _, _⟩
      · exact Or.inl (eq_onesComp_of_blocks_replicate hp1)
      · have hpos : 0 < π.blocks.count 2 := List.count_pos_iff.mpr (by rw [hblk]; simp)
        exact Or.inr ⟨hbin, by omega⟩
    · rcases h with rfl | ⟨hbin, hc1⟩
      · refine ⟨(mem_binCompositions_iff _).mp (onesComp_mem_binCompositions m), ?_⟩
        rw [blocks_onesComp, count_two_replicate_one]; decide
      · exact ⟨hbin, by omega⟩
  have hdisj : Disjoint ({onesComp m} : Finset (Composition m))
      ((binCompositions m).filter fun π ↦ π.blocks.count 2 = 1) :=
    Finset.disjoint_singleton_left.mpr fun hmem ↦ by
      have hc := (Finset.mem_filter.mp hmem).2
      rw [blocks_onesComp, count_two_replicate_one] at hc
      omega
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hcard1 : ((binCompositions m).filter fun π ↦ π.blocks.count 2 = 1).card = m - 1 := by
    rw [← Finset.card_range (m - 1)]
    symm
    refine Finset.card_bij (fun i hi ↦
      mkComposition (List.replicate i 1 ++ [2] ++ List.replicate (m - 2 - i) 1)
        (binList_pos (isBinList_append
          (isBinList_append (isBinList_replicate_one i) isBinList_two)
          (isBinList_replicate_one (m - 2 - i))))
        (by rw [Finset.mem_range] at hi; simp; omega)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, mem_binCompositions_iff, blocks_mkComposition]
      exact ⟨isBinList_append (isBinList_append (isBinList_replicate_one i) isBinList_two)
        (isBinList_replicate_one (m - 2 - i)), by simp [count_two_replicate_one]⟩
    · intro i₁ _ i₂ _ heq
      have hblk := congrArg Composition.blocks heq
      simp only [blocks_mkComposition, List.append_assoc] at hblk
      exact (replicate_append_not_head_inj (fun _ h ↦ by simp at h; omega)
        (fun _ h ↦ by simp at h; omega) hblk).1
    · intro π hπ
      simp only [Finset.mem_filter] at hπ
      rcases binCompositions_trailing_ones hπ.1 with rfl | ⟨l', z, hblk, hl', hc1⟩
      · have hc := hπ.2; rw [blocks_onesComp, count_two_replicate_one] at hc; omega
      · have hlc0 : l'.count 2 = 0 := by omega
        rcases binList_trailing_ones l' hl' with ⟨hl'1, _⟩ | ⟨_, _, _, _, hc'⟩
        · have hs := congrArg List.sum hblk
          rw [hl'1, π.blocks_sum] at hs
          simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
            List.sum_singleton] at hs
          refine ⟨l'.length, Finset.mem_range.mpr (by omega), Composition.ext ?_⟩
          rw [blocks_mkComposition, hblk, show m - 2 - l'.length = z by omega]
          rw [← hl'1]
        · omega
  rw [hcard1]; omega

/-- For `1 ≤ m`, the capacity weight of `{1, 2}`-compositions of `m` with at least two `2`s
equals `capDistPoly R m - m`. -/
theorem capWeight_filter_count_two_ge_two (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    capWeight R ((binCompositions m).filter fun ρ ↦ 2 ≤ ρ.blocks.count 2) =
      capDistPoly R m - (m : Polynomial R) := by
  let S_le : Finset (Composition m) := (binCompositions m).filter fun ρ ↦ ρ.blocks.count 2 ≤ 1
  let S_ge : Finset (Composition m) := (binCompositions m).filter fun ρ ↦ 2 ≤ ρ.blocks.count 2
  have hunion : binCompositions m = S_le ∪ S_ge := by
    ext ρ; simp only [S_le, S_ge, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ (le_or_gt (ρ.blocks.count 2) 1).elim (fun hle ↦ Or.inl ⟨h, hle⟩)
      (fun hgt ↦ Or.inr ⟨h, by omega⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint S_le S_ge := Finset.disjoint_left.mpr fun ρ h1 h2 ↦ by
    simp only [S_le, S_ge, Finset.mem_filter] at h1 h2; omega
  have hwt_le : capWeight R S_le = (m : Polynomial R) := by
    rw [capWeight_def, show ∑ ρ ∈ S_le, (Polynomial.X : Polynomial R) ^ cap ρ =
        ∑ _ρ ∈ S_le, (1 : Polynomial R) from Finset.sum_congr rfl fun ρ hρ ↦ by
          simp only [S_le, Finset.mem_filter, mem_binCompositions_iff] at hρ
          rw [cap_eq_listCap, listCap_eq_zero_of_count_two_le_one hρ.1 hρ.2, pow_zero],
      Finset.sum_const, nsmul_one, card_binCompositions_count_two_le_one hm]
  have h := capWeight_union_disjoint R hdisj
  rw [← hunion, capWeight_binCompositions, hwt_le] at h
  exact eq_sub_of_add_eq' h.symm

end Papers.arxiv_2501_09931
