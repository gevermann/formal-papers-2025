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

public import Papers.arxiv_2501_09931.CapacityRecurrences

/-!
# Inclusion-Exclusion Proof of the Fourth-Order Capacity Recurrence

Combinatorial inclusion-exclusion proof of the fourth-order homogeneous recurrence for the
capacity distribution polynomial $b_n(y) = \sum_{\pi \in \mathcal{B}_n} y^{\mathrm{cap}(\pi)}$,
following Section 2.4 of Mark Shattuck, *Further Results for the Capacity Statistic Distribution on
Compositions of 1's and 2's* (`arXiv:2501.09931v1`), formalized under standard Lean axioms.

## Main declarations

* `binCompU`, `binCompV`, `binCompW`, `binCompX`: inclusion-exclusion subsets
  $U, V, W \subseteq \mathcal{B}_n$ covering $\mathcal{B}_n \setminus \{1^{n-2}2\}$ and the
  auxiliary subset $X \subseteq \mathcal{B}_n$ of `{1, 2}`-compositions ending in `2, 1`.
* `disjoint_binCompV_binCompW`, `capDistPoly_sub_one_eq_incexcl`: disjointness
  $V \cap W = \varnothing$ and $b_n(y) - 1 = |U| + |V| + |W| - |U \cap V| - |U \cap W|$.
* `capWeight_binCompU`, `capWeight_binCompV`, `capWeight_binCompX`, `capWeight_binCompW`,
  `capWeight_binCompU_inter_binCompV`, `capWeight_binCompU_inter_binCompW`: exact polynomial
  weight formulas for $U$, $V$, $X$, $W$, $U \cap V$, and $U \cap W$ (`4 ≤ n`).
* `capDistPoly_rec_four_of_incexcl`: combinatorial derivation of the fourth-order homogeneous
  recurrence $b_n(y) = (2 + y) b_{n-1}(y) - 2 y b_{n-2}(y) - (2 - y) b_{n-3}(y) + b_{n-4}(y)$
  from `capDistPoly_sub_one_eq_incexcl` and the six subset weight identities.

## Source correspondence

* Section 2.4 (`main.tex`, lines 358–379): `binCompU`, `binCompV`, `binCompW`, `binCompX`,
  `disjoint_binCompV_binCompW`, `capDistPoly_sub_one_eq_incexcl`, `capWeight_binCompU`,
  `capWeight_binCompV`, `capWeight_binCompX`, `capWeight_binCompW`,
  `capWeight_binCompU_inter_binCompV`, `capWeight_binCompU_inter_binCompW`,
  `capDistPoly_rec_four_of_incexcl`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

/-! ### Internal `{1, 2}`-list and cast helpers -/

private lemma binList_pos {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2) : ∀ b ∈ l, 0 < b :=
  fun b hb ↦ by rcases hl b hb with rfl | rfl <;> omega

private lemma isBinList_append {l₁ l₂ : List ℕ}
    (h₁ : ∀ b ∈ l₁, b = 1 ∨ b = 2) (h₂ : ∀ b ∈ l₂, b = 1 ∨ b = 2) :
    ∀ b ∈ l₁ ++ l₂, b = 1 ∨ b = 2 :=
  fun b hb ↦ (List.mem_append.mp hb).elim (h₁ b) (h₂ b)

private lemma isBinList_replicate_one (m : ℕ) : ∀ b ∈ List.replicate m 1, b = 1 ∨ b = 2 :=
  fun _ hb ↦ Or.inl (List.eq_of_mem_replicate hb)

private lemma isBinList_one : ∀ b ∈ ([1] : List ℕ), b = 1 ∨ b = 2 := by decide

private lemma isBinList_two : ∀ b ∈ ([2] : List ℕ), b = 1 ∨ b = 2 := by decide

private lemma isBinList_two_two : ∀ b ∈ ([2, 2] : List ℕ), b = 1 ∨ b = 2 := by decide

private lemma count_two_replicate_one (z : ℕ) : (List.replicate z 1).count 2 = 0 := by
  simp [List.count_replicate]

private lemma mem_of_mem_dropWhile_aux {p : ℕ → Bool} :
    ∀ {l : List ℕ} {b : ℕ}, b ∈ l.dropWhile p → b ∈ l
  | [], _, hb => by simp at hb
  | a :: t, b, hb => by
    rw [List.dropWhile_cons] at hb; split_ifs at hb
    · exact List.mem_cons_of_mem a (mem_of_mem_dropWhile_aux hb)
    · exact hb

private lemma isBinList_rem_two_twos {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2) :
    ∀ b ∈ (l.reverse.dropWhile (· == 1)).tail.tail.reverse, b = 1 ∨ b = 2 := fun b hb ↦
  hl b (List.mem_reverse.mp (mem_of_mem_dropWhile_aux
    (List.mem_of_mem_tail (List.mem_of_mem_tail (List.mem_reverse.mp hb)))))

private lemma isBinList_rem_trailing {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2) :
    ∀ b ∈ (l.reverse.dropWhile (· == 1)).tail.reverse, b = 1 ∨ b = 2 := fun b hb ↦
  hl b (List.mem_reverse.mp (mem_of_mem_dropWhile_aux
    (List.mem_of_mem_tail (List.mem_reverse.mp hb))))

private lemma takeWhile_reverse_trailing (l' : List ℕ) (z : ℕ) :
    ((l' ++ [2] ++ List.replicate z 1).reverse.takeWhile (· == 1)).length = z := by
  have hrev : (l' ++ [2] ++ List.replicate z 1).reverse =
      List.replicate z 1 ++ (2 :: l'.reverse) := by simp [List.reverse_append, List.append_assoc]
  rw [hrev, List.takeWhile_append_of_pos (fun _ hb ↦ by rw [List.eq_of_mem_replicate hb]; rfl)]
  simp

private lemma dropWhile_tail_reverse_trailing (l' : List ℕ) (z : ℕ) :
    ((l' ++ [2] ++ List.replicate z 1).reverse.dropWhile (· == 1)).tail.reverse = l' := by
  have hrev : (l' ++ [2] ++ List.replicate z 1).reverse =
      List.replicate z 1 ++ (2 :: l'.reverse) := by simp [List.reverse_append, List.append_assoc]
  rw [hrev, List.dropWhile_append_of_pos (fun _ hb ↦ by rw [List.eq_of_mem_replicate hb]; rfl)]
  simp

private lemma dropWhile_reverse_two_twos (α : List ℕ) (x y : ℕ) :
    (α ++ [2] ++ List.replicate x 1 ++ [2] ++ List.replicate y 1).reverse.dropWhile (· == 1) =
      2 :: (List.replicate x 1 ++ 2 :: α.reverse) := by
  have hrev : (α ++ [2] ++ List.replicate x 1 ++ [2] ++ List.replicate y 1).reverse =
      List.replicate y 1 ++ (2 :: (List.replicate x 1 ++ 2 :: α.reverse)) := by
    simp [List.reverse_append, List.append_assoc]
  rw [hrev, List.dropWhile_append_of_pos (fun _ hb ↦ by rw [List.eq_of_mem_replicate hb]; rfl)]
  simp

private lemma dropWhile_tail_tail_reverse_two_twos (α : List ℕ) (x y : ℕ) :
    ((α ++ [2] ++ List.replicate (x + 1) 1 ++ [2] ++ List.replicate y 1).reverse.dropWhile
      (· == 1)).tail.tail.reverse = α ++ [2] ++ List.replicate x 1 := by
  rw [dropWhile_reverse_two_twos, List.replicate_succ, List.cons_append, List.tail_cons,
    List.tail_cons]
  simp [List.reverse_append, List.append_assoc]

private lemma natCast_sub_poly (R : Type*) [CommRing R] {a b : ℕ} (h : b ≤ a) :
    ((a - b : ℕ) : Polynomial R) = (a : Polynomial R) - (b : Polynomial R) := by
  apply eq_sub_of_add_eq
  rw [← Nat.cast_add, Nat.sub_add_cancel h]

private lemma not_suffix_one_append_two {l β : List ℕ} (h : l ++ [1] = β ++ [2]) : False := by
  have hlast := congrArg List.getLast? h
  rw [List.getLast?_append_of_ne_nil _ (by simp),
    List.getLast?_append_of_ne_nil _ (by simp)] at hlast
  simp at hlast

/-! ### Inclusion-exclusion subsets $U, V, W, X \subseteq \mathcal{B}_n$ -/

/-- Subset $U \subseteq \mathcal{B}_n$ of `{1, 2}`-compositions ending in `1`. -/
def binCompU (n : ℕ) : Finset (Composition n) :=
  (binCompositions n).filter fun π ↦ [1] <:+ π.blocks

/-- Unfolding equation for `binCompU`. -/
theorem binCompU_def (n : ℕ) :
    binCompU n = (binCompositions n).filter fun π ↦ [1] <:+ π.blocks := by rfl

/-- Membership characterization for `binCompU n`. -/
@[simp, grind =] theorem mem_binCompU_iff {n : ℕ} (π : Composition n) :
    π ∈ binCompU n ↔ π ∈ binCompositions n ∧ [1] <:+ π.blocks := by
  rw [binCompU_def, Finset.mem_filter]

/-- Subset $V \subseteq \mathcal{B}_n$ of `{1, 2}`-compositions containing at least two `2`s with
at least one `1` occurring between the rightmost two `2`s. -/
def binCompV (n : ℕ) : Finset (Composition n) :=
  (binCompositions n).filter fun π ↦
    2 ≤ π.blocks.count 2 ∧ ¬ [2, 2] <+: π.blocks.reverse.dropWhile (· == 1)

/-- Unfolding equation for `binCompV`. -/
theorem binCompV_def (n : ℕ) :
    binCompV n = (binCompositions n).filter fun π ↦
      2 ≤ π.blocks.count 2 ∧ ¬ [2, 2] <+: π.blocks.reverse.dropWhile (· == 1) := by rfl

/-- Structural characterization of `binCompV n`: `π ∈ binCompV n` if and only if `π` belongs to
`binCompositions n` and decomposes as `α ++ [2] ++ 1^x ++ [2] ++ 1^y` with `1 ≤ x`. -/
@[simp, grind =] theorem mem_binCompV_iff {n : ℕ} (π : Composition n) :
    π ∈ binCompV n ↔ π ∈ binCompositions n ∧
      ∃ α x y, 1 ≤ x ∧
        π.blocks = α ++ [2] ++ List.replicate x 1 ++ [2] ++ List.replicate y 1 := by
  rw [binCompV_def, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨hbin, hc2, hnp⟩
    obtain ⟨α, x, y, hblk, _⟩ := binCompositions_two_twos_decomp hbin hc2
    refine ⟨hbin, α, x, y, ?_, hblk⟩
    rcases x with _ | x'
    · exfalso; apply hnp; rw [hblk, dropWhile_reverse_two_twos]; simp
    · omega
  · rintro ⟨hbin, α, x, y, hx, hblk⟩
    obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le' hx
    refine ⟨hbin, by rw [hblk]; simp [List.count_append, count_two_replicate_one], ?_⟩
    rw [hblk, dropWhile_reverse_two_twos, List.replicate_succ, List.cons_append]; simp

/-- Subset $W \subseteq \mathcal{B}_n$ of `{1, 2}`-compositions containing at least two `2`s whose
rightmost two `2`s are adjacent. -/
def binCompW (n : ℕ) : Finset (Composition n) :=
  (binCompositions n).filter fun π ↦
    2 ≤ π.blocks.count 2 ∧ [2, 2] <+: π.blocks.reverse.dropWhile (· == 1)

/-- Unfolding equation for `binCompW`. -/
theorem binCompW_def (n : ℕ) :
    binCompW n = (binCompositions n).filter fun π ↦
      2 ≤ π.blocks.count 2 ∧ [2, 2] <+: π.blocks.reverse.dropWhile (· == 1) := by rfl

/-- Structural characterization of `binCompW n`: `π ∈ binCompW n` if and only if `π` belongs to
`binCompositions n` and decomposes as `α ++ [2, 2] ++ 1^y`. -/
@[simp, grind =] theorem mem_binCompW_iff {n : ℕ} (π : Composition n) :
    π ∈ binCompW n ↔ π ∈ binCompositions n ∧
      ∃ α y, π.blocks = α ++ [2, 2] ++ List.replicate y 1 := by
  rw [binCompW_def, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨hbin, hc2, hp⟩
    obtain ⟨α, x, y, hblk, _⟩ := binCompositions_two_twos_decomp hbin hc2
    refine ⟨hbin, α, y, ?_⟩
    rcases x with _ | x'
    · simpa [List.append_assoc] using hblk
    · exfalso; rw [hblk, dropWhile_reverse_two_twos, List.replicate_succ, List.cons_append] at hp
      simp at hp
  · rintro ⟨hbin, α, y, hblk⟩
    have hblk0 : π.blocks = α ++ [2] ++ List.replicate 0 1 ++ [2] ++ List.replicate y 1 := by
      simpa [List.append_assoc] using hblk
    exact ⟨hbin, by rw [hblk0]; simp [List.count_append, count_two_replicate_one],
      by rw [hblk0, dropWhile_reverse_two_twos]; simp⟩

/-- Auxiliary subset $X \subseteq \mathcal{B}_n$ of `{1, 2}`-compositions ending in `2, 1`. -/
def binCompX (n : ℕ) : Finset (Composition n) :=
  (binCompositions n).filter fun π ↦ [2, 1] <:+ π.blocks

/-- Unfolding equation for `binCompX`. -/
theorem binCompX_def (n : ℕ) :
    binCompX n = (binCompositions n).filter fun π ↦ [2, 1] <:+ π.blocks := by rfl

/-- Membership characterization for `binCompX n`. -/
@[simp, grind =] theorem mem_binCompX_iff {n : ℕ} (π : Composition n) :
    π ∈ binCompX n ↔ π ∈ binCompositions n ∧ [2, 1] <:+ π.blocks := by
  rw [binCompX_def, Finset.mem_filter]

/-- The subsets $V$ and $W$ of $\mathcal{B}_n$ are disjoint. -/
theorem disjoint_binCompV_binCompW (n : ℕ) : Disjoint (binCompV n) (binCompW n) :=
  Finset.disjoint_left.mpr fun _ hV hW ↦
    (Finset.mem_filter.mp (binCompV_def n ▸ hV)).2.2
      (Finset.mem_filter.mp (binCompW_def n ▸ hW)).2.2

/-- Inclusion-exclusion decomposition for $b_n(y) - 1$: for `4 ≤ n`,
$b_n(y) - 1 = |U| + |V| + |W| - |U \cap V| - |U \cap W|$. -/
theorem capDistPoly_sub_one_eq_incexcl (R : Type*) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    capDistPoly R n - 1 =
      capWeight R (binCompU n) + capWeight R (binCompV n) + capWeight R (binCompW n) -
        capWeight R (binCompU n ∩ binCompV n) - capWeight R (binCompU n ∩ binCompW n) := by
  let π₀ : Composition n := singleTwoEndComp (by omega)
  have hπ₀_mem : π₀ ∈ binCompositions n := singleTwoEndComp_mem_binCompositions (by omega)
  have hcover : binCompositions n \ {π₀} = binCompU n ∪ (binCompV n ∪ binCompW n) := by
    ext π
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨hbin, hne⟩
      rcases binList_trailing_ones π.blocks ((mem_binCompositions_iff π).mp hbin) with
        ⟨hp1, _⟩ | ⟨l', z, hblk, hl', _⟩
      · left; rw [mem_binCompU_iff]; refine ⟨hbin, ?_⟩
        have hs := congrArg List.sum hp1; rw [π.blocks_sum] at hs; simp at hs
        rw [hp1, show π.blocks.length = (π.blocks.length - 1) + 1 by omega, List.replicate_succ']
        exact ⟨List.replicate (π.blocks.length - 1) 1, rfl⟩
      · rcases z with _ | z'
        · simp only [List.replicate_zero, List.append_nil] at hblk
          rcases binList_trailing_ones l' hl' with ⟨hl'1, _⟩ | ⟨α, x, hl'2, _, _⟩
          · exfalso; apply hne; apply Composition.ext
            have hs := congrArg List.sum hblk; rw [hl'1, π.blocks_sum] at hs; simp at hs
            rw [hblk, hl'1, show l'.length = n - 2 by omega, blocks_singleTwoEndComp]
          · right; rcases x with _ | x'
            · exact Or.inr ((mem_binCompW_iff π).mpr
                ⟨hbin, α, 0, by simp [hblk, hl'2, List.append_assoc]⟩)
            · exact Or.inl ((mem_binCompV_iff π).mpr
                ⟨hbin, α, x' + 1, 0, by omega, by simp [hblk, hl'2, List.append_assoc]⟩)
        · left; rw [mem_binCompU_iff]; refine ⟨hbin, ?_⟩
          rw [hblk, List.replicate_succ', ← List.append_assoc]
          exact ⟨l' ++ [2] ++ List.replicate z' 1, rfl⟩
    · rintro (hU | hV | hW)
      · rw [mem_binCompU_iff] at hU
        refine ⟨hU.1, fun h ↦ ?_⟩; subst h; obtain ⟨_, hl'⟩ := hU.2
        rw [blocks_singleTwoEndComp] at hl'; exact not_suffix_one_append_two hl'
      · rw [mem_binCompV_iff] at hV
        refine ⟨hV.1, fun h ↦ ?_⟩; subst h; obtain ⟨_, _, _, _, hblk⟩ := hV.2
        have hc := congrArg (List.count 2) hblk
        simp [π₀, blocks_singleTwoEndComp, count_two_replicate_one] at hc
      · rw [mem_binCompW_iff] at hW
        refine ⟨hW.1, fun h ↦ ?_⟩; subst h; obtain ⟨_, _, hblk⟩ := hW.2
        have hc := congrArg (List.count 2) hblk
        simp [π₀, blocks_singleTwoEndComp, count_two_replicate_one] at hc
  have h1 := capWeight_sdiff_singleton R hπ₀_mem
  rw [capWeight_binCompositions, cap_singleTwoEndComp, pow_zero] at h1
  rw [← h1, hcover, capWeight_union R (binCompU n) (binCompV n ∪ binCompW n),
    capWeight_union_disjoint R (disjoint_binCompV_binCompW n), Finset.inter_union_distrib_left,
    capWeight_union_disjoint R]
  · ring
  · exact (disjoint_binCompV_binCompW n).mono Finset.inter_subset_right Finset.inter_subset_right

/-! ### Factored bijection and block-extraction helpers -/

private lemma capWeight_eq_append_one (R : Type*) [CommSemiring R] {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Composition (n - 1))) (T : Finset (Composition n))
    (hS : ∀ ρ ∈ S, ρ ∈ binCompositions (n - 1))
    (hT : ∀ π ∈ T, π ∈ binCompositions n ∧ [1] <:+ π.blocks)
    (hST : ∀ ρ ∈ S, ∀ π : Composition n, π.blocks = ρ.blocks ++ [1] → π ∈ T)
    (hTS : ∀ π ∈ T, ∀ ρ : Composition (n - 1), π.blocks = ρ.blocks ++ [1] → ρ ∈ S) :
    capWeight R T = capWeight R S := by
  rw [capWeight_def, capWeight_def]; symm
  refine Finset.sum_bij
    (fun (ρ : Composition (n - 1)) hρ ↦ mkComposition (ρ.blocks ++ [1])
      (binList_pos (isBinList_append ((mem_binCompositions_iff ρ).mp (hS ρ hρ)) isBinList_one))
      (by have := ρ.blocks_sum; simp; omega)) ?_ ?_ ?_ ?_
  · intro ρ hρ; exact hST ρ hρ _ (blocks_mkComposition _ _ _)
  · intro ρ₁ _ ρ₂ _ heq
    exact Composition.ext (List.append_inj_left' (congrArg Composition.blocks heq) rfl)
  · intro π hπ
    obtain ⟨hbin, l, hl⟩ := hT π hπ
    have hl_bin : ∀ b ∈ l, b = 1 ∨ b = 2 := fun b hb ↦
      (mem_binCompositions_iff π).mp hbin b (hl ▸ List.mem_append_left _ hb)
    have hs := π.blocks_sum; rw [← hl] at hs; simp at hs
    let ρ : Composition (n - 1) := mkComposition l (binList_pos hl_bin) (by omega)
    exact ⟨ρ, hTS π hπ ρ (by simp [ρ, hl]), Composition.ext (by simp [ρ, hl])⟩
  · intro ρ hρ
    rw [cap_eq_listCap, cap_eq_listCap, blocks_mkComposition,
      listCap_append_one ((mem_binCompositions_iff ρ).mp (hS ρ hρ))]

private lemma trailing_ones_pos_of_mem_endOne {m : ℕ} {ρ : Composition m}
    (hE : ρ ∈ binCompEndOne m) (hne : ρ ≠ onesComp m) :
    ∃ (α : List ℕ) (z : ℕ),
      ρ.blocks = α ++ [2] ++ List.replicate z 1 ∧ (∀ b ∈ α, b = 1 ∨ b = 2) ∧ 1 ≤ z ∧
        (ρ.blocks.reverse.takeWhile (· == 1)).length = z ∧
        (ρ.blocks.reverse.dropWhile (· == 1)).tail.reverse = α := by
  obtain ⟨hbin, _, hl1⟩ := (mem_binCompEndOne_iff ρ).mp hE
  rcases binCompositions_trailing_ones hbin with rfl | ⟨α, z, hblk, hα, _⟩
  · exact absurd rfl hne
  · have hz : 1 ≤ z := by
      rcases z with _ | _
      · exfalso; simp only [List.replicate_zero, List.append_nil] at hblk
        exact not_suffix_one_append_two (hl1.trans hblk)
      · omega
    exact ⟨α, z, hblk, hα, hz, by rw [hblk, takeWhile_reverse_trailing],
      by rw [hblk, dropWhile_tail_reverse_trailing]⟩

private lemma two_twos_of_mem_binCompV {m : ℕ} {π : Composition m} (hπ : π ∈ binCompV m) :
    ∃ (α : List ℕ) (x' y₀ : ℕ),
      π.blocks = α ++ [2] ++ List.replicate (x' + 1) 1 ++ [2] ++ List.replicate y₀ 1 ∧
        (∀ b ∈ α, b = 1 ∨ b = 2) ∧
        (π.blocks.reverse.takeWhile (· == 1)).length = y₀ ∧
        (π.blocks.reverse.dropWhile (· == 1)).tail.tail.reverse =
          α ++ [2] ++ List.replicate x' 1 := by
  obtain ⟨hbin, α, x, y₀, hx, hblk⟩ := (mem_binCompV_iff π).mp hπ
  obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le' hx
  have hα : ∀ b ∈ α, b = 1 ∨ b = 2 := fun b hb ↦
    (mem_binCompositions_iff π).mp hbin b (by rw [hblk]; simp [hb])
  exact ⟨α, x', y₀, hblk, hα, by rw [hblk]; exact takeWhile_reverse_trailing _ y₀,
    by rw [hblk]; exact dropWhile_tail_tail_reverse_two_twos α x' y₀⟩

/-! ### Capacity weights of $U, V, X, W, U \cap V$, and $U \cap W$ -/

/-- Capacity weight of $U$: $|U| = b_{n-1}(y)$ for `4 ≤ n`. -/
theorem capWeight_binCompU (R : Type*) [CommSemiring R] {n : ℕ} (hn : 4 ≤ n) :
    capWeight R (binCompU n) = capDistPoly R (n - 1) := by
  have hU : binCompU n = binCompEndOne n := by
    ext π; rw [mem_binCompU_iff, mem_binCompEndOne_iff]
  rw [hU, capWeight_binCompEndOne R (by omega)]

private lemma capWeight_binCompV_aux (R : Type*) [CommRing R] {m : ℕ} (hm : 2 ≤ m) :
    capWeight R (binCompV m) = Polynomial.X *
      capWeight R ((binCompositions (m - 1)).filter fun ρ ↦ 2 ≤ ρ.blocks.count 2) := by
  rw [capWeight_def, capWeight_def, Finset.mul_sum]
  refine Finset.sum_bij
    (fun (π : Composition m) hπ ↦ by
      let y := (π.blocks.reverse.takeWhile (· == 1)).length
      let rem := (π.blocks.reverse.dropWhile (· == 1)).tail.tail.reverse
      exact mkComposition (rem ++ [2] ++ List.replicate y 1)
        (binList_pos (isBinList_append
          (isBinList_append
            (isBinList_rem_two_twos
              ((mem_binCompositions_iff π).mp ((mem_binCompV_iff π).mp hπ).1))
            isBinList_two)
          (isBinList_replicate_one y)))
        (by
          obtain ⟨α, x', y₀, hblk, _, hy, hrem⟩ := two_twos_of_mem_binCompV hπ
          have hs := π.blocks_sum; rw [hblk] at hs
          dsimp only [y, rem]; rw [hy, hrem]
          simp only [List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
            smul_eq_mul, mul_one] at hs ⊢; omega)) ?_ ?_ ?_ ?_
  · intro π hπ
    obtain ⟨_, _, _, _, _, hy, hrem⟩ := two_twos_of_mem_binCompV hπ
    simp only [Finset.mem_filter, mem_binCompositions_iff, blocks_mkComposition]
    refine ⟨isBinList_append
      (isBinList_append (isBinList_rem_two_twos
        ((mem_binCompositions_iff π).mp ((mem_binCompV_iff π).mp hπ).1)) isBinList_two)
      (isBinList_replicate_one _), ?_⟩
    rw [hy, hrem]; simp [List.count_append, count_two_replicate_one]
  · intro π₁ hπ₁ π₂ hπ₂ heq
    obtain ⟨_, _, _, hb₁, _, hy₁, hr₁⟩ := two_twos_of_mem_binCompV hπ₁
    obtain ⟨_, _, _, hb₂, _, hy₂, hr₂⟩ := two_twos_of_mem_binCompV hπ₂
    have hblk := congrArg Composition.blocks heq
    simp only [blocks_mkComposition, hy₁, hr₁, hy₂, hr₂] at hblk
    obtain ⟨rfl, rfl, rfl⟩ := binList_two_twos_inj hblk
    exact Composition.ext (hb₁.trans hb₂.symm)
  · intro ρ hρ
    simp only [Finset.mem_filter] at hρ
    obtain ⟨α, x', y₀, hblk, hα⟩ := binCompositions_two_twos_decomp hρ.1 hρ.2
    let l := α ++ [2] ++ List.replicate (x' + 1) 1 ++ [2] ++ List.replicate y₀ 1
    have hl_bin := isBinList_append
      (isBinList_append
        (isBinList_append (isBinList_append hα isBinList_two) (isBinList_replicate_one (x' + 1)))
        isBinList_two)
      (isBinList_replicate_one y₀)
    have hs := ρ.blocks_sum; rw [hblk] at hs
    simp only [List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul,
      mul_one] at hs
    refine ⟨mkComposition l (binList_pos hl_bin)
      (by simp only [l, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
        smul_eq_mul, mul_one]; omega), ?_, ?_⟩
    · exact (mem_binCompV_iff _).mpr ⟨(mem_binCompositions_iff _).mpr hl_bin, α, x' + 1, y₀,
        by omega, rfl⟩
    · apply Composition.ext
      simp only [blocks_mkComposition, l, takeWhile_reverse_trailing,
        dropWhile_tail_tail_reverse_two_twos, ← hblk]
  · intro π hπ
    obtain ⟨α, x', y₀, hblk, hα, hy, hrem⟩ := two_twos_of_mem_binCompV hπ
    rw [cap_eq_listCap, cap_eq_listCap, blocks_mkComposition, hy, hrem, hblk,
      cap_insert_one_before_last_two hα x' y₀, pow_succ']

/-- Capacity weight of $V$: $|V| = y (b_{n-1}(y) - n + 1)$ for `4 ≤ n`. -/
theorem capWeight_binCompV (R : Type*) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    capWeight R (binCompV n) =
      Polynomial.X * (capDistPoly R (n - 1) - (n : Polynomial R) + 1) := by
  rw [capWeight_binCompV_aux R (by omega),
    capWeight_filter_count_two_ge_two R (m := n - 1) (by omega),
    natCast_sub_poly R (show 1 ≤ n by omega)]
  simp only [Nat.cast_one]; ring

/-- Capacity weight of $X$: $|X| = y b_{n-2}(y) + (1 - y) b_{n-3}(y) - b_{n-4}(y) + 1 - y$ for
`4 ≤ n`. -/
theorem capWeight_binCompX (R : Type*) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    capWeight R (binCompX n) =
      Polynomial.X * capDistPoly R (n - 2) + (1 - Polynomial.X) * capDistPoly R (n - 3) -
        capDistPoly R (n - 4) + 1 - Polynomial.X := by
  have hbij : capWeight R (binCompX n) = capWeight R (binCompEndTwo (n - 1)) := by
    refine capWeight_eq_append_one R (by omega) _ _
      (fun ρ hρ ↦ ((mem_binCompEndTwo_iff ρ).mp hρ).1) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hbin, l, hl⟩ := (mem_binCompX_iff π).mp hπ
      exact ⟨hbin, ⟨l ++ [2], by simpa [List.append_assoc] using hl⟩⟩
    · intro ρ hρ π hblk
      obtain ⟨hbin, l, hl⟩ := (mem_binCompEndTwo_iff ρ).mp hρ
      have hbin1 : π ∈ binCompositions n := (mem_binCompositions_iff π).mpr
        (hblk ▸ isBinList_append ((mem_binCompositions_iff ρ).mp hbin) isBinList_one)
      exact (mem_binCompX_iff π).mpr
        ⟨hbin1, ⟨l, by simpa [List.append_assoc, ← hl] using hblk.symm⟩⟩
    · intro π hπ ρ hblk
      obtain ⟨hbin, l, hl⟩ := (mem_binCompX_iff π).mp hπ
      have hl' : ρ.blocks = l ++ [2] :=
        List.append_inj_left' (by simpa [List.append_assoc] using hblk.symm.trans hl.symm) rfl
      exact (mem_binCompEndTwo_iff ρ).mpr
        ⟨(mem_binCompositions_iff ρ).mpr
          (fun b hb ↦ (mem_binCompositions_iff π).mp hbin b (hblk ▸ List.mem_append_left _ hb)),
          ⟨l, hl'.symm⟩⟩
  rw [hbij, capWeight_binCompEndTwo R (m := n - 1) (by omega),
    show n - 1 - 1 = n - 2 by omega, capDistPoly_rec_three R (n := n - 1) (by omega),
    show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
    show n - 1 - 3 = n - 4 by omega]
  ring

private lemma capWeight_binCompW_eq (R : Type*) [CommRing R] {m : ℕ} (hm : 3 ≤ m) :
    capWeight R (binCompW m) = capDistPoly R (m - 2) - 1 := by
  let ρ₀ : Composition (m - 1) := onesComp (m - 1)
  have hρ₀_mem : ρ₀ ∈ binCompEndOne (m - 1) := by
    refine (mem_binCompEndOne_iff _).mpr ⟨onesComp_mem_binCompositions (m - 1), ?_⟩
    rw [blocks_onesComp, show m - 1 = (m - 2) + 1 by omega, List.replicate_succ']
    exact ⟨List.replicate (m - 2) 1, rfl⟩
  have hbijW : capWeight R (binCompW m) = capWeight R (binCompEndOne (m - 1) \ {ρ₀}) := by
    rw [capWeight_def, capWeight_def]; symm
    refine Finset.sum_bij
      (fun (ρ : Composition (m - 1)) hρ ↦ by
        obtain ⟨hE, hne⟩ := Finset.mem_sdiff.mp hρ
        have hbin := ((mem_binCompEndOne_iff ρ).mp hE).1
        let y := (ρ.blocks.reverse.takeWhile (· == 1)).length
        let l' := (ρ.blocks.reverse.dropWhile (· == 1)).tail.reverse
        exact mkComposition (l' ++ [2, 2] ++ List.replicate (y - 1) 1)
          (binList_pos (isBinList_append
            (isBinList_append (isBinList_rem_trailing ((mem_binCompositions_iff ρ).mp hbin))
              isBinList_two_two)
            (isBinList_replicate_one (y - 1))))
          (by
            obtain ⟨α, z, hblk, _, hz, hy, hl'⟩ :=
              trailing_ones_pos_of_mem_endOne hE (Finset.mem_singleton.not.mp hne)
            have hs := ρ.blocks_sum; rw [hblk] at hs
            dsimp only [y, l']; rw [hy, hl']
            simp only [List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
              smul_eq_mul, mul_one] at hs ⊢; omega)) ?_ ?_ ?_ ?_
    · intro ρ hρ
      obtain ⟨hE, hne⟩ := Finset.mem_sdiff.mp hρ
      obtain ⟨α, z, _, hα, _, hy, hl'⟩ :=
        trailing_ones_pos_of_mem_endOne hE (Finset.mem_singleton.not.mp hne)
      rw [mem_binCompW_iff]
      simp only [blocks_mkComposition, hy, hl', mem_binCompositions_iff]
      exact ⟨isBinList_append (isBinList_append hα isBinList_two_two)
        (isBinList_replicate_one (z - 1)), α, z - 1, rfl⟩
    · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      obtain ⟨hE₁, hne₁⟩ := Finset.mem_sdiff.mp hρ₁
      obtain ⟨hE₂, hne₂⟩ := Finset.mem_sdiff.mp hρ₂
      obtain ⟨α₁, z₁, hb₁, _, hz₁, hy₁, hr₁⟩ :=
        trailing_ones_pos_of_mem_endOne hE₁ (Finset.mem_singleton.not.mp hne₁)
      obtain ⟨α₂, z₂, hb₂, _, hz₂, hy₂, hr₂⟩ :=
        trailing_ones_pos_of_mem_endOne hE₂ (Finset.mem_singleton.not.mp hne₂)
      have hblk := congrArg Composition.blocks heq
      simp only [blocks_mkComposition, hy₁, hr₁, hy₂, hr₂] at hblk
      have hblk0 : α₁ ++ [2] ++ List.replicate 0 1 ++ [2] ++ List.replicate (z₁ - 1) 1 =
          α₂ ++ [2] ++ List.replicate 0 1 ++ [2] ++ List.replicate (z₂ - 1) 1 := by
        simpa [List.append_assoc] using hblk
      obtain ⟨rfl, _, hz_eq⟩ := binList_two_twos_inj hblk0
      exact Composition.ext (by rw [hb₁, hb₂, show z₁ = z₂ by omega])
    · intro π hπ
      obtain ⟨hbin, α, y, hblk⟩ := (mem_binCompW_iff π).mp hπ
      have hα : ∀ b ∈ α, b = 1 ∨ b = 2 := fun b hb ↦
        (mem_binCompositions_iff π).mp hbin b (by rw [hblk]; simp [hb])
      let lr := α ++ [2] ++ List.replicate (y + 1) 1
      have hlr_bin := isBinList_append (isBinList_append hα isBinList_two)
        (isBinList_replicate_one (y + 1))
      have hs := π.blocks_sum; rw [hblk] at hs
      simp only [List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
        smul_eq_mul, mul_one] at hs
      refine ⟨mkComposition lr (binList_pos hlr_bin)
        (by simp only [lr, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
          smul_eq_mul, mul_one]; omega), ?_, ?_⟩
      · rw [Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨(mem_binCompEndOne_iff _).mpr ⟨(mem_binCompositions_iff _).mpr hlr_bin,
          ⟨α ++ [2] ++ List.replicate y 1,
            by simp only [blocks_mkComposition, lr, List.replicate_succ', List.append_assoc]⟩⟩,
          fun heq ↦ ?_⟩
        have hc := congrArg (fun c ↦ c.blocks.count 2) heq
        simp [lr, ρ₀, blocks_onesComp, count_two_replicate_one] at hc
      · simp only [blocks_mkComposition, lr, takeWhile_reverse_trailing,
          dropWhile_tail_reverse_trailing, Nat.add_sub_cancel]
        exact Composition.ext hblk.symm
    · intro ρ hρ
      obtain ⟨hE, hne⟩ := Finset.mem_sdiff.mp hρ
      obtain ⟨α, z, hblk, hα, _, hy, hl'⟩ :=
        trailing_ones_pos_of_mem_endOne hE (Finset.mem_singleton.not.mp hne)
      rw [cap_eq_listCap, cap_eq_listCap, blocks_mkComposition, hy, hl', hblk,
        cap_insert_two_after_last_two hα (z - 1),
        listCap_append_replicate_one (isBinList_append hα isBinList_two) (z - 1),
        listCap_append_replicate_one (isBinList_append hα isBinList_two) z]
  have hsdiff := capWeight_sdiff_singleton R hρ₀_mem
  rw [cap_onesComp, pow_zero, capWeight_binCompEndOne R (m := m - 1) (by omega),
    show m - 1 - 1 = m - 2 by omega] at hsdiff
  exact hbijW.trans hsdiff

/-- Capacity weight of $W$:
$|W| = b_{n-1}(y) - y b_{n-2}(y) - (1 - y) b_{n-3}(y) + b_{n-4}(y) - 2 + y$ for `4 ≤ n`. -/
theorem capWeight_binCompW (R : Type*) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    capWeight R (binCompW n) =
      capDistPoly R (n - 1) - Polynomial.X * capDistPoly R (n - 2) -
        (1 - Polynomial.X) * capDistPoly R (n - 3) +
        capDistPoly R (n - 4) - 2 + Polynomial.X := by
  rw [capWeight_binCompW_eq R (by omega)]
  have hrec := capDistPoly_rec_three R (n := n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
    show n - 1 - 3 = n - 4 by omega] at hrec
  rw [hrec]; ring

/-- Capacity weight of $U \cap V$: $|U \cap V| = y (b_{n-2}(y) - n + 2)$ for `4 ≤ n`. -/
theorem capWeight_binCompU_inter_binCompV (R : Type*) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    capWeight R (binCompU n ∩ binCompV n) =
      Polynomial.X * (capDistPoly R (n - 2) - (n : Polynomial R) + 2) := by
  have hbij : capWeight R (binCompU n ∩ binCompV n) = capWeight R (binCompV (n - 1)) := by
    refine capWeight_eq_append_one R (by omega) _ _
      (fun ρ hρ ↦ ((mem_binCompV_iff ρ).mp hρ).1)
      (fun π hπ ↦ (mem_binCompU_iff π).mp (Finset.mem_inter.mp hπ).1) ?_ ?_
    · intro ρ hρ π hblk
      obtain ⟨hbin, α, x, y, hx, hr⟩ := (mem_binCompV_iff ρ).mp hρ
      have hbin1 : π ∈ binCompositions n := (mem_binCompositions_iff π).mpr
        (hblk ▸ isBinList_append ((mem_binCompositions_iff ρ).mp hbin) isBinList_one)
      refine Finset.mem_inter.mpr ⟨(mem_binCompU_iff π).mpr ⟨hbin1, ⟨ρ.blocks, hblk.symm⟩⟩,
        (mem_binCompV_iff π).mpr ⟨hbin1, α, x, y + 1, hx, ?_⟩⟩
      simp [hblk, hr, List.replicate_succ', List.append_assoc]
    · intro π hπ ρ hblk
      obtain ⟨hU, hV⟩ := Finset.mem_inter.mp hπ
      obtain ⟨hbin, _, hl1⟩ := (mem_binCompU_iff π).mp hU
      obtain ⟨_, α, x, y, hx, hblkV⟩ := (mem_binCompV_iff π).mp hV
      rcases y with _ | y'
      · exfalso; simp only [List.replicate_zero, List.append_nil] at hblkV
        exact not_suffix_one_append_two (hl1.trans hblkV)
      · have hρblk : ρ.blocks = α ++ [2] ++ List.replicate x 1 ++ [2] ++ List.replicate y' 1 :=
          List.append_inj_left'
            (by simpa [List.replicate_succ', List.append_assoc] using hblk.symm.trans hblkV) rfl
        exact (mem_binCompV_iff ρ).mpr
          ⟨(mem_binCompositions_iff ρ).mpr
            (fun b hb ↦ (mem_binCompositions_iff π).mp hbin b (hblk ▸ List.mem_append_left _ hb)),
            α, x, y', hx, hρblk⟩
  rw [hbij, capWeight_binCompV_aux R (by omega), show n - 1 - 1 = n - 2 by omega,
    capWeight_filter_count_two_ge_two R (m := n - 2) (by omega),
    natCast_sub_poly R (show 2 ≤ n by omega)]
  simp only [Nat.cast_ofNat]; ring

/-- Capacity weight of $U \cap W$: $|U \cap W| = b_{n-3}(y) - 1$ for `4 ≤ n`. -/
theorem capWeight_binCompU_inter_binCompW (R : Type*) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    capWeight R (binCompU n ∩ binCompW n) = capDistPoly R (n - 3) - 1 := by
  have hbij : capWeight R (binCompU n ∩ binCompW n) = capWeight R (binCompW (n - 1)) := by
    refine capWeight_eq_append_one R (by omega) _ _
      (fun ρ hρ ↦ ((mem_binCompW_iff ρ).mp hρ).1)
      (fun π hπ ↦ (mem_binCompU_iff π).mp (Finset.mem_inter.mp hπ).1) ?_ ?_
    · intro ρ hρ π hblk
      obtain ⟨hbin, α, y, hr⟩ := (mem_binCompW_iff ρ).mp hρ
      have hbin1 : π ∈ binCompositions n := (mem_binCompositions_iff π).mpr
        (hblk ▸ isBinList_append ((mem_binCompositions_iff ρ).mp hbin) isBinList_one)
      refine Finset.mem_inter.mpr ⟨(mem_binCompU_iff π).mpr ⟨hbin1, ⟨ρ.blocks, hblk.symm⟩⟩,
        (mem_binCompW_iff π).mpr ⟨hbin1, α, y + 1, ?_⟩⟩
      simp [hblk, hr, List.replicate_succ', List.append_assoc]
    · intro π hπ ρ hblk
      obtain ⟨hU, hW⟩ := Finset.mem_inter.mp hπ
      obtain ⟨hbin, _, hl1⟩ := (mem_binCompU_iff π).mp hU
      obtain ⟨_, α, y, hblkW⟩ := (mem_binCompW_iff π).mp hW
      rcases y with _ | y'
      · exfalso; simp only [List.replicate_zero, List.append_nil] at hblkW
        exact not_suffix_one_append_two (hl1.trans
          (show π.blocks = (α ++ [2]) ++ [2] from by rw [hblkW, List.append_assoc]; rfl))
      · have hρblk : ρ.blocks = α ++ [2, 2] ++ List.replicate y' 1 :=
          List.append_inj_left'
            (by simpa [List.replicate_succ', List.append_assoc] using hblk.symm.trans hblkW) rfl
        exact (mem_binCompW_iff ρ).mpr
          ⟨(mem_binCompositions_iff ρ).mpr
            (fun b hb ↦ (mem_binCompositions_iff π).mp hbin b (hblk ▸ List.mem_append_left _ hb)),
            α, y', hρblk⟩
  rw [hbij, capWeight_binCompW_eq R (by omega), show n - 1 - 2 = n - 3 by omega]

/-- Combinatorial inclusion-exclusion derivation of the fourth-order homogeneous recurrence for
$b_n(y)$ (`4 ≤ n`):
$b_n(y) = (2 + y) b_{n-1}(y) - 2 y b_{n-2}(y) - (2 - y) b_{n-3}(y) + b_{n-4}(y)$, obtained
directly from `capDistPoly_sub_one_eq_incexcl` and the six subset weight identities. -/
theorem capDistPoly_rec_four_of_incexcl (R : Type*) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    capDistPoly R n =
      (2 + Polynomial.X) * capDistPoly R (n - 1) -
        2 * Polynomial.X * capDistPoly R (n - 2) -
        (2 - Polynomial.X) * capDistPoly R (n - 3) + capDistPoly R (n - 4) := by
  rw [eq_add_of_sub_eq' (capDistPoly_sub_one_eq_incexcl R hn), capWeight_binCompU R hn,
    capWeight_binCompV R hn, capWeight_binCompW R hn,
    capWeight_binCompU_inter_binCompV R hn, capWeight_binCompU_inter_binCompW R hn]
  ring

end Papers.arxiv_2501_09931
