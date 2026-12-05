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

public import Papers.arxiv_2501_09931.BinaryBlocks

/-!
# Third- and Fourth-Order Recurrences for the Capacity Distribution on $\mathcal{B}_n$

Last-part partition of `{1, 2}`-compositions $\mathcal{B}_n$ and linear recurrences for the
capacity distribution polynomial $b_n(y) = \sum_{\pi \in \mathcal{B}_n} y^{\mathrm{cap}(\pi)}$,
following Mark Shattuck, *Further Results for the Capacity Statistic Distribution on Compositions
of 1's and 2's* (`arXiv:2501.09931v1`), formalized under standard Lean axioms.

## Main declarations

* `binCompEndOne`, `binCompEndOne_def`, `mem_binCompEndOne_iff`, `binCompEndTwo`,
  `binCompEndTwo_def`, `mem_binCompEndTwo_iff`: subsets of $\mathcal{B}_n$ ending in `1` or `2`.
* `partition_endOne_endTwo`, `capWeight_binCompEndOne`, `capWeight_binCompEndTwo`: last-part
  partition of $\mathcal{B}_m$ (`1 ≤ m`) and subset capacity weights $b_{m-1}(y)$ and
  $b_m(y) - b_{m-1}(y)$.
* `capDistPoly_rec_three`, `capDistPoly_rec_four`: third-order inhomogeneous recurrence
  $b_n(y) = (1 + y) b_{n-1}(y) + (1 - y) b_{n-2}(y) - b_{n-3}(y) + 1 - y$ (`3 ≤ n`) and
  fourth-order homogeneous recurrence
  $b_n(y) = (2 + y) b_{n-1}(y) - 2 y b_{n-2}(y) - (2 - y) b_{n-3}(y) + b_{n-4}(y)$ (`4 ≤ n`).

## Source correspondence

* Section 2.4 (`main.tex`, lines 335–355): `binCompEndOne`, `binCompEndTwo`,
  `partition_endOne_endTwo`, `capWeight_binCompEndOne`, `capWeight_binCompEndTwo`,
  `capDistPoly_rec_three`, `capDistPoly_rec_four`.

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

private lemma isBinList_one : ∀ b ∈ ([1] : List ℕ), b = 1 ∨ b = 2 := by decide

private lemma isBinList_two : ∀ b ∈ ([2] : List ℕ), b = 1 ∨ b = 2 := by decide

private lemma isBinList_one_two : ∀ b ∈ ([1, 2] : List ℕ), b = 1 ∨ b = 2 := by decide

/-! ### Partition of $\mathcal{B}_n$ by final part -/

/-- Subset of $\mathcal{B}_n$ consisting of `{1, 2}`-compositions ending in `1`. -/
def binCompEndOne (n : ℕ) : Finset (Composition n) :=
  (binCompositions n).filter fun π ↦ [1] <:+ π.blocks

/-- Unfolding equation for `binCompEndOne`. -/
theorem binCompEndOne_def (n : ℕ) :
    binCompEndOne n = (binCompositions n).filter fun π ↦ [1] <:+ π.blocks := by rfl

/-- Membership characterization for `binCompEndOne n`. -/
@[simp, grind =] theorem mem_binCompEndOne_iff {n : ℕ} (π : Composition n) :
    π ∈ binCompEndOne n ↔ π ∈ binCompositions n ∧ [1] <:+ π.blocks := by
  rw [binCompEndOne_def, Finset.mem_filter]

/-- Subset of $\mathcal{B}_n$ consisting of `{1, 2}`-compositions ending in `2`. -/
def binCompEndTwo (n : ℕ) : Finset (Composition n) :=
  (binCompositions n).filter fun π ↦ [2] <:+ π.blocks

/-- Unfolding equation for `binCompEndTwo`. -/
theorem binCompEndTwo_def (n : ℕ) :
    binCompEndTwo n = (binCompositions n).filter fun π ↦ [2] <:+ π.blocks := by rfl

/-- Membership characterization for `binCompEndTwo n`. -/
@[simp, grind =] theorem mem_binCompEndTwo_iff {n : ℕ} (π : Composition n) :
    π ∈ binCompEndTwo n ↔ π ∈ binCompositions n ∧ [2] <:+ π.blocks := by
  rw [binCompEndTwo_def, Finset.mem_filter]

/-- For `1 ≤ m`, `binCompositions m` partitions disjointly into `binCompEndOne m` and
`binCompEndTwo m`. -/
theorem partition_endOne_endTwo {m : ℕ} (hm : 1 ≤ m) :
    binCompositions m = binCompEndOne m ∪ binCompEndTwo m ∧
      Disjoint (binCompEndOne m) (binCompEndTwo m) := by
  refine ⟨?_, ?_⟩
  · ext π
    simp only [Finset.mem_union, mem_binCompEndOne_iff, mem_binCompEndTwo_iff,
      mem_binCompositions_iff]
    refine ⟨fun hbin ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hs := π.blocks_sum; revert hbin hs
    induction π.blocks using List.reverseRecOn with
    | nil => intro _ hs; simp at hs; omega
    | append_singleton l' b _ =>
      intro hbin _
      rcases hbin b (List.mem_append_right _ (List.mem_singleton_self b)) with rfl | rfl
      · exact Or.inl ⟨hbin, ⟨l', rfl⟩⟩
      · exact Or.inr ⟨hbin, ⟨l', rfl⟩⟩
  · rw [Finset.disjoint_left]; intro π h1 h2
    simp only [mem_binCompEndOne_iff, mem_binCompEndTwo_iff] at h1 h2
    obtain ⟨_, l₁, hl₁⟩ := h1; obtain ⟨_, l₂, hl₂⟩ := h2
    have hlast := congrArg List.getLast? (hl₁.trans hl₂.symm)
    simp at hlast

/-- For `1 ≤ m`, the capacity weight of `{1, 2}`-compositions of `m` ending in `1` equals
`capDistPoly R (m - 1)`. -/
theorem capWeight_binCompEndOne (R : Type*) [CommSemiring R] {m : ℕ} (hm : 1 ≤ m) :
    capWeight R (binCompEndOne m) = capDistPoly R (m - 1) := by
  rw [capWeight_def, capDistPoly_def]; symm
  refine Finset.sum_bij
    (fun (ρ : Composition (m - 1)) hρ ↦ mkComposition (ρ.blocks ++ [1])
      (binList_pos (isBinList_append ((mem_binCompositions_iff ρ).mp hρ) isBinList_one))
      (by have := ρ.blocks_sum; simp; omega)) ?_ ?_ ?_ ?_
  · intro ρ hρ
    simp only [mem_binCompEndOne_iff, mem_binCompositions_iff, blocks_mkComposition]
    exact ⟨isBinList_append ((mem_binCompositions_iff ρ).mp hρ) isBinList_one, ⟨ρ.blocks, rfl⟩⟩
  · intro ρ₁ _ ρ₂ _ heq
    exact Composition.ext (List.append_inj_left' (congrArg Composition.blocks heq) rfl)
  · intro π hπ
    simp only [mem_binCompEndOne_iff, mem_binCompositions_iff] at hπ
    obtain ⟨hbin, l', hl'⟩ := hπ
    have hl'_bin : ∀ b ∈ l', b = 1 ∨ b = 2 := fun b hb ↦ hbin b (hl' ▸ List.mem_append_left _ hb)
    have hs := π.blocks_sum; rw [← hl'] at hs
    refine ⟨mkComposition l' (binList_pos hl'_bin) (by simp at hs; omega),
      (mem_binCompositions_iff _).mpr hl'_bin, Composition.ext (by simp [hl'])⟩
  · intro ρ hρ
    rw [cap_eq_listCap, cap_eq_listCap, blocks_mkComposition,
      listCap_append_one ((mem_binCompositions_iff ρ).mp hρ)]

/-- For `1 ≤ m`, the capacity weight of `{1, 2}`-compositions of `m` ending in `2` equals
`capDistPoly R m - capDistPoly R (m - 1)`. -/
theorem capWeight_binCompEndTwo (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    capWeight R (binCompEndTwo m) = capDistPoly R m - capDistPoly R (m - 1) := by
  obtain ⟨hunion, hdisj⟩ := partition_endOne_endTwo hm
  have h := capWeight_union_disjoint R hdisj
  rw [← hunion, capWeight_binCompositions, capWeight_binCompEndOne R hm] at h
  exact eq_sub_of_add_eq' h.symm

/-! ### Third- and fourth-order recurrences for $b_n(y)$ -/

/-- Third-order recurrence for the capacity distribution polynomial $b_n(y)$: for `3 ≤ n`,
$b_n(y) = (1 + y) b_{n-1}(y) + (1 - y) b_{n-2}(y) - b_{n-3}(y) + 1 - y$. -/
theorem capDistPoly_rec_three (R : Type*) [CommRing R] {n : ℕ} (hn : 3 ≤ n) :
    capDistPoly R n =
      (1 + Polynomial.X) * capDistPoly R (n - 1) +
        (1 - Polynomial.X) * capDistPoly R (n - 2) -
        capDistPoly R (n - 3) + 1 - Polynomial.X := by
  obtain ⟨hunion, hdisj⟩ := partition_endOne_endTwo (m := n) (by omega)
  have htot := capWeight_union_disjoint R hdisj
  rw [← hunion, capWeight_binCompositions, capWeight_binCompEndOne R (by omega)] at htot
  let E12 : Finset (Composition n) := (binCompositions n).filter fun π ↦ [1, 2] <:+ π.blocks
  let E22 : Finset (Composition n) := (binCompositions n).filter fun π ↦ [2, 2] <:+ π.blocks
  have hE_part : binCompEndTwo n = E12 ∪ E22 := by
    ext π
    simp only [mem_binCompEndTwo_iff, E12, E22, Finset.mem_union, Finset.mem_filter,
      mem_binCompositions_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hbin, l', hl'⟩
      induction l' using List.reverseRecOn with
      | nil => have hs := π.blocks_sum; rw [← hl'] at hs; simp at hs; omega
      | append_singleton l'' b _ =>
        rcases hbin b (by rw [← hl']; simp) with rfl | rfl
        · exact Or.inl ⟨hbin, ⟨l'', by simpa [List.append_assoc] using hl'⟩⟩
        · exact Or.inr ⟨hbin, ⟨l'', by simpa [List.append_assoc] using hl'⟩⟩
    · rintro (⟨hbin, l'', hl''⟩ | ⟨hbin, l'', hl''⟩)
      · exact ⟨hbin, ⟨l'' ++ [1], by simpa [List.append_assoc] using hl''⟩⟩
      · exact ⟨hbin, ⟨l'' ++ [2], by simpa [List.append_assoc] using hl''⟩⟩
  have hE_disj : Disjoint E12 E22 := by
    rw [Finset.disjoint_left]; intro π h1 h2
    simp only [E12, E22, Finset.mem_filter] at h1 h2
    obtain ⟨_, l₁, hl₁⟩ := h1; obtain ⟨_, l₂, hl₂⟩ := h2
    have heq : (l₁ ++ [1]) ++ [2] = (l₂ ++ [2]) ++ [2] := by
      simpa [List.append_assoc] using hl₁.trans hl₂.symm
    have hlast := congrArg List.getLast? (List.append_inj_left' heq rfl)
    simp at hlast
  have hE22_wt : capWeight R E22 = capDistPoly R (n - 2) - capDistPoly R (n - 3) := by
    rw [show n - 3 = (n - 2) - 1 by omega, ← capWeight_binCompEndTwo R (m := n - 2) (by omega),
      capWeight_def, capWeight_def]; symm
    refine Finset.sum_bij
      (fun (ρ : Composition (n - 2)) hρ ↦ mkComposition (ρ.blocks ++ [2])
        (binList_pos (isBinList_append
          ((mem_binCompositions_iff ρ).mp ((mem_binCompEndTwo_iff ρ).mp hρ).1) isBinList_two))
        (by have := ρ.blocks_sum; simp; omega)) ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [mem_binCompEndTwo_iff, E22, Finset.mem_filter, mem_binCompositions_iff,
        blocks_mkComposition] at hρ ⊢
      obtain ⟨hbin, l', hl'⟩ := hρ
      exact ⟨isBinList_append hbin isBinList_two, ⟨l', by rw [← hl', List.append_assoc]; rfl⟩⟩
    · intro ρ₁ _ ρ₂ _ heq
      exact Composition.ext (List.append_inj_left' (congrArg Composition.blocks heq) rfl)
    · intro π hπ
      simp only [E22, Finset.mem_filter, mem_binCompositions_iff] at hπ
      obtain ⟨hbin, l'', hl''⟩ := hπ
      have hl'_bin := isBinList_append
        (fun b hb ↦ hbin b (hl'' ▸ List.mem_append_left _ hb)) isBinList_two
      have hs := π.blocks_sum; rw [← hl''] at hs
      simp only [List.sum_append, List.sum_cons, List.sum_nil] at hs
      refine ⟨mkComposition (l'' ++ [2]) (binList_pos hl'_bin)
        (by simp only [List.sum_append, List.sum_singleton]; omega), ?_, ?_⟩
      · simp only [mem_binCompEndTwo_iff, mem_binCompositions_iff, blocks_mkComposition]
        exact ⟨hl'_bin, ⟨l'', rfl⟩⟩
      · exact Composition.ext (by simp [← hl'', List.append_assoc])
    · intro ρ hρ
      simp only [mem_binCompEndTwo_iff, mem_binCompositions_iff] at hρ
      obtain ⟨hbin, l', hl'⟩ := hρ
      rw [cap_eq_listCap, cap_eq_listCap, blocks_mkComposition, ← hl', List.append_assoc,
        show ([2] : List ℕ) ++ [2] = [2, 2] from rfl,
        listCap_append_two_two (fun b hb ↦ hbin b (hl' ▸ List.mem_append_left _ hb))]
  have hE12_wt : capWeight R E12 =
      Polynomial.X * (capDistPoly R (n - 1) - capDistPoly R (n - 2) - 1) + 1 := by
    let ρ₀ : Composition (n - 1) := singleTwoEndComp (by omega)
    let π₀ : Composition n := singleTwoEndComp (by omega)
    have hρ₀_mem : ρ₀ ∈ binCompEndTwo (n - 1) :=
      (mem_binCompEndTwo_iff ρ₀).mpr ⟨singleTwoEndComp_mem_binCompositions (by omega),
        ⟨List.replicate (n - 1 - 2) 1, (blocks_singleTwoEndComp (by omega)).symm⟩⟩
    have hπ₀_mem : π₀ ∈ E12 := by
      refine Finset.mem_filter.mpr ⟨singleTwoEndComp_mem_binCompositions (by omega),
        ⟨List.replicate (n - 3) 1, ?_⟩⟩
      rw [show π₀.blocks = List.replicate (n - 2) 1 ++ [2] from blocks_singleTwoEndComp (by omega),
        show n - 2 = (n - 3) + 1 by omega, List.replicate_succ', List.append_assoc]; rfl
    have hbij : capWeight R (E12 \ {π₀}) =
        Polynomial.X * capWeight R (binCompEndTwo (n - 1) \ {ρ₀}) := by
      rw [capWeight_def, capWeight_def, Finset.mul_sum]; symm
      refine Finset.sum_bij
        (fun (ρ : Composition (n - 1)) hρ ↦ mkComposition (ρ.blocks.dropLast ++ [1, 2])
          (binList_pos (isBinList_append
            (fun b hb ↦ (mem_binCompositions_iff ρ).mp
              ((mem_binCompEndTwo_iff ρ).mp (Finset.sdiff_subset hρ)).1
              b (List.dropLast_subset _ hb))
            isBinList_one_two))
          (by
            obtain ⟨hρE, _⟩ := Finset.mem_sdiff.mp hρ
            obtain ⟨_, l', hl'⟩ := (mem_binCompEndTwo_iff ρ).mp hρE
            have hs := ρ.blocks_sum
            have hdl : ρ.blocks.dropLast = l' := by rw [← hl', List.dropLast_concat]
            rw [hdl]; rw [← hl'] at hs
            simp only [List.sum_append, List.sum_cons, List.sum_nil] at hs ⊢; omega)) ?_ ?_ ?_ ?_
      · intro ρ hρ
        obtain ⟨hρE, hρ_ne⟩ := Finset.mem_sdiff.mp hρ
        obtain ⟨hbin0, l', hl'⟩ := (mem_binCompEndTwo_iff ρ).mp hρE
        have hbin := (mem_binCompositions_iff ρ).mp hbin0
        have hdl : ρ.blocks.dropLast = l' := by rw [← hl', List.dropLast_concat]
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_filter.mpr ⟨(mem_binCompositions_iff _).mpr
          (isBinList_append (fun b hb ↦ hbin b (List.dropLast_subset _ hb)) isBinList_one_two),
          ⟨ρ.blocks.dropLast, rfl⟩⟩, fun heq ↦ hρ_ne (Finset.mem_singleton.mpr ?_)⟩
        rw [Finset.mem_singleton] at heq
        apply Composition.ext
        have hblk := congrArg Composition.blocks heq
        simp only [blocks_mkComposition, hdl, π₀, blocks_singleTwoEndComp] at hblk
        have hblk' : l' ++ [1] ++ [2] = List.replicate (n - 3) 1 ++ [1] ++ [2] := by
          rw [show n - 2 = (n - 3) + 1 by omega, List.replicate_succ'] at hblk
          simpa [List.append_assoc] using hblk
        have hl'_eq := List.append_inj_left' (List.append_inj_left' hblk' rfl) rfl
        rw [← hl', hl'_eq, show n - 3 = n - 1 - 2 by omega]
        exact (blocks_singleTwoEndComp (by omega)).symm
      · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
        obtain ⟨hρ₁E, _⟩ := Finset.mem_sdiff.mp hρ₁
        obtain ⟨hρ₂E, _⟩ := Finset.mem_sdiff.mp hρ₂
        rw [mem_binCompEndTwo_iff] at hρ₁E hρ₂E
        obtain ⟨_, l₁, hl₁⟩ := hρ₁E; obtain ⟨_, l₂, hl₂⟩ := hρ₂E
        have hblk := List.append_inj_left' (congrArg Composition.blocks heq) rfl
        rw [← hl₁, ← hl₂, List.dropLast_concat, List.dropLast_concat] at hblk
        exact Composition.ext (by rw [← hl₁, ← hl₂, hblk])
      · intro π hπ
        obtain ⟨hπE, hπ_ne⟩ := Finset.mem_sdiff.mp hπ
        simp only [E12, Finset.mem_filter, mem_binCompositions_iff] at hπE
        obtain ⟨hbin, l'', hl''⟩ := hπE
        have hl''_bin := isBinList_append
          (fun b hb ↦ hbin b (hl'' ▸ List.mem_append_left _ hb)) isBinList_two
        have hs := π.blocks_sum; rw [← hl''] at hs
        simp only [List.sum_append, List.sum_cons, List.sum_nil] at hs
        refine ⟨mkComposition (l'' ++ [2]) (binList_pos hl''_bin)
          (by simp only [List.sum_append, List.sum_singleton]; omega), ?_, ?_⟩
        · rw [Finset.mem_sdiff, Finset.mem_singleton]
          refine ⟨(mem_binCompEndTwo_iff _).mpr ⟨(mem_binCompositions_iff _).mpr hl''_bin,
            ⟨l'', rfl⟩⟩, fun heq ↦ hπ_ne (Finset.mem_singleton.mpr ?_)⟩
          apply Composition.ext
          have hblk := congrArg Composition.blocks heq
          simp only [blocks_mkComposition, ρ₀, blocks_singleTwoEndComp] at hblk
          have hl''_eq := List.append_inj_left' hblk rfl
          simp only [← hl'', hl''_eq, π₀, blocks_singleTwoEndComp]
          rw [show n - 2 = (n - 1 - 2) + 1 by omega, List.replicate_succ', List.append_assoc]; rfl
        · apply Composition.ext
          simp only [blocks_mkComposition, List.dropLast_concat, ← hl'']
      · intro ρ hρ
        obtain ⟨hρE, hρ_ne⟩ := Finset.mem_sdiff.mp hρ
        rw [mem_binCompEndTwo_iff, mem_binCompositions_iff] at hρE
        obtain ⟨hbin, l', hl'⟩ := hρE
        have hdl : ρ.blocks.dropLast = l' := by rw [← hl', List.dropLast_concat]
        have hl'_bin : ∀ b ∈ l', b = 1 ∨ b = 2 := fun b hb ↦
          hbin b (hl' ▸ List.mem_append_left _ hb)
        have h2_mem : 2 ∈ l' := by
          by_contra hnot
          have hl'_ones : l' = List.replicate l'.length 1 := by
            rcases binList_trailing_ones l' hl'_bin with ⟨h1, _⟩ | ⟨_, _, h2, _, _⟩
            · exact h1
            · exfalso; apply hnot; rw [h2]; simp
          have hs := ρ.blocks_sum; rw [← hl', hl'_ones] at hs; simp at hs
          apply hρ_ne; rw [Finset.mem_singleton]; apply Composition.ext
          rw [← hl', hl'_ones, show l'.length = n - 1 - 2 by omega]
          exact (blocks_singleTwoEndComp (by omega)).symm
        rw [cap_eq_listCap, cap_eq_listCap, blocks_mkComposition, hdl, ← hl',
          listCap_append_one_two hl'_bin h2_mem, pow_succ']
    have h1 := capWeight_sdiff_singleton R hπ₀_mem
    have h2 := capWeight_sdiff_singleton R hρ₀_mem
    rw [cap_singleTwoEndComp, pow_zero] at h1 h2
    rw [h1, h2, capWeight_binCompEndTwo R (m := n - 1) (by omega),
      show n - 1 - 1 = n - 2 by omega] at hbij
    exact eq_add_of_sub_eq hbij
  have hE_wt := capWeight_union_disjoint R hE_disj
  rw [← hE_part, hE12_wt, hE22_wt] at hE_wt
  rw [htot, hE_wt]; ring

/-- Fourth-order homogeneous recurrence for $b_n(y)$: for `4 ≤ n`,
$b_n(y) = (2 + y) b_{n-1}(y) - 2 y b_{n-2}(y) - (2 - y) b_{n-3}(y) + b_{n-4}(y)$. -/
theorem capDistPoly_rec_four (R : Type*) [CommRing R] {n : ℕ} (hn : 4 ≤ n) :
    capDistPoly R n =
      (2 + Polynomial.X) * capDistPoly R (n - 1) -
        2 * Polynomial.X * capDistPoly R (n - 2) -
        (2 - Polynomial.X) * capDistPoly R (n - 3) + capDistPoly R (n - 4) := by
  have h1 := capDistPoly_rec_three R (n := n) (by omega)
  have h2 := capDistPoly_rec_three R (n := n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
    show n - 1 - 3 = n - 4 by omega] at h2
  calc
    capDistPoly R n = capDistPoly R n - capDistPoly R (n - 1) + capDistPoly R (n - 1) := by ring
    _ = ((1 + Polynomial.X) * capDistPoly R (n - 1) +
          (1 - Polynomial.X) * capDistPoly R (n - 2) -
          capDistPoly R (n - 3) + 1 - Polynomial.X) -
        ((1 + Polynomial.X) * capDistPoly R (n - 2) +
          (1 - Polynomial.X) * capDistPoly R (n - 3) -
          capDistPoly R (n - 4) + 1 - Polynomial.X) +
        capDistPoly R (n - 1) := by rw [h1, h2]
    _ = (2 + Polynomial.X) * capDistPoly R (n - 1) -
          2 * Polynomial.X * capDistPoly R (n - 2) -
          (2 - Polynomial.X) * capDistPoly R (n - 3) + capDistPoly R (n - 4) := by ring

end Papers.arxiv_2501_09931
