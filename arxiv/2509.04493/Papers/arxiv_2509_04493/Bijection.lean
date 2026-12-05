module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, "Classical Fibonacci
   compositions", arXiv:2509.04493 (v1), https://arxiv.org/abs/2509.04493v1, DOI:
   https://doi.org/10.1080/00150517.2025.2556149. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04493.Conjugation
public import Papers.arxiv_2509_04493.Enumeration

/-!
# Bijection Between Classical Fibonacci Compositions

Formalizes Theorem `\ref{newthm}` (`C_{12}(n) ≃ C_{\hat{1}}(n) ⊕ C_o(n)` for `n ≥ 2`), its
numerical corollary `c_{12}(n) = c_{\hat{1}}(n) + c_o(n)` realizing `F_{n + 1} = F_{n - 1} + F_n`,
non-disjointness of `C_{\hat{1}}(n)` and `C_o(n)`, and all concrete `n = 5` checks from Figure
`\ref{newthmex}` in Section 4 of *Classical Fibonacci compositions* (Brian Hopkins,
`arXiv:2509.04493v1`).

## Main declarations

* `atLeastTwoToOneTwo`, `getLast?_atLeastTwoToOneTwo`, `oneTwoEndingTwoToAtLeastTwo`:
  conjugation-based bijection between `C_{\hat{1}}(n)` and `{c ∈ C_{12}(n) | last c = 2}`.
* `oddExpandBlocks`, `collapseTwosAux`, `collapseTwosBlocks`, `oddToOneTwo`,
  `getLast?_oddToOneTwo`, `oneTwoEndingOneToOdd`: run-length bijection between `C_o(n)` and
  `{c ∈ C_{12}(n) | last c = 1}`.
* `atLeastTwoSumOddEquiv`, `oneTwoEquivAtLeastTwoSumOdd`, `c12_eq_chat1_add_codd`,
  `fib_succ_eq_fib_pred_add_fib_via_bijection`: Theorem `\ref{newthm}` and its numerical and
  Fibonacci-recurrence corollaries.
* `single_mem_atLeastTwo_inter_odd`, `five_mem_atLeastTwo_inter_odd`: non-disjointness of
  `C_{\hat{1}}(n)` and `C_o(n)`.
* `conjugate_five_examples`, `atLeastTwoToOneTwo_five_examples`, `oddToOneTwo_five_examples`:
  explicit Figure `\ref{newthmex}` (`n = 5`) evaluation checks.

## Source correspondence

* Section 4 (`CFCx2.tex:312-357`), Theorem `\ref{newthm}`: `atLeastTwoToOneTwo`,
  `oneTwoEndingTwoToAtLeastTwo`, `oddExpandBlocks`, `collapseTwosBlocks`, `oddToOneTwo`,
  `oneTwoEndingOneToOdd`, `atLeastTwoSumOddEquiv`, `oneTwoEquivAtLeastTwoSumOdd`,
  `c12_eq_chat1_add_codd`, `fib_succ_eq_fib_pred_add_fib_via_bijection`,
  `single_mem_atLeastTwo_inter_odd`, `five_mem_atLeastTwo_inter_odd`.
* Section 4 (`CFCx2.tex:322-341`), Figure `\ref{newthmex}`: `conjugate_five_examples`,
  `atLeastTwoToOneTwo_five_examples`, `oddToOneTwo_five_examples`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_04493

public section

/-! ### Left component: `C_{\hat{1}}(n)` to `C_{12}(n)` ending in `2` -/

/-- Map a composition `c ∈ C_{\hat{1}}(n)` (`n ≥ 2`) to `C_{12}(n)` by taking its conjugate `cᶜ`,
deleting the initial and final parts `1`, and appending a part `2` at the end. -/
def atLeastTwoToOneTwo {n : ℕ} (hn : 2 ≤ n) (c : AtLeastTwoComp n) : OneTwoComp n :=
  let hconj := isOneTwoComposition_conjugate_of_isAtLeastTwo hn c.2
  let mid := dropEndpointsComp hn (conjugate c.1) hconj.2.1 hconj.2.2
  ⟨(snocComp mid 2 (by decide)).cast (by omega),
    (isOneTwoComposition_cast _ _).mpr
      (isOneTwoComposition_snocComp (by decide)
        (isOneTwoComposition_dropEndpointsComp hn hconj.1 hconj.2.1 hconj.2.2)
        (Or.inr rfl))⟩

/-- Block list of `atLeastTwoToOneTwo hn c`. -/
@[simp]
theorem blocks_atLeastTwoToOneTwo {n : ℕ} (hn : 2 ≤ n) (c : AtLeastTwoComp n) :
    (atLeastTwoToOneTwo hn c).1.blocks = (conjugate c.1).blocks.tail.dropLast ++ [2] := by
  dsimp [atLeastTwoToOneTwo]
  rw [Composition.cast_blocks, blocks_snocComp, blocks_dropEndpointsComp]

/-- Every image of `atLeastTwoToOneTwo` ends with part `2`. -/
theorem getLast?_atLeastTwoToOneTwo {n : ℕ} (hn : 2 ≤ n) (c : AtLeastTwoComp n) :
    (atLeastTwoToOneTwo hn c).1.blocks.getLast? = some 2 := by
  rw [blocks_atLeastTwoToOneTwo, List.getLast?_append_of_ne_nil _ (by simp)]
  simp

/-- Inverse map on `{c ∈ C_{12}(n) | last c = 2}` (`n ≥ 2`): remove the trailing `2`, add `1` at
both ends, and take the conjugate composition in `C_{\hat{1}}(n)`. -/
def oneTwoEndingTwoToAtLeastTwo {n : ℕ} (hn : 2 ≤ n) (c : OneTwoComp n)
    (hlast : c.1.blocks.getLast? = some 2) : AtLeastTwoComp n :=
  let c' : Composition n := (addEndpointsComp (dropLastOfLastEq c.1 hlast)).cast (by omega)
  have hc' : IsOneTwoComposition c' :=
    (isOneTwoComposition_cast _ _).mpr
      (isOneTwoComposition_addEndpointsComp
        (isOneTwoComposition_dropLastOfLastEq c.2 hlast))
  have hhead' : c'.blocks.head? = some 1 := by
    dsimp [c']
    rw [Composition.cast_blocks]
    exact head?_addEndpointsComp _
  have hlast' : c'.blocks.getLast? = some 1 := by
    dsimp [c']
    rw [Composition.cast_blocks]
    exact getLast?_addEndpointsComp _
  ⟨conjugate c', isAtLeastTwoComposition_conjugate_of_isOneTwo hn hc' hhead' hlast'⟩

/-- Underlying composition of `oneTwoEndingTwoToAtLeastTwo`. -/
@[simp]
theorem val_oneTwoEndingTwoToAtLeastTwo {n : ℕ} (hn : 2 ≤ n) (c : OneTwoComp n)
    (hlast : c.1.blocks.getLast? = some 2) :
    (oneTwoEndingTwoToAtLeastTwo hn c hlast).1 =
      conjugate ((addEndpointsComp (dropLastOfLastEq c.1 hlast)).cast (by omega)) := by
  rfl

/-- `oneTwoEndingTwoToAtLeastTwo` is a left inverse to `atLeastTwoToOneTwo`. -/
theorem oneTwoEndingTwoToAtLeastTwo_atLeastTwoToOneTwo {n : ℕ} (hn : 2 ≤ n)
    (c : AtLeastTwoComp n) :
    oneTwoEndingTwoToAtLeastTwo hn (atLeastTwoToOneTwo hn c) (getLast?_atLeastTwoToOneTwo hn c) =
      c := by
  apply Subtype.ext
  rw [val_oneTwoEndingTwoToAtLeastTwo]
  have hconj := isOneTwoComposition_conjugate_of_isAtLeastTwo hn c.2
  let mid := dropEndpointsComp hn (conjugate c.1) hconj.2.1 hconj.2.2
  have hdrop : dropLastOfLastEq (atLeastTwoToOneTwo hn c).1 (getLast?_atLeastTwoToOneTwo hn c) =
      mid := by
    apply Composition.ext
    rw [blocks_dropLastOfLastEq, blocks_atLeastTwoToOneTwo,
      List.dropLast_append_of_ne_nil (by simp)]
    simp [mid]
  rw [hdrop, addEndpointsComp_dropEndpointsComp hn (conjugate c.1) hconj.2.1 hconj.2.2,
    conjugate_conjugate]

/-- `oneTwoEndingTwoToAtLeastTwo` is a right inverse to `atLeastTwoToOneTwo`. -/
theorem atLeastTwoToOneTwo_oneTwoEndingTwoToAtLeastTwo {n : ℕ} (hn : 2 ≤ n)
    (c : OneTwoComp n) (hlast : c.1.blocks.getLast? = some 2) :
    atLeastTwoToOneTwo hn (oneTwoEndingTwoToAtLeastTwo hn c hlast) = c := by
  apply Subtype.ext
  apply Composition.ext
  rw [blocks_atLeastTwoToOneTwo, val_oneTwoEndingTwoToAtLeastTwo, conjugate_conjugate,
    Composition.cast_blocks, blocks_addEndpointsComp, List.tail_cons,
    List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil,
    blocks_dropLastOfLastEq]
  have hne : c.1.blocks ≠ [] := by
    intro hnil
    simp [hnil] at hlast
  have hget : c.1.blocks.getLast hne = 2 := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    exact Option.some.inj hlast
  simpa [hget] using List.dropLast_concat_getLast hne

/-! ### Right component: `C_o(n)` to `C_{12}(n)` ending in `1` -/

/-- Replace each odd block `b = 2k + 1` in a block list with `k` copies of `2` followed by `1`.
-/
def oddExpandBlocks (l : List ℕ) : List ℕ :=
  l.flatMap fun b ↦ List.replicate (b / 2) 2 ++ [1]

/-- Definitional unfolding of `oddExpandBlocks`. -/
theorem oddExpandBlocks_def (l : List ℕ) :
    oddExpandBlocks l = l.flatMap fun b ↦ List.replicate (b / 2) 2 ++ [1] := by
  rfl

/-- `oddExpandBlocks` on the empty list. -/
@[simp, grind =]
theorem oddExpandBlocks_nil : oddExpandBlocks [] = [] := by
  rfl

/-- `oddExpandBlocks` on a cons list. -/
@[simp, grind =]
theorem oddExpandBlocks_cons (b : ℕ) (l : List ℕ) :
    oddExpandBlocks (b :: l) = List.replicate (b / 2) 2 ++ 1 :: oddExpandBlocks l := by
  simp [oddExpandBlocks_def]

/-- `oddExpandBlocks` distributes over list append. -/
theorem oddExpandBlocks_append (l₁ l₂ : List ℕ) :
    oddExpandBlocks (l₁ ++ l₂) = oddExpandBlocks l₁ ++ oddExpandBlocks l₂ := by
  simp [oddExpandBlocks_def]

/-- Every element produced by `oddExpandBlocks` belongs to `{1, 2}`. -/
theorem mem_oddExpandBlocks_one_or_two (l : List ℕ) {x : ℕ} (hx : x ∈ oddExpandBlocks l) :
    x = 1 ∨ x = 2 := by
  rw [oddExpandBlocks_def, List.mem_flatMap] at hx
  obtain ⟨b, _, hxb⟩ := hx
  rw [List.mem_append, List.mem_singleton] at hxb
  rcases hxb with hx2 | rfl
  · exact Or.inr (List.eq_of_mem_replicate hx2)
  · exact Or.inl rfl

/-- When every input block is odd, `oddExpandBlocks` preserves the sum of blocks. -/
theorem sum_oddExpandBlocks {l : List ℕ} (hl : ∀ b ∈ l, Odd b) :
    (oddExpandBlocks l).sum = l.sum := by
  induction l with
  | nil => simp
  | cons b t ih =>
    have hb : Odd b := hl b (by simp)
    have ht : ∀ y ∈ t, Odd y := fun y hy ↦ hl y (by simp [hy])
    rw [oddExpandBlocks_cons, List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul,
      ih ht, List.sum_cons]
    obtain ⟨k, rfl⟩ := hb
    omega

/-- `oddExpandBlocks` maps nonempty lists to nonempty lists. -/
theorem oddExpandBlocks_ne_nil_of_ne_nil {l : List ℕ} (hl : l ≠ []) :
    oddExpandBlocks l ≠ [] := by
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [oddExpandBlocks_cons]
  simp

/-- Every nonempty block list is mapped by `oddExpandBlocks` to a list ending in `1`. -/
theorem getLast?_oddExpandBlocks {l : List ℕ} (hl : l ≠ []) :
    (oddExpandBlocks l).getLast? = some 1 := by
  induction l with
  | nil => contradiction
  | cons b t ih =>
    rw [oddExpandBlocks_cons]
    by_cases ht : t = []
    · subst ht
      simp
    · have hne : 1 :: oddExpandBlocks t ≠ [] := by simp
      rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_cons, ih ht]
      rfl

/-- Auxiliary accumulator for collapsing each run of `k` parts `2` followed by `1` into `2k + 1`.
-/
def collapseTwosAux (acc : ℕ) : List ℕ → List ℕ
  | 2 :: t => collapseTwosAux (acc + 2) t
  | 1 :: t => (acc + 1) :: collapseTwosAux 0 t
  | _ => []

/-- `collapseTwosAux` on the empty list. -/
@[simp, grind =]
theorem collapseTwosAux_nil (acc : ℕ) : collapseTwosAux acc [] = [] := by
  rfl

/-- `collapseTwosAux` on a leading `2`. -/
@[simp, grind =]
theorem collapseTwosAux_cons_two (acc : ℕ) (t : List ℕ) :
    collapseTwosAux acc (2 :: t) = collapseTwosAux (acc + 2) t := by
  rfl

/-- `collapseTwosAux` on a leading `1`. -/
@[simp, grind =]
theorem collapseTwosAux_cons_one (acc : ℕ) (t : List ℕ) :
    collapseTwosAux acc (1 :: t) = (acc + 1) :: collapseTwosAux 0 t := by
  rfl

/-- Convert each run of `k` parts `2` followed by `1` in a `{1, 2}`-list into `2k + 1`. -/
def collapseTwosBlocks (l : List ℕ) : List ℕ :=
  collapseTwosAux 0 l

/-- Definitional unfolding of `collapseTwosBlocks`. -/
theorem collapseTwosBlocks_def (l : List ℕ) : collapseTwosBlocks l = collapseTwosAux 0 l := by
  rfl

/-- `collapseTwosBlocks` on the empty list. -/
@[simp, grind =]
theorem collapseTwosBlocks_nil : collapseTwosBlocks [] = [] := by
  rfl

/-- Starting from an even accumulator `acc`, every block emitted by `collapseTwosAux acc l` is
odd. -/
theorem mem_collapseTwosAux_odd {acc : ℕ} (hacc : Even acc) (l : List ℕ) {b : ℕ}
    (hb : b ∈ collapseTwosAux acc l) : Odd b := by
  induction l generalizing acc with
  | nil =>
    simp at hb
  | cons x t ih =>
    rcases x with _ | _ | _ | k
    · change b ∈ [] at hb
      simp at hb
    · rw [collapseTwosAux_cons_one, List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact hacc.add_one
      · exact ih (by decide) hb'
    · rw [collapseTwosAux_cons_two] at hb
      exact ih (hacc.add (by decide)) hb
    · change b ∈ [] at hb
      simp at hb

/-- Every block emitted by `collapseTwosBlocks l` is odd. -/
theorem mem_collapseTwosBlocks_odd (l : List ℕ) {b : ℕ} (hb : b ∈ collapseTwosBlocks l) : Odd b :=
  mem_collapseTwosAux_odd (by decide) l hb

private lemma tail_spec_of_two_cons_getLast?_one {t : List ℕ}
    (hlast : (2 :: t).getLast? = some 1) : t.getLast? = some 1 := by
  cases t with
  | nil => simp at hlast
  | cons y s => simpa using hlast

/-- For a nonempty `{1, 2}`-list ending in `1`, `collapseTwosAux acc` preserves the total sum
plus `acc`. -/
theorem sum_collapseTwosAux {acc : ℕ} {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2)
    (hlast : l.getLast? = some 1) : (collapseTwosAux acc l).sum = acc + l.sum := by
  induction l generalizing acc with
  | nil =>
    simp at hlast
  | cons x t ih =>
    have hx : x = 1 ∨ x = 2 := hl x (by simp)
    have ht : ∀ b ∈ t, b = 1 ∨ b = 2 := fun b hb ↦ hl b (by simp [hb])
    rcases hx with rfl | rfl
    · rw [collapseTwosAux_cons_one, List.sum_cons, List.sum_cons]
      cases t with
      | nil => simp
      | cons y s =>
        have htlast : (y :: s).getLast? = some 1 := by simpa using hlast
        rw [ih ht htlast]
        omega
    · rw [collapseTwosAux_cons_two, ih ht (tail_spec_of_two_cons_getLast?_one hlast),
        List.sum_cons]
      omega

/-- On a `{1, 2}`-list that is empty or ends in `1`, `collapseTwosBlocks` preserves the sum. -/
theorem sum_collapseTwosBlocks {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2)
    (hlast : l = [] ∨ l.getLast? = some 1) : (collapseTwosBlocks l).sum = l.sum := by
  rcases hlast with rfl | h1
  · simp
  · simpa [collapseTwosBlocks_def] using sum_collapseTwosAux (acc := 0) hl h1

private lemma collapseTwosAux_replicate_two_append_one (acc m : ℕ) (rest : List ℕ) :
    collapseTwosAux acc (List.replicate m 2 ++ 1 :: rest) =
      (acc + 2 * m + 1) :: collapseTwosAux 0 rest := by
  induction m generalizing acc with
  | zero =>
    simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, collapseTwosAux_cons_two, ih (acc + 2)]
    congr 1
    omega

/-- Collapsing after odd-expansion recovers any list of odd numbers. -/
theorem collapseTwosBlocks_oddExpandBlocks {l : List ℕ} (hl : ∀ b ∈ l, Odd b) :
    collapseTwosBlocks (oddExpandBlocks l) = l := by
  rw [collapseTwosBlocks_def]
  induction l with
  | nil => simp
  | cons b t ih =>
    have hb : Odd b := hl b (by simp)
    have ht : ∀ y ∈ t, Odd y := fun y hy ↦ hl y (by simp [hy])
    rw [oddExpandBlocks_cons, collapseTwosAux_replicate_two_append_one, ih ht]
    obtain ⟨k, rfl⟩ := hb
    congr 1
    omega

private lemma oddExpandBlocks_collapseTwosAux (k : ℕ) {l : List ℕ}
    (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (hlast : l.getLast? = some 1) :
    oddExpandBlocks (collapseTwosAux (2 * k) l) = List.replicate k 2 ++ l := by
  induction l generalizing k with
  | nil =>
    simp at hlast
  | cons x t ih =>
    have hx : x = 1 ∨ x = 2 := hl x (by simp)
    have ht : ∀ b ∈ t, b = 1 ∨ b = 2 := fun b hb ↦ hl b (by simp [hb])
    rcases hx with rfl | rfl
    · rw [collapseTwosAux_cons_one, oddExpandBlocks_cons]
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
      cases t with
      | nil =>
        simp
      | cons y s =>
        have htlast : (y :: s).getLast? = some 1 := by simpa using hlast
        have hih := ih 0 ht htlast
        simp only [Nat.mul_zero, List.replicate_zero, List.nil_append] at hih
        rw [hih]
    · have htlast := tail_spec_of_two_cons_getLast?_one hlast
      have h2k : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [collapseTwosAux_cons_two, h2k, ih (k + 1) ht htlast, List.replicate_succ',
        List.append_assoc, List.singleton_append]

/-- Expanding after collapsing recovers any `{1, 2}`-list that is empty or ends in `1`. -/
theorem oddExpandBlocks_collapseTwosBlocks {l : List ℕ} (hl : ∀ b ∈ l, b = 1 ∨ b = 2)
    (hlast : l = [] ∨ l.getLast? = some 1) : oddExpandBlocks (collapseTwosBlocks l) = l := by
  rcases hlast with rfl | h1
  · simp
  · simpa [collapseTwosBlocks_def] using oddExpandBlocks_collapseTwosAux 0 hl h1

/-- Map a composition `c ∈ C_o(n)` (`n ≥ 2`) to `C_{12}(n)` by replacing each odd part `2k + 1`
with `k` parts `2` followed by `1`. -/
def oddToOneTwo {n : ℕ} (hn : 2 ≤ n) (c : OddComp n) : OneTwoComp n :=
  let hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
  let bLast := c.1.blocks.getLast hne
  let preBlocks := oddExpandBlocks c.1.blocks.dropLast ++ List.replicate (bLast / 2) 2
  have hoddDrop : ∀ b ∈ c.1.blocks.dropLast, Odd b :=
    fun b hb ↦ (isOddComposition_iff.mp c.2) b (List.mem_of_mem_dropLast hb)
  have hoddLast : Odd bLast := (isOddComposition_iff.mp c.2) bLast (List.getLast_mem hne)
  have hpre12 : ∀ x ∈ preBlocks, x = 1 ∨ x = 2 := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact mem_oddExpandBlocks_one_or_two _ hx1
    · exact Or.inr (List.eq_of_mem_replicate hx2)
  let pre : Composition (n - 1) :=
    compOfBlocks preBlocks
      (fun x hx ↦ by rcases hpre12 x hx with rfl | rfl <;> omega)
      (by
        have hconcat := congrArg List.sum (List.dropLast_concat_getLast hne)
        rw [List.sum_append, List.sum_singleton, c.1.blocks_sum] at hconcat
        rw [List.sum_append, sum_oddExpandBlocks hoddDrop, List.sum_replicate, smul_eq_mul]
        obtain ⟨k, hk⟩ := hoddLast
        change c.1.blocks.dropLast.sum + bLast = n at hconcat
        omega)
  have hpreComp12 : IsOneTwoComposition pre :=
    isOneTwoComposition_iff.mpr fun x hx ↦ by
      dsimp [pre] at hx
      rw [blocks_compOfBlocks] at hx
      exact hpre12 x hx
  ⟨(snocComp pre 1 Nat.one_pos).cast (by omega),
    (isOneTwoComposition_cast _ _).mpr
      (isOneTwoComposition_snocComp Nat.one_pos hpreComp12 (Or.inl rfl))⟩

/-- Block list of `oddToOneTwo hn c`. -/
@[simp]
theorem blocks_oddToOneTwo {n : ℕ} (hn : 2 ≤ n) (c : OddComp n) :
    (oddToOneTwo hn c).1.blocks = oddExpandBlocks c.1.blocks := by
  dsimp [oddToOneTwo]
  rw [Composition.cast_blocks, blocks_snocComp, blocks_compOfBlocks, List.append_assoc]
  have hsingle :
      List.replicate (c.1.blocks.getLast (blocks_ne_nil_of_pos (by omega) c.1) / 2) 2 ++ [1] =
        oddExpandBlocks [c.1.blocks.getLast (blocks_ne_nil_of_pos (by omega) c.1)] := by
    simp
  rw [hsingle, ← oddExpandBlocks_append, List.dropLast_concat_getLast]

/-- Every image of `oddToOneTwo` ends with part `1`. -/
theorem getLast?_oddToOneTwo {n : ℕ} (hn : 2 ≤ n) (c : OddComp n) :
    (oddToOneTwo hn c).1.blocks.getLast? = some 1 := by
  rw [blocks_oddToOneTwo]
  exact getLast?_oddExpandBlocks (blocks_ne_nil_of_pos (by omega) c.1)

/-- Inverse map on `{c ∈ C_{12}(n) | last c = 1}`: collapse each maximal run of `k` parts `2`
followed by `1` into the odd part `2k + 1`. -/
def oneTwoEndingOneToOdd {n : ℕ} (c : OneTwoComp n) (hlast : c.1.blocks.getLast? = some 1) :
    OddComp n :=
  ⟨compOfBlocks (collapseTwosBlocks c.1.blocks)
      (fun b hb ↦ by
        obtain ⟨k, rfl⟩ := mem_collapseTwosBlocks_odd c.1.blocks hb
        omega)
      (by
        rw [sum_collapseTwosBlocks (isOneTwoComposition_iff.mp c.2) (Or.inr hlast),
          c.1.blocks_sum]),
    isOddComposition_iff.mpr fun b hb ↦ by
      rw [blocks_compOfBlocks] at hb
      exact mem_collapseTwosBlocks_odd c.1.blocks hb⟩

/-- Block list of `oneTwoEndingOneToOdd c hlast`. -/
@[simp]
theorem blocks_oneTwoEndingOneToOdd {n : ℕ} (c : OneTwoComp n)
    (hlast : c.1.blocks.getLast? = some 1) :
    (oneTwoEndingOneToOdd c hlast).1.blocks = collapseTwosBlocks c.1.blocks := by
  dsimp [oneTwoEndingOneToOdd]
  rw [blocks_compOfBlocks]

/-- `oneTwoEndingOneToOdd` is a left inverse to `oddToOneTwo`. -/
theorem oneTwoEndingOneToOdd_oddToOneTwo {n : ℕ} (hn : 2 ≤ n) (c : OddComp n) :
    oneTwoEndingOneToOdd (oddToOneTwo hn c) (getLast?_oddToOneTwo hn c) = c := by
  apply Subtype.ext
  apply Composition.ext
  rw [blocks_oneTwoEndingOneToOdd, blocks_oddToOneTwo]
  exact collapseTwosBlocks_oddExpandBlocks (isOddComposition_iff.mp c.2)

/-- `oneTwoEndingOneToOdd` is a right inverse to `oddToOneTwo`. -/
theorem oddToOneTwo_oneTwoEndingOneToOdd {n : ℕ} (hn : 2 ≤ n) (c : OneTwoComp n)
    (hlast : c.1.blocks.getLast? = some 1) :
    oddToOneTwo hn (oneTwoEndingOneToOdd c hlast) = c := by
  apply Subtype.ext
  apply Composition.ext
  rw [blocks_oddToOneTwo, blocks_oneTwoEndingOneToOdd]
  exact oddExpandBlocks_collapseTwosBlocks (isOneTwoComposition_iff.mp c.2) (Or.inr hlast)

/-! ### Theorem `\ref{newthm}`, numerical corollary, and non-disjointness -/

/-- Theorem `\ref{newthm}` (`CFCx2.tex:312-357`): for every `n ≥ 2`, there is an explicit
bijection `C_{\hat{1}}(n) ⊕ C_o(n) ≃ C_{12}(n)`. -/
def atLeastTwoSumOddEquiv {n : ℕ} (hn : 2 ≤ n) :
    AtLeastTwoComp n ⊕ OddComp n ≃ OneTwoComp n where
  toFun
    | Sum.inl c => atLeastTwoToOneTwo hn c
    | Sum.inr c => oddToOneTwo hn c
  invFun c :=
    let hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
    if h1 : c.1.blocks.getLast hne = 1 then
      let hlast : c.1.blocks.getLast? = some 1 :=
        (List.getLast?_eq_some_getLast hne).trans (congrArg some h1)
      Sum.inr (oneTwoEndingOneToOdd c hlast)
    else
      let h2 : c.1.blocks.getLast hne = 2 := by
        rcases (isOneTwoComposition_iff.mp c.2) _ (List.getLast_mem hne) with h | h
        · exact absurd h h1
        · exact h
      let hlast : c.1.blocks.getLast? = some 2 :=
        (List.getLast?_eq_some_getLast hne).trans (congrArg some h2)
      Sum.inl (oneTwoEndingTwoToAtLeastTwo hn c hlast)
  left_inv x := by
    rcases x with c | c
    · dsimp only
      split_ifs with h1
      · exfalso
        have hlast := getLast?_atLeastTwoToOneTwo hn c
        rw [List.getLast?_eq_some_getLast (blocks_ne_nil_of_pos (by omega) _), h1] at hlast
        simp at hlast
      · exact congrArg Sum.inl (oneTwoEndingTwoToAtLeastTwo_atLeastTwoToOneTwo hn c)
    · dsimp only
      split_ifs with h1
      · exact congrArg Sum.inr (oneTwoEndingOneToOdd_oddToOneTwo hn c)
      · exfalso
        have hlast := getLast?_oddToOneTwo hn c
        rw [List.getLast?_eq_some_getLast (blocks_ne_nil_of_pos (by omega) _)] at hlast
        exact h1 (Option.some.inj hlast)
  right_inv c := by
    dsimp only
    split_ifs with h1
    · exact oddToOneTwo_oneTwoEndingOneToOdd hn c _
    · exact atLeastTwoToOneTwo_oneTwoEndingTwoToAtLeastTwo hn c _

/-- Forward evaluation of `atLeastTwoSumOddEquiv` on the left summand `C_{\hat{1}}(n)`. -/
@[simp]
theorem atLeastTwoSumOddEquiv_inl {n : ℕ} (hn : 2 ≤ n) (c : AtLeastTwoComp n) :
    atLeastTwoSumOddEquiv hn (Sum.inl c) = atLeastTwoToOneTwo hn c := by
  rfl

/-- Forward evaluation of `atLeastTwoSumOddEquiv` on the right summand `C_o(n)`. -/
@[simp]
theorem atLeastTwoSumOddEquiv_inr {n : ℕ} (hn : 2 ≤ n) (c : OddComp n) :
    atLeastTwoSumOddEquiv hn (Sum.inr c) = oddToOneTwo hn c := by
  rfl

/-- Theorem `\ref{newthm}` in the source's direction: `C_{12}(n) ≃ C_{\hat{1}}(n) ⊕ C_o(n)` for
every `n ≥ 2`. -/
def oneTwoEquivAtLeastTwoSumOdd {n : ℕ} (hn : 2 ≤ n) :
    OneTwoComp n ≃ AtLeastTwoComp n ⊕ OddComp n :=
  (atLeastTwoSumOddEquiv hn).symm

/-- Definitional unfolding of `oneTwoEquivAtLeastTwoSumOdd`. -/
theorem oneTwoEquivAtLeastTwoSumOdd_def {n : ℕ} (hn : 2 ≤ n) :
    oneTwoEquivAtLeastTwoSumOdd hn = (atLeastTwoSumOddEquiv hn).symm := by
  rfl

/-- Symmetry relation between `oneTwoEquivAtLeastTwoSumOdd` and `atLeastTwoSumOddEquiv`. -/
@[simp]
theorem oneTwoEquivAtLeastTwoSumOdd_symm {n : ℕ} (hn : 2 ≤ n) :
    (oneTwoEquivAtLeastTwoSumOdd hn).symm = atLeastTwoSumOddEquiv hn := by
  rfl

/-- Inverse evaluation of `oneTwoEquivAtLeastTwoSumOdd` on images from `C_{\hat{1}}(n)`. -/
@[simp]
theorem oneTwoEquivAtLeastTwoSumOdd_atLeastTwoToOneTwo {n : ℕ} (hn : 2 ≤ n)
    (c : AtLeastTwoComp n) :
    oneTwoEquivAtLeastTwoSumOdd hn (atLeastTwoToOneTwo hn c) = Sum.inl c := by
  rw [oneTwoEquivAtLeastTwoSumOdd_def]
  exact (atLeastTwoSumOddEquiv hn).left_inv (Sum.inl c)

/-- Inverse evaluation of `oneTwoEquivAtLeastTwoSumOdd` on images from `C_o(n)`. -/
@[simp]
theorem oneTwoEquivAtLeastTwoSumOdd_oddToOneTwo {n : ℕ} (hn : 2 ≤ n) (c : OddComp n) :
    oneTwoEquivAtLeastTwoSumOdd hn (oddToOneTwo hn c) = Sum.inr c := by
  rw [oneTwoEquivAtLeastTwoSumOdd_def]
  exact (atLeastTwoSumOddEquiv hn).left_inv (Sum.inr c)

/-- Numerical identity `c_{12}(n) = c_{\hat{1}}(n) + c_o(n)` for all `n ≥ 2`, deduced directly
from `atLeastTwoSumOddEquiv`. -/
theorem c12_eq_chat1_add_codd {n : ℕ} (hn : 2 ≤ n) : c12 n = chat1 n + codd n := by
  rw [c12_eq_card_subtype, chat1_eq_card_subtype, codd_eq_card_subtype,
    ← Fintype.card_congr (atLeastTwoSumOddEquiv hn), Fintype.card_sum]

/-- Realization of the Fibonacci recurrence `F_{n + 1} = F_{n - 1} + F_n` (`n ≥ 2`) via the
bijection `c_{12}(n) = c_{\hat{1}}(n) + c_o(n)` and the counts `c_{12}(n) = F_{n + 1}`,
`c_{\hat{1}}(n) = F_{n - 1}`, and `c_o(n) = F_n`. -/
theorem fib_succ_eq_fib_pred_add_fib_via_bijection {n : ℕ} (hn : 2 ≤ n) :
    Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := by
  rw [← c12_eq_fib_succ n, ← card_atLeastTwoComps hn, ← card_oddComps (by omega),
    c12_eq_chat1_add_codd hn]

/-- Non-disjointness of `C_{\hat{1}}(n)` and `C_o(n)` (`CFCx2.tex:320`): for every odd `n ≥ 3`,
the single-part composition `(n)` belongs to `C_{\hat{1}}(n) ∩ C_o(n)`. -/
theorem single_mem_atLeastTwo_inter_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    Composition.single n (by omega) ∈ atLeastTwoComps n ∩ oddComps n := by
  rw [Finset.mem_inter, mem_atLeastTwoComps_iff, mem_oddComps_iff, isAtLeastTwoComposition_iff,
    isOddComposition_iff, Composition.single_blocks]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [List.mem_singleton] at hb
    omega
  · rw [List.mem_singleton] at hb
    rwa [hb]

/-- Concrete witness for non-disjointness at `n = 5`: `(5) ∈ C_{\hat{1}}(5) ∩ C_o(5)`. -/
theorem five_mem_atLeastTwo_inter_odd :
    Composition.single 5 (by decide) ∈ atLeastTwoComps 5 ∩ oddComps 5 :=
  single_mem_atLeastTwo_inter_odd (by decide) (by decide)

/-! ### Concrete Figure `\ref{newthmex}` (`n = 5`) checks -/

/-- Intermediate conjugates for the three elements of `C_{\hat{1}}(5)` in Figure `\ref{newthmex}`:
`(5)ᶜ = (1, 1, 1, 1, 1)`, `(3, 2)ᶜ = (1, 1, 2, 1)`, and `(2, 3)ᶜ = (1, 2, 1, 1)`. -/
theorem conjugate_five_examples :
    (conjugate (compOfBlocks (n := 5) [5] (by decide) (by decide))).blocks = [1, 1, 1, 1, 1] ∧
      (conjugate (compOfBlocks (n := 5) [3, 2] (by decide) (by decide))).blocks = [1, 1, 2, 1] ∧
      (conjugate (compOfBlocks (n := 5) [2, 3] (by decide) (by decide))).blocks =
        [1, 2, 1, 1] := by
  have h5 : conjugate (compOfBlocks (n := 5) [5] (by decide) (by decide)) =
      compOfBlocks (n := 5) [1, 1, 1, 1, 1] (by decide) (by decide) := by
    apply Composition.boundaries_injective 5
    rw [conjugate_def, Composition.boundaries_compl, compOfBlocks_def, compOfBlocks_def]
    decide
  have h32 : conjugate (compOfBlocks (n := 5) [3, 2] (by decide) (by decide)) =
      compOfBlocks (n := 5) [1, 1, 2, 1] (by decide) (by decide) := by
    apply Composition.boundaries_injective 5
    rw [conjugate_def, Composition.boundaries_compl, compOfBlocks_def, compOfBlocks_def]
    decide
  have h23 : conjugate (compOfBlocks (n := 5) [2, 3] (by decide) (by decide)) =
      compOfBlocks (n := 5) [1, 2, 1, 1] (by decide) (by decide) :=
    conjugate_two_three.2.1
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg Composition.blocks h5
  · simpa using congrArg Composition.blocks h32
  · simpa using congrArg Composition.blocks h23

/-- Upper half of Figure `\ref{newthmex}` (`n = 5`): explicit evaluations of `atLeastTwoToOneTwo`
on `(5)`, `(3, 2)`, and `(2, 3)`. -/
theorem atLeastTwoToOneTwo_five_examples :
    (atLeastTwoToOneTwo (n := 5) (by omega)
        ⟨compOfBlocks [5] (by decide) (by decide),
          by rw [isAtLeastTwoComposition_iff, blocks_compOfBlocks]; decide⟩).1.blocks =
      [1, 1, 1, 2] ∧
    (atLeastTwoToOneTwo (n := 5) (by omega)
        ⟨compOfBlocks [3, 2] (by decide) (by decide),
          by rw [isAtLeastTwoComposition_iff, blocks_compOfBlocks]; decide⟩).1.blocks =
      [1, 2, 2] ∧
    (atLeastTwoToOneTwo (n := 5) (by omega)
        ⟨compOfBlocks [2, 3] (by decide) (by decide),
          by rw [isAtLeastTwoComposition_iff, blocks_compOfBlocks]; decide⟩).1.blocks =
      [2, 1, 2] := by
  have hconj := conjugate_five_examples
  simp only [blocks_atLeastTwoToOneTwo, hconj.1, hconj.2.1, hconj.2.2]
  decide

/-- Lower half of Figure `\ref{newthmex}` (`n = 5`): explicit evaluations of `oddToOneTwo` on
`(5)`, `(3, 1, 1)`, `(1, 3, 1)`, `(1, 1, 3)`, and `(1, 1, 1, 1, 1)`. -/
theorem oddToOneTwo_five_examples :
    (oddToOneTwo (n := 5) (by omega)
        ⟨compOfBlocks [5] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩).1.blocks =
      [2, 2, 1] ∧
    (oddToOneTwo (n := 5) (by omega)
        ⟨compOfBlocks [3, 1, 1] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩).1.blocks =
      [2, 1, 1, 1] ∧
    (oddToOneTwo (n := 5) (by omega)
        ⟨compOfBlocks [1, 3, 1] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩).1.blocks =
      [1, 2, 1, 1] ∧
    (oddToOneTwo (n := 5) (by omega)
        ⟨compOfBlocks [1, 1, 3] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩).1.blocks =
      [1, 1, 2, 1] ∧
    (oddToOneTwo (n := 5) (by omega)
        ⟨compOfBlocks [1, 1, 1, 1, 1] (by decide) (by decide),
          by rw [isOddComposition_iff, blocks_compOfBlocks]; decide⟩).1.blocks =
      [1, 1, 1, 1, 1] := by
  simp only [blocks_oddToOneTwo, blocks_compOfBlocks]
  decide

end

end Papers.arxiv_2509_04493
