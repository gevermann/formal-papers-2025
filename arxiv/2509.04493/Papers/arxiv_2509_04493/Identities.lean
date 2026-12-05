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

public import Papers.arxiv_2509_04493.Enumeration
import Mathlib.Tactic.Ring

/-!
# Combinatorial Proofs of Fibonacci Identities

Formalizes the Section 4 combinatorial proofs of four classical Fibonacci identities from
*Classical Fibonacci compositions* (Brian Hopkins, `arXiv:2509.04493v1`) using odd-part
compositions `C_o(n)` and compositions with parts at least two `C_{\hat{1}}(n)`.

## Main declarations

* `oddTwoMulEquiv`, `sum_fib_two_mul_add_one`: bijection
  `C_o(2n) ≃ Σ k : Fin n, C_o(2k + 1)` (`n ≥ 1`) proving
  `F_1 + F_3 + ⋯ + F_{2n - 1} = F_{2n}`.
* `oddTwoMulAddOneEquiv`, `one_add_sum_fib_two_mul_add_two`, `sum_fib_two_mul_add_two`:
  bijection `C_o(2n + 1) ≃ Unit ⊕ Σ k : Fin n, C_o(2(k + 1))` proving
  `F_2 + F_4 + ⋯ + F_{2n} = F_{2n + 1} - 1`.
* `atLeastTwoThreeMulAddOneEquiv`, `two_mul_sum_fib_three_mul_add_one`,
  `sum_fib_three_mul_add_one_eq_half`: bijection
  `C_{\hat{1}}(3n + 1) ≃ Bool × Σ k : Fin n, C_{\hat{1}}(3k + 2)` proving
  `2 (F_1 + F_4 + ⋯ + F_{3n - 2}) = F_{3n}` and its rational/field half-sum form.
* `atLeastTwoLengthEquiv`, `card_atLeastTwoComp_one_filter_length_eq_zero`,
  `card_atLeastTwoComp_filter_length_eq_choose`, `atLeastTwoLengthSigmaEquiv`,
  `atLeastTwoHalfLengthSigmaEquiv`, `sum_choose_eq_fib`, `sum_choose_half_eq_fib`:
  part-shifting bijection
  `{c ∈ C_{\hat{1}}(n + 1) // length c = k + 1} ≃ {c ∈ C(n - k) // length c = k + 1}` and
  combinatorial proof of the rising-diagonal binomial sum
  `∑ k, \binom{n - 1 - k}{k} = F_n`.

## Source correspondence

* Section 4 (`CFCx2.tex:276-279`), Equation `\ref{fodd}`: `oddTwoMulEquiv`,
  `blocks_oddTwoMulEquiv_symm`, `sum_fib_two_mul_add_one`.
* Section 4 (`CFCx2.tex:282-285`), Equation `\ref{feven}`: `oddTwoMulAddOneEquiv`,
  `blocks_oddTwoMulAddOneEquiv_symm_inl`, `blocks_oddTwoMulAddOneEquiv_symm_inr`,
  `one_add_sum_fib_two_mul_add_two`, `sum_fib_two_mul_add_two`.
* Section 4 (`CFCx2.tex:286-289`), Equation `\ref{fthrover}`:
  `atLeastTwoThreeMulAddOneEquiv`, `two_mul_sum_fib_three_mul_add_one`,
  `sum_fib_three_mul_add_one_eq_half`.
* Section 4 (`CFCx2.tex:291-294`), Equation `\ref{PasFib}`: `atLeastTwoLengthEquiv`,
  `blocks_atLeastTwoLengthEquiv`, `blocks_atLeastTwoLengthEquiv_symm`,
  `card_atLeastTwoComp_one_filter_length_eq_zero`,
  `card_atLeastTwoComp_filter_length_eq_choose`, `atLeastTwoLengthSigmaEquiv`,
  `atLeastTwoHalfLengthSigmaEquiv`, `sum_choose_eq_fib`, `sum_choose_half_eq_fib`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_04493

public section

/-! ### Private block-list and sigma helpers -/

private lemma mem_le_list_sum {b : ℕ} : ∀ {l : List ℕ}, b ∈ l → b ≤ l.sum
  | [], hb => by simp at hb
  | a :: t, hb => by
    rw [List.mem_cons] at hb
    rcases hb with rfl | ht
    · simp
    · have htail := mem_le_list_sum ht
      simp only [List.sum_cons]
      omega

private lemma mem_le_blocks_sum {n : ℕ} (c : Composition n) {b : ℕ} (hb : b ∈ c.blocks) :
    b ≤ n := by
  have hle := mem_le_list_sum hb
  rw [c.blocks_sum] at hle
  exact hle

private lemma eq_single_of_getLast_eq {n : ℕ} (hn : 1 ≤ n) (c : Composition n)
    (hlast : c.blocks.getLast (blocks_ne_nil_of_pos hn c) = n) :
    c = Composition.single n hn := by
  apply Composition.ext
  rw [Composition.single_blocks]
  have hne := blocks_ne_nil_of_pos hn c
  have hconcat := List.dropLast_concat_getLast hne
  have hsum := congrArg List.sum hconcat
  rw [List.sum_append, List.sum_singleton, hlast, c.blocks_sum] at hsum
  have hdrop_nil : c.blocks.dropLast = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun b hb ↦ ?_
    have hpos := c.blocks_pos (List.mem_of_mem_dropLast hb)
    have hle := mem_le_list_sum hb
    omega
  rw [hdrop_nil, List.nil_append, hlast] at hconcat
  exact hconcat.symm

private lemma sigma_comp_ext {ι : Type*} (f : ι → ℕ) (P : ∀ m, Composition m → Prop)
    {i j : ι} {x : { c : Composition (f i) // P (f i) c }}
    {y : { c : Composition (f j) // P (f j) c }}
    (hij : i = j) (hblocks : x.1.blocks = y.1.blocks) :
    (⟨i, x⟩ : Σ k, { c : Composition (f k) // P (f k) c }) = ⟨j, y⟩ := by
  subst hij
  exact congrArg (Sigma.mk i) (Subtype.ext (Composition.ext hblocks))

private lemma sigma_length_ext {n m : ℕ} {i j : Fin m}
    {x : { c : AtLeastTwoComp (n + 1) // c.1.length = i.1 + 1 }}
    {y : { c : AtLeastTwoComp (n + 1) // c.1.length = j.1 + 1 }}
    (hij : i = j) (hxy : x.1 = y.1) :
    (⟨i, x⟩ : Σ k : Fin m, { c : AtLeastTwoComp (n + 1) // c.1.length = k.1 + 1 }) = ⟨j, y⟩ := by
  subst hij
  exact congrArg (Sigma.mk i) (Subtype.ext hxy)

private lemma getLast_cast_snocComp {m n : ℕ} (hn : 1 ≤ n) (c : Composition m) (b : ℕ)
    (hb : 0 < b) (hsum : m + b = n) :
    ((snocComp c b hb).cast hsum).blocks.getLast (blocks_ne_nil_of_pos hn _) = b := by
  simp only [Composition.cast_blocks, blocks_snocComp, List.getLast_concat]

private lemma atLeastTwo_length_mul_two_le {m : ℕ} (c : AtLeastTwoComp m) :
    c.1.length * 2 ≤ m := by
  have hsum : ∑ _i : Fin c.1.length, 2 ≤ ∑ i : Fin c.1.length, c.1.blocksFun i :=
    Finset.sum_le_sum fun i _ ↦
      (isAtLeastTwoComposition_iff.mp c.2) (c.1.blocksFun i) (c.1.blocksFun_mem_blocks i)
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, c.1.sum_blocksFun] at hsum
  exact hsum

private lemma atLeastTwoComp_one_false (c : AtLeastTwoComp 1) : False := by
  have hle := atLeastTwo_length_mul_two_le c
  have hpos := c.1.length_pos_of_pos Nat.one_pos
  omega

private lemma atLeastTwoComp_two_eq (c : AtLeastTwoComp 2) :
    c.1 = Composition.single 2 (by decide) := by
  refine (Composition.eq_single_iff_length (by decide)).mpr ?_
  have hle := atLeastTwo_length_mul_two_le c
  have hpos := c.1.length_pos_of_pos (by decide : 0 < 2)
  omega

private lemma sum_map_sub_one :
    ∀ {l : List ℕ}, (∀ b ∈ l, 1 ≤ b) → (l.map (· - 1)).sum + l.length = l.sum
  | [], _ => by simp
  | a :: t, ht => by
    have ha : 1 ≤ a := ht a (by simp)
    have htail := sum_map_sub_one (fun b hb ↦ ht b (List.mem_cons_of_mem a hb))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma sum_map_add_one : ∀ (l : List ℕ), (l.map (· + 1)).sum = l.sum + l.length
  | [] => by simp
  | a :: t => by
    have htail := sum_map_add_one t
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-! ### Sum of odd-indexed Fibonacci numbers -/

/-- Combinatorial bijection `C_o(2n) ≃ Σ k : Fin n, C_o(2k + 1)` (`1 ≤ n`), classifying odd-part
compositions of `2n` by their final odd part `2(n - 1 - k) + 1`. -/
def oddTwoMulEquiv {n : ℕ} (hn : 1 ≤ n) :
    OddComp (2 * n) ≃ Σ k : Fin n, OddComp (2 * k + 1) where
  toFun c :=
    let hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
    let b := c.1.blocks.getLast hne
    have hodd : Odd b := (isOddComposition_iff.mp c.2) b (List.getLast_mem hne)
    have hpos : 0 < b := c.1.blocks_pos (List.getLast_mem hne)
    have hle : b ≤ 2 * n := mem_le_blocks_sum c.1 (List.getLast_mem hne)
    have hb_ne : b ≠ 2 * n := by
      intro heq
      rw [heq] at hodd
      exact (Nat.not_odd_iff_even.mpr (even_two_mul n)) hodd
    have hb_lt : b / 2 < n := by
      obtain ⟨j, hj⟩ := hodd
      omega
    let k : Fin n := ⟨n - 1 - b / 2, by omega⟩
    let hlast : c.1.blocks.getLast? = some b := List.getLast?_eq_some_getLast hne
    have hsum : 2 * n - b = 2 * k.1 + 1 := by
      obtain ⟨j, hj⟩ := hodd
      dsimp [k]
      omega
    ⟨k, ⟨(dropLastOfLastEq c.1 hlast).cast hsum,
      (isOddComposition_cast _ hsum).mpr (isOddComposition_dropLastOfLastEq c.2 hlast)⟩⟩
  invFun x :=
    let b := 2 * (n - 1 - x.1.1) + 1
    have hsum : 2 * x.1.1 + 1 + b = 2 * n := by
      have hk := x.1.isLt
      dsimp [b]
      omega
    ⟨(snocComp x.2.1 b (by omega)).cast hsum,
      (isOddComposition_cast _ hsum).mpr
        (isOddComposition_snocComp (by omega) x.2.2 ⟨n - 1 - x.1.1, rfl⟩)⟩
  left_inv c := by
    dsimp only
    apply Subtype.ext
    apply Composition.ext
    have hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
    have hodd : Odd (c.1.blocks.getLast hne) :=
      (isOddComposition_iff.mp c.2) _ (List.getLast_mem hne)
    have hle : c.1.blocks.getLast hne ≤ 2 * n := mem_le_blocks_sum c.1 (List.getLast_mem hne)
    have hb_ne : c.1.blocks.getLast hne ≠ 2 * n := by
      intro heq
      rw [heq] at hodd
      exact (Nat.not_odd_iff_even.mpr (even_two_mul n)) hodd
    have hlast_eq : 2 * (n - 1 - (n - 1 - c.1.blocks.getLast hne / 2)) + 1 =
        c.1.blocks.getLast hne := by
      obtain ⟨j, hj⟩ := hodd
      omega
    rw [Composition.cast_blocks, blocks_snocComp, Composition.cast_blocks,
      blocks_dropLastOfLastEq, hlast_eq]
    exact List.dropLast_concat_getLast hne
  right_inv x := by
    rcases x with ⟨k, c⟩
    dsimp only
    have hk := k.isLt
    refine sigma_comp_ext (fun k : Fin n ↦ 2 * k.1 + 1) (fun _ ↦ IsOddComposition)
      (Fin.ext ?_) ?_
    · dsimp only
      simp only [Composition.cast_blocks, blocks_snocComp, List.getLast_concat]
      omega
    · simp only [Composition.cast_blocks, blocks_dropLastOfLastEq, blocks_snocComp,
        List.dropLast_concat]

/-- Block list of `(oddTwoMulEquiv hn).symm ⟨k, c⟩`. -/
@[simp]
theorem blocks_oddTwoMulEquiv_symm {n : ℕ} (hn : 1 ≤ n) (k : Fin n)
    (c : OddComp (2 * k + 1)) :
    ((oddTwoMulEquiv hn).symm ⟨k, c⟩).1.blocks = c.1.blocks ++ [2 * (n - 1 - k.1) + 1] := by
  dsimp [oddTwoMulEquiv]
  rw [Composition.cast_blocks, blocks_snocComp]

/-- Sum of odd-indexed Fibonacci numbers: `∑ k < n, F_{2k + 1} = F_{2n}`. -/
theorem sum_fib_two_mul_add_one (n : ℕ) :
    ∑ k ∈ Finset.range n, Nat.fib (2 * k + 1) = Nat.fib (2 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcard := Fintype.card_congr (oddTwoMulEquiv hn)
    rw [← codd_eq_card_subtype, card_oddComps (by omega), Fintype.card_sigma] at hcard
    have hsum : ∑ k : Fin n, Fintype.card (OddComp (2 * k.1 + 1)) =
        ∑ k ∈ Finset.range n, Nat.fib (2 * k + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ Nat.fib (2 * k + 1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← codd_eq_card_subtype, card_oddComps (by omega)]
    rw [hsum] at hcard
    exact hcard.symm

/-! ### Sum of even-indexed Fibonacci numbers -/

/-- Combinatorial bijection `C_o(2n + 1) ≃ Unit ⊕ Σ k : Fin n, C_o(2(k + 1))`, isolating the
single-part composition `(2n + 1)` and classifying remaining compositions by their final odd part
`2(n - 1 - k) + 1`. -/
def oddTwoMulAddOneEquiv (n : ℕ) :
    OddComp (2 * n + 1) ≃ Unit ⊕ Σ k : Fin n, OddComp (2 * (k + 1)) where
  toFun c :=
    let hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
    let b := c.1.blocks.getLast hne
    if hb : b = 2 * n + 1 then
      Sum.inl ()
    else
      have hodd : Odd b := (isOddComposition_iff.mp c.2) b (List.getLast_mem hne)
      have hpos : 0 < b := c.1.blocks_pos (List.getLast_mem hne)
      have hle : b ≤ 2 * n + 1 := mem_le_blocks_sum c.1 (List.getLast_mem hne)
      have hb_lt : b / 2 < n := by
        obtain ⟨j, hj⟩ := hodd
        omega
      let k : Fin n := ⟨n - 1 - b / 2, by omega⟩
      let hlast : c.1.blocks.getLast? = some b := List.getLast?_eq_some_getLast hne
      have hsum : 2 * n + 1 - b = 2 * (k.1 + 1) := by
        obtain ⟨j, hj⟩ := hodd
        dsimp [k]
        omega
      Sum.inr ⟨k, ⟨(dropLastOfLastEq c.1 hlast).cast hsum,
        (isOddComposition_cast _ hsum).mpr (isOddComposition_dropLastOfLastEq c.2 hlast)⟩⟩
  invFun
    | Sum.inl () =>
      ⟨Composition.single (2 * n + 1) (by omega), by
        rw [isOddComposition_iff, Composition.single_blocks]
        intro b hb
        rw [List.mem_singleton] at hb
        rw [hb]
        exact ⟨n, by omega⟩⟩
    | Sum.inr ⟨k, c⟩ =>
      let b := 2 * (n - 1 - k.1) + 1
      have hsum : 2 * (k.1 + 1) + b = 2 * n + 1 := by
        have hk := k.isLt
        dsimp [b]
        omega
      ⟨(snocComp c.1 b (by omega)).cast hsum,
        (isOddComposition_cast _ hsum).mpr
          (isOddComposition_snocComp (by omega) c.2 ⟨n - 1 - k.1, rfl⟩)⟩
  left_inv c := by
    dsimp only
    split_ifs with hb
    · apply Subtype.ext
      exact (eq_single_of_getLast_eq (by omega) c.1 hb).symm
    · apply Subtype.ext
      apply Composition.ext
      have hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
      have hodd : Odd (c.1.blocks.getLast hne) :=
        (isOddComposition_iff.mp c.2) _ (List.getLast_mem hne)
      have hle : c.1.blocks.getLast hne ≤ 2 * n + 1 := mem_le_blocks_sum c.1 (List.getLast_mem hne)
      have hlast_eq : 2 * (n - 1 - (n - 1 - c.1.blocks.getLast hne / 2)) + 1 =
          c.1.blocks.getLast hne := by
        obtain ⟨j, hj⟩ := hodd
        omega
      rw [Composition.cast_blocks, blocks_snocComp, Composition.cast_blocks,
        blocks_dropLastOfLastEq, hlast_eq]
      exact List.dropLast_concat_getLast hne
  right_inv x := by
    rcases x with ⟨⟩ | ⟨k, c⟩
    · dsimp only
      split_ifs with hb
      · rfl
      · exfalso
        apply hb
        simp only [Composition.single_blocks, List.getLast_singleton]
    · dsimp only
      have hk := k.isLt
      have hlast := getLast_cast_snocComp (by omega : 1 ≤ 2 * n + 1) c.1
        (2 * (n - 1 - k.1) + 1) (by omega) (by omega)
      split_ifs with hb
      · exfalso
        rw [hlast] at hb
        omega
      · apply congrArg Sum.inr
        refine sigma_comp_ext (fun k : Fin n ↦ 2 * (k.1 + 1)) (fun _ ↦ IsOddComposition)
          (Fin.ext ?_) ?_
        · dsimp only
          rw [hlast]
          omega
        · simp only [Composition.cast_blocks, blocks_dropLastOfLastEq, blocks_snocComp,
            List.dropLast_concat]

/-- Block list of `(oddTwoMulAddOneEquiv n).symm (Sum.inl ())`. -/
@[simp]
theorem blocks_oddTwoMulAddOneEquiv_symm_inl (n : ℕ) :
    ((oddTwoMulAddOneEquiv n).symm (Sum.inl ())).1.blocks = [2 * n + 1] := by
  dsimp [oddTwoMulAddOneEquiv]

/-- Block list of `(oddTwoMulAddOneEquiv n).symm (Sum.inr ⟨k, c⟩)`. -/
@[simp]
theorem blocks_oddTwoMulAddOneEquiv_symm_inr (n : ℕ) (k : Fin n)
    (c : OddComp (2 * (k + 1))) :
    ((oddTwoMulAddOneEquiv n).symm (Sum.inr ⟨k, c⟩)).1.blocks =
      c.1.blocks ++ [2 * (n - 1 - k.1) + 1] := by
  dsimp [oddTwoMulAddOneEquiv]
  rw [Composition.cast_blocks, blocks_snocComp]

/-- Additive form of the even-indexed Fibonacci sum identity:
`1 + ∑ k < n, F_{2(k + 1)} = F_{2n + 1}`. -/
theorem one_add_sum_fib_two_mul_add_two (n : ℕ) :
    1 + ∑ k ∈ Finset.range n, Nat.fib (2 * (k + 1)) = Nat.fib (2 * n + 1) := by
  have hcard := Fintype.card_congr (oddTwoMulAddOneEquiv n)
  rw [← codd_eq_card_subtype, card_oddComps (by omega), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sigma] at hcard
  have hsum : ∑ k : Fin n, Fintype.card (OddComp (2 * (k.1 + 1))) =
      ∑ k ∈ Finset.range n, Nat.fib (2 * (k + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ Nat.fib (2 * (k + 1)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← codd_eq_card_subtype, card_oddComps (by omega)]
  rw [hsum] at hcard
  exact hcard.symm

/-- Sum of even-indexed Fibonacci numbers: `∑ k < n, F_{2(k + 1)} = F_{2n + 1} - 1`. -/
theorem sum_fib_two_mul_add_two (n : ℕ) :
    ∑ k ∈ Finset.range n, Nat.fib (2 * (k + 1)) = Nat.fib (2 * n + 1) - 1 := by
  have h := one_add_sum_fib_two_mul_add_two n
  omega

/-! ### Sum of every third Fibonacci number -/

private def atLeastTwoThreeMulAddOneFwd {n : ℕ} (hn : 1 ≤ n)
    (c : AtLeastTwoComp (3 * n + 1)) :
    Bool × Σ k : Fin n, AtLeastTwoComp (3 * k + 2) :=
  let hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
  let b := c.1.blocks.getLast hne
  have hb2 : 2 ≤ b := (isAtLeastTwoComposition_iff.mp c.2) b (List.getLast_mem hne)
  have hble : b ≤ 3 * n + 1 := mem_le_blocks_sum c.1 (List.getLast_mem hne)
  let hlast : c.1.blocks.getLast? = some b := List.getLast?_eq_some_getLast hne
  if hmod2 : b % 3 = 2 then
    let k : Fin n := ⟨n - 1 - b / 3, by omega⟩
    let c' : AtLeastTwoComp (3 * k.1 + 2) :=
      ⟨(dropLastOfLastEq c.1 hlast).cast (by dsimp [k]; omega),
        (isAtLeastTwoComposition_cast _ _).mpr
          (isAtLeastTwoComposition_dropLastOfLastEq c.2 hlast)⟩
    (false, ⟨k, c'⟩)
  else if hfull : b = 3 * n + 1 then
    let c2 : AtLeastTwoComp (3 * (⟨0, hn⟩ : Fin n).1 + 2) :=
      ⟨Composition.single 2 (by decide), by
        rw [isAtLeastTwoComposition_iff, Composition.single_blocks]
        simp⟩
    (true, ⟨⟨0, hn⟩, c2⟩)
  else if hmod0 : b % 3 = 0 then
    have hb_ne : b ≠ 3 * n := by
      intro heq
      exact atLeastTwoComp_one_false
        ⟨(dropLastOfLastEq c.1 hlast).cast (by omega),
          (isAtLeastTwoComposition_cast _ _).mpr
            (isAtLeastTwoComposition_dropLastOfLastEq c.2 hlast)⟩
    let k : Fin n := ⟨n - b / 3, by omega⟩
    let c' : AtLeastTwoComp ((3 * k.1 + 2) - 1) :=
      ⟨(dropLastOfLastEq c.1 hlast).cast (by dsimp [k]; omega),
        (isAtLeastTwoComposition_cast _ _).mpr
          (isAtLeastTwoComposition_dropLastOfLastEq c.2 hlast)⟩
    (true, ⟨k, atLeastTwoRecurrenceEquiv (by dsimp [k]; omega : 4 ≤ 3 * k.1 + 2) (Sum.inl c')⟩)
  else
    let k : Fin n := ⟨n - b / 3, by omega⟩
    let c' : AtLeastTwoComp ((3 * k.1 + 2) - 2) :=
      ⟨(dropLastOfLastEq c.1 hlast).cast (by dsimp [k]; omega),
        (isAtLeastTwoComposition_cast _ _).mpr
          (isAtLeastTwoComposition_dropLastOfLastEq c.2 hlast)⟩
    (true, ⟨k, atLeastTwoRecurrenceEquiv (by dsimp [k]; omega : 4 ≤ 3 * k.1 + 2) (Sum.inr c')⟩)

private def atLeastTwoThreeMulAddOneBwd {n : ℕ} (hn : 1 ≤ n)
    (x : Bool × Σ k : Fin n, AtLeastTwoComp (3 * k + 2)) :
    AtLeastTwoComp (3 * n + 1) :=
  match x with
  | (false, ⟨k, c'⟩) =>
    let b := 3 * (n - 1 - k.1) + 2
    have hsum : 3 * k.1 + 2 + b = 3 * n + 1 := by
      have hk := k.isLt
      dsimp [b]
      omega
    ⟨(snocComp c'.1 b (by omega)).cast hsum,
      (isAtLeastTwoComposition_cast _ hsum).mpr
        (isAtLeastTwoComposition_snocComp (by omega) c'.2 (by dsimp [b]; omega))⟩
  | (true, ⟨k, c'⟩) =>
    if hk0 : k.1 = 0 then
      ⟨Composition.single (3 * n + 1) (by omega), by
        rw [isAtLeastTwoComposition_iff, Composition.single_blocks]
        intro b hb
        rw [List.mem_singleton] at hb
        omega⟩
    else
      match (atLeastTwoRecurrenceEquiv (by omega : 4 ≤ 3 * k.1 + 2)).symm c' with
      | Sum.inl c'' =>
        let b := 3 * (n - k.1)
        have hsum : 3 * k.1 + 2 - 1 + b = 3 * n + 1 := by
          have hk := k.isLt
          dsimp [b]
          omega
        ⟨(snocComp c''.1 b (by omega)).cast hsum,
          (isAtLeastTwoComposition_cast _ hsum).mpr
            (isAtLeastTwoComposition_snocComp (by omega) c''.2 (by dsimp [b]; omega))⟩
      | Sum.inr c'' =>
        let b := 3 * (n - k.1) + 1
        have hsum : 3 * k.1 + 2 - 2 + b = 3 * n + 1 := by
          have hk := k.isLt
          dsimp [b]
          omega
        ⟨(snocComp c''.1 b (by omega)).cast hsum,
          (isAtLeastTwoComposition_cast _ hsum).mpr
            (isAtLeastTwoComposition_snocComp (by omega) c''.2 (by dsimp [b]; omega))⟩

private lemma atLeastTwoThreeMulAddOne_left_inv {n : ℕ} (hn : 1 ≤ n)
    (c : AtLeastTwoComp (3 * n + 1)) :
    atLeastTwoThreeMulAddOneBwd hn (atLeastTwoThreeMulAddOneFwd hn c) = c := by
  dsimp only [atLeastTwoThreeMulAddOneFwd]
  have hne : c.1.blocks ≠ [] := blocks_ne_nil_of_pos (by omega) c.1
  have hb2 : 2 ≤ c.1.blocks.getLast hne :=
    (isAtLeastTwoComposition_iff.mp c.2) _ (List.getLast_mem hne)
  have hble : c.1.blocks.getLast hne ≤ 3 * n + 1 :=
    mem_le_blocks_sum c.1 (List.getLast_mem hne)
  split_ifs with hmod2 hfull hmod0
  · apply Subtype.ext
    apply Composition.ext
    dsimp only [atLeastTwoThreeMulAddOneBwd]
    have hlast_eq : 3 * (n - 1 - (n - 1 - c.1.blocks.getLast hne / 3)) + 2 =
        c.1.blocks.getLast hne := by
      omega
    rw [Composition.cast_blocks, blocks_snocComp, Composition.cast_blocks,
      blocks_dropLastOfLastEq, hlast_eq]
    exact List.dropLast_concat_getLast hne
  · apply Subtype.ext
    dsimp only [atLeastTwoThreeMulAddOneBwd]
    simp only [↓reduceDIte]
    exact (eq_single_of_getLast_eq (by omega) c.1 hfull).symm
  · have hb_ne : c.1.blocks.getLast hne ≠ 3 * n := by
      intro heq
      let hlast : c.1.blocks.getLast? = some (c.1.blocks.getLast hne) :=
        List.getLast?_eq_some_getLast hne
      exact atLeastTwoComp_one_false
        ⟨(dropLastOfLastEq c.1 hlast).cast (by omega),
          (isAtLeastTwoComposition_cast _ _).mpr
            (isAtLeastTwoComposition_dropLastOfLastEq c.2 hlast)⟩
    have hk_ne : n - c.1.blocks.getLast hne / 3 ≠ 0 := by omega
    dsimp only [atLeastTwoThreeMulAddOneBwd]
    split_ifs with hk0
    · exfalso; exact hk_ne hk0
    · rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      apply Composition.ext
      have hlast_eq : 3 * (n - (n - c.1.blocks.getLast hne / 3)) = c.1.blocks.getLast hne := by
        omega
      rw [Composition.cast_blocks, blocks_snocComp, Composition.cast_blocks,
        blocks_dropLastOfLastEq, hlast_eq]
      exact List.dropLast_concat_getLast hne
  · have hk_ne : n - c.1.blocks.getLast hne / 3 ≠ 0 := by omega
    dsimp only [atLeastTwoThreeMulAddOneBwd]
    split_ifs with hk0
    · exfalso; exact hk_ne hk0
    · rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      apply Composition.ext
      have hlast_eq : 3 * (n - (n - c.1.blocks.getLast hne / 3)) + 1 =
          c.1.blocks.getLast hne := by
        omega
      rw [Composition.cast_blocks, blocks_snocComp, Composition.cast_blocks,
        blocks_dropLastOfLastEq, hlast_eq]
      exact List.dropLast_concat_getLast hne

private lemma atLeastTwoThreeMulAddOne_right_inv {n : ℕ} (hn : 1 ≤ n)
    (x : Bool × Σ k : Fin n, AtLeastTwoComp (3 * k + 2)) :
    atLeastTwoThreeMulAddOneFwd hn (atLeastTwoThreeMulAddOneBwd hn x) = x := by
  rcases x with ⟨flag, ⟨k, c'⟩⟩
  have hk := k.isLt
  cases flag
  · dsimp only [atLeastTwoThreeMulAddOneBwd, atLeastTwoThreeMulAddOneFwd]
    have hlast := getLast_cast_snocComp (by omega : 1 ≤ 3 * n + 1) c'.1
      (3 * (n - 1 - k.1) + 2) (by omega) (by omega)
    split_ifs with hmod2 hfull hmod0
    · refine Prod.ext rfl ?_
      refine sigma_comp_ext (fun k : Fin n ↦ 3 * k.1 + 2) (fun _ ↦ IsAtLeastTwoComposition)
        (Fin.ext ?_) ?_
      · dsimp only
        rw [hlast]
        omega
      · simp only [Composition.cast_blocks, blocks_dropLastOfLastEq, blocks_snocComp,
          List.dropLast_concat]
    · exfalso; rw [hlast] at hmod2; omega
    · exfalso; rw [hlast] at hmod2; omega
    · exfalso; rw [hlast] at hmod2; omega
  · dsimp only [atLeastTwoThreeMulAddOneBwd]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceDIte]
      dsimp only [atLeastTwoThreeMulAddOneFwd]
      have hlast : (Composition.single (3 * n + 1) (by omega)).blocks.getLast
          (blocks_ne_nil_of_pos (by omega) _) = 3 * n + 1 := by
        simp only [Composition.single_blocks, List.getLast_singleton]
      split_ifs with hmod2
      · exfalso; rw [hlast] at hmod2; omega
      · refine Prod.ext rfl ?_
        refine sigma_comp_ext (fun k : Fin n ↦ 3 * k.1 + 2) (fun _ ↦ IsAtLeastTwoComposition)
          (Fin.ext hk0.symm) ?_
        have heq := atLeastTwoComp_two_eq
          ⟨c'.1.cast (by omega), (isAtLeastTwoComposition_cast _ _).mpr c'.2⟩
        have hblocks : c'.1.blocks = [2] := by
          simpa using congrArg Composition.blocks heq
        rw [hblocks]
        rfl
    · simp only [hk0, ↓reduceDIte]
      have h4 : 4 ≤ 3 * k.1 + 2 := by omega
      cases hx : (atLeastTwoRecurrenceEquiv h4).symm c' with
      | inl c'' =>
        have hc'_eq : c' = atLeastTwoRecurrenceEquiv h4 (Sum.inl c'') := by
          rw [← hx, Equiv.apply_symm_apply]
        dsimp only [atLeastTwoThreeMulAddOneFwd]
        have hlast := getLast_cast_snocComp (by omega : 1 ≤ 3 * n + 1) c''.1
          (3 * (n - k.1)) (by omega) (by omega)
        split_ifs with hmod2 hfull hmod0
        · exfalso; rw [hlast] at hmod2; omega
        · exfalso; rw [hlast] at hfull; omega
        · refine Prod.ext rfl ?_
          refine sigma_comp_ext (fun k : Fin n ↦ 3 * k.1 + 2) (fun _ ↦ IsAtLeastTwoComposition)
            (Fin.ext ?_) ?_
          · dsimp only
            rw [hlast]
            omega
          · rw [hc'_eq, blocks_atLeastTwoRecurrenceEquiv_inl, blocks_atLeastTwoRecurrenceEquiv_inl]
            have hblk : ∀ {l₁ l₂ : List ℕ} (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
                l₁.dropLast ++ [l₁.getLast h₁ + 1] = l₂.dropLast ++ [l₂.getLast h₂ + 1] := by
              intro l₁ l₂ h h₁ h₂
              subst h
              rfl
            refine hblk ?_ _ _
            simp only [Composition.cast_blocks, blocks_dropLastOfLastEq, blocks_snocComp,
              List.dropLast_concat]
        · exfalso; rw [hlast] at hmod0; omega
      | inr c'' =>
        have hc'_eq : c' = atLeastTwoRecurrenceEquiv h4 (Sum.inr c'') := by
          rw [← hx, Equiv.apply_symm_apply]
        dsimp only [atLeastTwoThreeMulAddOneFwd]
        have hlast := getLast_cast_snocComp (by omega : 1 ≤ 3 * n + 1) c''.1
          (3 * (n - k.1) + 1) (by omega) (by omega)
        split_ifs with hmod2 hfull hmod0
        · exfalso; rw [hlast] at hmod2; omega
        · exfalso; rw [hlast] at hfull; omega
        · exfalso; rw [hlast] at hmod0; omega
        · refine Prod.ext rfl ?_
          refine sigma_comp_ext (fun k : Fin n ↦ 3 * k.1 + 2) (fun _ ↦ IsAtLeastTwoComposition)
            (Fin.ext ?_) ?_
          · dsimp only
            rw [hlast]
            omega
          · rw [hc'_eq, blocks_atLeastTwoRecurrenceEquiv_inr, blocks_atLeastTwoRecurrenceEquiv_inr]
            refine congrArg (· ++ [2]) ?_
            simp only [Composition.cast_blocks, blocks_dropLastOfLastEq, blocks_snocComp,
              List.dropLast_concat]

/-- Combinatorial bijection `C_{\hat{1}}(3n + 1) ≃ Bool × Σ k : Fin n, C_{\hat{1}}(3k + 2)`,
pairing final parts congruent to `2 (mod 3)` (`false`) against final parts congruent to `0` or
`1 (mod 3)` (`true`) via Cayley's recurrence `atLeastTwoRecurrenceEquiv`. -/
def atLeastTwoThreeMulAddOneEquiv (n : ℕ) :
    AtLeastTwoComp (3 * n + 1) ≃ Bool × Σ k : Fin n, AtLeastTwoComp (3 * k + 2) :=
  if hn : 1 ≤ n then
    { toFun := atLeastTwoThreeMulAddOneFwd hn
      invFun := atLeastTwoThreeMulAddOneBwd hn
      left_inv := atLeastTwoThreeMulAddOne_left_inv hn
      right_inv := atLeastTwoThreeMulAddOne_right_inv hn }
  else
    { toFun := fun c ↦ False.elim (atLeastTwoComp_one_false
        ⟨c.1.cast (by omega), (isAtLeastTwoComposition_cast _ _).mpr c.2⟩)
      invFun := fun x ↦ Fin.elim0 ⟨x.2.1.1, by omega⟩
      left_inv := fun c ↦ False.elim (atLeastTwoComp_one_false
        ⟨c.1.cast (by omega), (isAtLeastTwoComposition_cast _ _).mpr c.2⟩)
      right_inv := fun x ↦ Fin.elim0 ⟨x.2.1.1, by omega⟩ }

/-- Doubled sum of every third Fibonacci number: `2 * ∑ k < n, F_{3k + 1} = F_{3n}`. -/
theorem two_mul_sum_fib_three_mul_add_one (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, Nat.fib (3 * k + 1) = Nat.fib (3 * n) := by
  have hcard := Fintype.card_congr (atLeastTwoThreeMulAddOneEquiv n)
  rw [← chat1_eq_card_subtype, card_atLeastTwoComps_of_pos (by omega), Fintype.card_prod,
    Fintype.card_bool, Fintype.card_sigma] at hcard
  have hsum : ∑ k : Fin n, Fintype.card (AtLeastTwoComp (3 * k.1 + 2)) =
      ∑ k ∈ Finset.range n, Nat.fib (3 * k + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ Nat.fib (3 * k + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : 3 * k.1 + 2 - 1 = 3 * k.1 + 1 := by omega
    rw [← chat1_eq_card_subtype, card_atLeastTwoComps_of_pos (by omega), hsub]
  rw [hsum] at hcard
  simpa using hcard.symm

/-- Field form of the every-third-Fibonacci sum identity:
`∑ k < n, F_{3k + 1} = (1 / 2) * F_{3n}` over any characteristic-zero field. -/
theorem sum_fib_three_mul_add_one_eq_half {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range n, (Nat.fib (3 * k + 1) : K) = (1 / 2 : K) * (Nat.fib (3 * n) : K) := by
  have hcast := congrArg (Nat.cast (R := K)) (two_mul_sum_fib_three_mul_add_one n)
  push_cast at hcast
  have h2 : (2 : K) ≠ 0 := by simp
  apply mul_left_cancel₀ h2
  rw [hcast]
  ring

/-! ### Rising-diagonal binomial identity -/

/-- Part-shifting bijection between `(k + 1)`-part compositions in `C_{\hat{1}}(n + 1)` and
`(k + 1)`-part unrestricted compositions of `n - k`, subtracting `1` from each part forward and
adding `1` to each part backward. -/
def atLeastTwoLengthEquiv (n k : ℕ) :
    { c : AtLeastTwoComp (n + 1) // c.1.length = k + 1 } ≃
      { c : Composition (n - k) // c.length = k + 1 } where
  toFun x :=
    have hge1 : ∀ b ∈ x.1.1.blocks, 1 ≤ b := fun b hb ↦ by
      have hge2 := (isAtLeastTwoComposition_iff.mp x.1.2) b hb
      omega
    have hsum_map := sum_map_sub_one hge1
    have hlen : x.1.1.blocks.length = k + 1 := x.2
    have hsum : x.1.1.blocks.sum = n + 1 := x.1.1.blocks_sum
    ⟨compOfBlocks (x.1.1.blocks.map (· - 1))
      (fun b hb ↦ by
        rw [List.mem_map] at hb
        rcases hb with ⟨a, ha, rfl⟩
        have ha2 := (isAtLeastTwoComposition_iff.mp x.1.2) a ha
        omega)
      (by omega), by
      change (compOfBlocks _ _ _).blocks.length = k + 1
      rw [blocks_compOfBlocks, List.length_map, hlen]⟩
  invFun y :=
    have hle : k + 1 ≤ n - k := by
      have hlen_le := y.1.length_le
      omega
    have hlen : y.1.blocks.length = k + 1 := y.2
    have hsum : y.1.blocks.sum = n - k := y.1.blocks_sum
    have hsum_map := sum_map_add_one y.1.blocks
    ⟨⟨compOfBlocks (y.1.blocks.map (· + 1))
      (fun b hb ↦ by
        rw [List.mem_map] at hb
        rcases hb with ⟨a, ha, rfl⟩
        omega)
      (by omega), by
      rw [isAtLeastTwoComposition_iff, blocks_compOfBlocks]
      intro b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨a, ha, rfl⟩
      have ha1 := y.1.blocks_pos ha
      omega⟩, by
      change (compOfBlocks _ _ _).blocks.length = k + 1
      rw [blocks_compOfBlocks, List.length_map, hlen]⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Composition.ext
    dsimp only
    rw [blocks_compOfBlocks, blocks_compOfBlocks, List.map_map]
    nth_rw 2 [← List.map_id x.1.1.blocks]
    refine List.map_congr_left fun b hb ↦ ?_
    have hb2 := (isAtLeastTwoComposition_iff.mp x.1.2) b hb
    dsimp
    omega
  right_inv y := by
    apply Subtype.ext
    apply Composition.ext
    dsimp only
    rw [blocks_compOfBlocks, blocks_compOfBlocks, List.map_map]
    nth_rw 2 [← List.map_id y.1.blocks]
    refine List.map_congr_left fun b _ ↦ ?_
    simp

/-- Block list of `atLeastTwoLengthEquiv n k x`. -/
@[simp]
theorem blocks_atLeastTwoLengthEquiv (n k : ℕ)
    (x : { c : AtLeastTwoComp (n + 1) // c.1.length = k + 1 }) :
    (atLeastTwoLengthEquiv n k x).1.blocks = x.1.1.blocks.map (· - 1) := by
  dsimp [atLeastTwoLengthEquiv]
  rw [blocks_compOfBlocks]

/-- Block list of `(atLeastTwoLengthEquiv n k).symm y`. -/
@[simp]
theorem blocks_atLeastTwoLengthEquiv_symm (n k : ℕ)
    (y : { c : Composition (n - k) // c.length = k + 1 }) :
    ((atLeastTwoLengthEquiv n k).symm y).1.1.blocks = y.1.blocks.map (· + 1) := by
  dsimp [atLeastTwoLengthEquiv]
  rw [blocks_compOfBlocks]

/-- For `n = 0`, `C_{\hat{1}}(1)` is empty, so there are `0` compositions of any length `k + 1`.
-/
theorem card_atLeastTwoComp_one_filter_length_eq_zero (k : ℕ) :
    Fintype.card { c : AtLeastTwoComp 1 // c.1.length = k + 1 } = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ atLeastTwoComp_one_false x.1⟩

/-- Exact binomial count of `(k + 1)`-part compositions in `C_{\hat{1}}(n + 1)` for `1 ≤ n`:
`#{c ∈ C_{\hat{1}}(n + 1) | length c = k + 1} = \binom{n - 1 - k}{k}`. -/
theorem card_atLeastTwoComp_filter_length_eq_choose {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Fintype.card { c : AtLeastTwoComp (n + 1) // c.1.length = k + 1 } =
      (n - 1 - k).choose k := by
  rw [Fintype.card_congr (atLeastTwoLengthEquiv n k), Fintype.card_subtype,
    Composition.card_filter_length_eq]
  rcases lt_or_ge k n with hkn | hnk
  · have hne0 : n - k ≠ 0 := by omega
    have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [hne0, hk1, ↓reduceIte]
    have hsub : n - k - 1 = n - 1 - k := by omega
    have hksub : k + 1 - 1 = k := by omega
    rw [hsub, hksub]
  · have heq0 : n - k = 0 := by omega
    have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [heq0, hk1, ↓reduceIte]
    have hlt : n - 1 - k < k := by omega
    exact (Nat.choose_eq_zero_of_lt hlt).symm

/-- Decomposition of `C_{\hat{1}}(n + 1)` by number of parts (`k : Fin n`, corresponding to
length `k + 1`). -/
def atLeastTwoLengthSigmaEquiv (n : ℕ) :
    AtLeastTwoComp (n + 1) ≃ Σ k : Fin n, { c : AtLeastTwoComp (n + 1) // c.1.length = k.1 + 1 }
    where
  toFun c :=
    have hle := atLeastTwo_length_mul_two_le c
    have hpos := c.1.length_pos_of_pos (Nat.succ_pos n)
    ⟨⟨c.1.length - 1, by omega⟩, ⟨c, by dsimp; omega⟩⟩
  invFun x := x.2.1
  left_inv c := rfl
  right_inv x := by
    rcases x with ⟨k, ⟨c, hc⟩⟩
    exact sigma_length_ext (Fin.ext (by dsimp; omega)) rfl

/-- Sharp decomposition of `C_{\hat{1}}(n + 1)` by number of parts (`k : Fin ((n + 1) / 2)`),
reflecting `2 * length c ≤ n + 1`. -/
def atLeastTwoHalfLengthSigmaEquiv (n : ℕ) :
    AtLeastTwoComp (n + 1) ≃
      Σ k : Fin ((n + 1) / 2), { c : AtLeastTwoComp (n + 1) // c.1.length = k.1 + 1 } where
  toFun c :=
    have hle := atLeastTwo_length_mul_two_le c
    have hpos := c.1.length_pos_of_pos (Nat.succ_pos n)
    ⟨⟨c.1.length - 1, by omega⟩, ⟨c, by dsimp; omega⟩⟩
  invFun x := x.2.1
  left_inv c := rfl
  right_inv x := by
    rcases x with ⟨k, ⟨c, hc⟩⟩
    exact sigma_length_ext (Fin.ext (by dsimp; omega)) rfl

/-- Rising-diagonal binomial sum identity for Fibonacci numbers:
`∑ k < n, \binom{n - 1 - k}{k} = F_n`. -/
theorem sum_choose_eq_fib (n : ℕ) :
    ∑ k ∈ Finset.range n, (n - 1 - k).choose k = Nat.fib n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcard := Fintype.card_congr (atLeastTwoLengthSigmaEquiv n)
    rw [← chat1_eq_card_subtype, card_atLeastTwoComps_of_pos (by omega),
      Nat.add_sub_cancel, Fintype.card_sigma] at hcard
    have hsum :
        ∑ k : Fin n, Fintype.card { c : AtLeastTwoComp (n + 1) // c.1.length = k.1 + 1 } =
          ∑ k ∈ Finset.range n, (n - 1 - k).choose k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (n - 1 - k).choose k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact card_atLeastTwoComp_filter_length_eq_choose hn k.1
    rw [hsum] at hcard
    exact hcard.symm

/-- Truncated rising-diagonal binomial sum identity for Fibonacci numbers:
`∑ k < (n + 1) / 2, \binom{n - 1 - k}{k} = F_n`. -/
theorem sum_choose_half_eq_fib (n : ℕ) :
    ∑ k ∈ Finset.range ((n + 1) / 2), (n - 1 - k).choose k = Nat.fib n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcard := Fintype.card_congr (atLeastTwoHalfLengthSigmaEquiv n)
    rw [← chat1_eq_card_subtype, card_atLeastTwoComps_of_pos (by omega),
      Nat.add_sub_cancel, Fintype.card_sigma] at hcard
    have hsum :
        ∑ k : Fin ((n + 1) / 2),
            Fintype.card { c : AtLeastTwoComp (n + 1) // c.1.length = k.1 + 1 } =
          ∑ k ∈ Finset.range ((n + 1) / 2), (n - 1 - k).choose k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (n - 1 - k).choose k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact card_atLeastTwoComp_filter_length_eq_choose hn k.1
    rw [hsum] at hcard
    exact hcard.symm

end

end Papers.arxiv_2509_04493
