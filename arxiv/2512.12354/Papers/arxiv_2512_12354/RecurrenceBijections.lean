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

public import Papers.arxiv_2512_12354.LowerRecurrenceMaps
public import Papers.arxiv_2512_12354.LowerRecurrenceEval

/-!
# Section 3 Parity Bijections and Recurrence for Lower-Bounded Compositions

Formalizes the combinatorial parity bijections, linear recurrences, and small-`n` table
verification for lower-bounded Carlitz--Arndt compositions `CA_{\ge k}(n)` from Section 3 of
Brian Hopkins and Aram Tangboonduangjit, *"Arndt and Carlitz Compositions"*
(`ArndtCarlitz.tex`, `arXiv:2512.12354`):

- **Parity bijections and recurrence for `CA_{\ge k}(n)`**:
  `Papers.arxiv_2512_12354.lowerCarlitzArndtOddEquiv`,
  `Papers.arxiv_2512_12354.caLowerOddCount_succ_eq`,
  `Papers.arxiv_2512_12354.caLowerCount_le_succ`,
  `Papers.arxiv_2512_12354.lowerCarlitzArndtEvenSumEquiv` (`2 ≤ k`),
  `Papers.arxiv_2512_12354.caLowerEvenCount_add_rec` (`2 ≤ k`),
  `Papers.arxiv_2512_12354.lowerCarlitzArndtSumEquiv` (`2 ≤ k`),
  `Papers.arxiv_2512_12354.caLowerCount_rec_add`,
  `Papers.arxiv_2512_12354.caLowerCount_rec_int` (`1 ≤ k`),
  `Papers.arxiv_2512_12354.caLowerCount_gek_of_bij`, and
  `Papers.arxiv_2512_12354.lowerCarlitzArndtBij_table_k3_n10` (`19 + 19` pairs for
  `k = 3, n = 10`).

## Main declarations

- `Papers.arxiv_2512_12354.lowerCarlitzArndtOddEquiv`,
  `Papers.arxiv_2512_12354.caLowerOddCount_succ_eq`,
  `Papers.arxiv_2512_12354.caLowerCount_le_succ`.
- `Papers.arxiv_2512_12354.lowerCarlitzArndtEvenSumEquiv`,
  `Papers.arxiv_2512_12354.caLowerEvenCount_add_rec`,
  `Papers.arxiv_2512_12354.lowerCarlitzArndtSumEquiv`.
- `Papers.arxiv_2512_12354.caLowerCount_rec_add`,
  `Papers.arxiv_2512_12354.caLowerCount_rec_int`,
  `Papers.arxiv_2512_12354.caLowerCount_gek_of_bij`,
  `Papers.arxiv_2512_12354.lowerCarlitzArndtBij_table_k3_n10`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`):

- Section 3 (`\label{gek}`, `\eqref{gekodd}`, `\eqref{gekeven}`, Table `\label{tabgekbij2}`):
  `Papers.arxiv_2512_12354.lowerCarlitzArndtOddEquiv`,
  `Papers.arxiv_2512_12354.caLowerOddCount_succ_eq`,
  `Papers.arxiv_2512_12354.caLowerCount_le_succ`,
  `Papers.arxiv_2512_12354.lowerCarlitzArndtEvenSumEquiv`,
  `Papers.arxiv_2512_12354.caLowerEvenCount_add_rec`,
  `Papers.arxiv_2512_12354.lowerCarlitzArndtSumEquiv`,
  `Papers.arxiv_2512_12354.caLowerCount_rec_add`,
  `Papers.arxiv_2512_12354.caLowerCount_rec_int`,
  `Papers.arxiv_2512_12354.caLowerCount_gek_of_bij`,
  `Papers.arxiv_2512_12354.lowerCarlitzArndtBij_table_k3_n10`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

open Combinatorics
open scoped Finset

/-- Construct a `LowerCarlitzArndt k n` element from a positive list summing to `n`. -/
def mkLowerCarlitzArndt (k n : ℕ) (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x) (hsum : l.sum = n)
    (hrel : PairwiseEvenRel (diffGe k) l) : LowerCarlitzArndt k n :=
  ⟨⟨l, fun hx ↦ hpos _ hx, hsum⟩, (isLowerCarlitzArndt_iff k).mpr hrel⟩

/-! ### Section 3: Bijective recurrence and Table `k = 3, n = 10` for `CA_{\ge k}(n)` -/

/-- Bijection `CA^o_{\ge k}(n + 1) ≃ CA_{\ge k}(n)` for all `k`, removing `1` from the final
part. -/
def lowerCarlitzArndtOddEquiv (k n : ℕ) :
    LowerCarlitzArndtOdd k (n + 1) ≃ LowerCarlitzArndt k n where
  toFun c :=
    let res := oddPairwiseEquiv (diffGe k) n ⟨⟨c.1.1, (isLowerCarlitzArndt_iff k).mp c.1.2⟩, c.2⟩
    ⟨res.1, (isLowerCarlitzArndt_iff k).mpr res.2⟩
  invFun c :=
    let res := (oddPairwiseEquiv (diffGe k) n).symm ⟨c.1, (isLowerCarlitzArndt_iff k).mp c.2⟩
    ⟨⟨res.1.1, (isLowerCarlitzArndt_iff k).mpr res.1.2⟩, res.2⟩
  left_inv c := Subtype.ext (Subtype.ext (Composition.ext
    (oddIncLastList_oddDecLastList c.2 (fun _ h ↦ c.1.1.one_le_blocks h))))
  right_inv c := Subtype.ext (Composition.ext
    (oddDecLastList_oddIncLastList (fun _ h ↦ c.1.one_le_blocks h)))

@[simp] theorem lowerCarlitzArndtOddEquiv_apply_blocks (k n : ℕ)
    (c : LowerCarlitzArndtOdd k (n + 1)) :
    (lowerCarlitzArndtOddEquiv k n c).1.blocks = oddDecLastList c.1.1.blocks := by rfl

@[simp] theorem lowerCarlitzArndtOddEquiv_symm_apply_blocks (k n : ℕ)
    (c : LowerCarlitzArndt k n) :
    ((lowerCarlitzArndtOddEquiv k n).symm c).1.1.blocks = oddIncLastList c.1.blocks := by rfl

/-- Cardinality identity `ca^o_{\ge k}(n + 1) = ca_{\ge k}(n)`. -/
theorem caLowerOddCount_succ_eq (k n : ℕ) :
    caLowerOddCount k (n + 1) = caLowerCount k n := by
  rw [caLowerOddCount_def, caLowerCount_def, Fintype.card_congr (lowerCarlitzArndtOddEquiv k n)]

/-- Monotonicity `ca_{\ge k}(n) ≤ ca_{\ge k}(n + 1)`. -/
theorem caLowerCount_le_succ (k n : ℕ) :
    caLowerCount k n ≤ caLowerCount k (n + 1) := by
  rw [caLowerCount_eq_odd_add_even k (n + 1), caLowerOddCount_succ_eq k n]
  exact Nat.le_add_right _ _

/-- Bijection `CA^e_{\ge k}(n + k + 2) ⊕ CA_{\ge k}(n + k - 1) ≃ CA_{\ge k}(n + k) ⊕
(CA_{\ge k}(n) ⊕ CA_{\ge k}(n))` for `2 ≤ k`. -/
def lowerCarlitzArndtEvenSumEquiv {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    LowerCarlitzArndtEven k (n + k + 2) ⊕ LowerCarlitzArndt k (n + k - 1) ≃
      LowerCarlitzArndt k (n + k) ⊕ (LowerCarlitzArndt k n ⊕ LowerCarlitzArndt k n) where
  toFun x := match x with
    | Sum.inl c =>
      match lowerEvenEval (by omega : 1 ≤ k) c.1.1.blocks (ne_nil_of_sum_pos (by omega) c.1.1)
          c.2 (fun _ h ↦ c.1.1.one_le_blocks h) ((isLowerCarlitzArndt_iff k).mp c.1.2) with
      | Sum.inl ⟨r, hv⟩ => Sum.inl (mkLowerCarlitzArndt k (n + k) r hv.1
          (by have hs := hv.2.1; have hcs := c.1.1.blocks_sum; omega) hv.2.2)
      | Sum.inr ⟨r, hv⟩ => Sum.inr (Sum.inr (mkLowerCarlitzArndt k n r hv.1
          (by have hs := hv.2.1; have hcs := c.1.1.blocks_sum; omega) hv.2.2))
    | Sum.inr c =>
      match lowerPrevEval hk c.1.blocks (fun _ h ↦ c.1.one_le_blocks h)
          ((isLowerCarlitzArndt_iff k).mp c.2) with
      | Sum.inl ⟨r, hv⟩ => Sum.inl (mkLowerCarlitzArndt k (n + k) r hv.1
          (by have hs := hv.2.1; have hcs := c.1.blocks_sum; omega) hv.2.2)
      | Sum.inr ⟨r, hv⟩ => Sum.inr (Sum.inl (mkLowerCarlitzArndt k n r hv.1
          (by have hs := hv.2.1; have hcs := c.1.blocks_sum; omega) hv.2.2))
  invFun y := match y with
    | Sum.inl c =>
      match lowerFromInlEval (by omega : 1 ≤ k) c.1.blocks (ne_nil_of_sum_pos (by omega) c.1)
          (fun _ h ↦ c.1.one_le_blocks h) ((isLowerCarlitzArndt_iff k).mp c.2) with
      | Sum.inl ⟨r, hv⟩ => Sum.inl ⟨⟨⟨r, fun hx ↦ hv.1 _ hx,
          by have hs := hv.2.1; have hcs := c.1.blocks_sum; omega⟩,
          (isLowerCarlitzArndt_iff k).mpr hv.2.2.2⟩, hv.2.2.1⟩
      | Sum.inr ⟨r, hv⟩ => Sum.inr (mkLowerCarlitzArndt k (n + k - 1) r hv.1
          (by have hs := hv.2.1; have hcs := c.1.blocks_sum; omega) hv.2.2)
    | Sum.inr (Sum.inl c) =>
      let hval := lowerFromCopy1List_valid hk (fun _ h ↦ c.1.one_le_blocks h)
        ((isLowerCarlitzArndt_iff k).mp c.2)
      Sum.inr (mkLowerCarlitzArndt k (n + k - 1) (lowerFromCopy1List k c.1.blocks) hval.1
        (by rw [hval.2.1, c.1.blocks_sum]; omega) hval.2.2)
    | Sum.inr (Sum.inr c) =>
      let hval := lowerFromCopy2List_valid (fun _ h ↦ c.1.one_le_blocks h)
        ((isLowerCarlitzArndt_iff k).mp c.2)
      Sum.inl ⟨⟨⟨lowerFromCopy2List k c.1.blocks, fun hx ↦ hval.1 _ hx,
        by rw [hval.2.1, c.1.blocks_sum]⟩,
        (isLowerCarlitzArndt_iff k).mpr hval.2.2.2⟩, hval.2.2.1⟩
  left_inv x := by
    rcases x with c | c
    · have hinv := lowerEvenToSumList_left_inv (by omega : 1 ≤ k)
        (ne_nil_of_sum_pos (by omega) c.1.1) c.2 (fun _ h ↦ c.1.1.one_le_blocks h)
        ((isLowerCarlitzArndt_iff k).mp c.1.2)
      dsimp only; cases hres : lowerEvenToSumList k c.1.1.blocks with
      | inl r =>
        rw [hres] at hinv; rw [lowerEvenEval_eq_inl _ _ _ _ _ hres]
        dsimp only [mkLowerCarlitzArndt]
        rw [lowerFromInlEval_eq_inl _ _ _ _ hinv]
      | inr s =>
        rcases s with r | r
        · exfalso; exact lowerEven_not_inr_inl (by omega : 1 ≤ k)
            (ne_nil_of_sum_pos (by omega) c.1.1) c.2 (fun _ h ↦ c.1.1.one_le_blocks h)
            ((isLowerCarlitzArndt_iff k).mp c.1.2) hres
        · rw [hres] at hinv; rw [lowerEvenEval_eq_inr _ _ _ _ _ hres]
          exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Composition.ext hinv)))
    · have hinv := lowerPrevToSumList_left_inv hk (fun _ h ↦ c.1.one_le_blocks h)
        ((isLowerCarlitzArndt_iff k).mp c.2)
      dsimp only; cases hres : lowerPrevToSumList k c.1.blocks with
      | inl r =>
        rw [hres] at hinv; rw [lowerPrevEval_eq_inl _ _ _ hres]
        dsimp only [mkLowerCarlitzArndt]
        rw [lowerFromInlEval_eq_inr _ _ _ _ hinv]
      | inr s =>
        rcases s with r | r
        · rw [hres] at hinv; rw [lowerPrevEval_eq_inr _ _ _ hres]
          exact congrArg Sum.inr (Subtype.ext (Composition.ext hinv))
        · exfalso; exact lowerPrev_not_inr_inr hk (fun _ h ↦ c.1.one_le_blocks h)
            ((isLowerCarlitzArndt_iff k).mp c.2) hres
  right_inv y := by
    rcases y with c | c | c
    · have hinv := lowerFromInlList_right_inv (by omega : 1 ≤ k)
        (ne_nil_of_sum_pos (by omega) c.1) (fun _ h ↦ c.1.one_le_blocks h)
        ((isLowerCarlitzArndt_iff k).mp c.2)
      dsimp only; cases hres : lowerFromInlList k c.1.blocks with
      | inl r =>
        rw [hres] at hinv; rw [lowerFromInlEval_eq_inl _ _ _ _ hres]
        dsimp only [mkLowerCarlitzArndt]
        rw [lowerEvenEval_eq_inl _ _ _ _ _ hinv]
      | inr r =>
        rw [hres] at hinv; rw [lowerFromInlEval_eq_inr _ _ _ _ hres]
        dsimp only [mkLowerCarlitzArndt]
        rw [lowerPrevEval_eq_inl _ _ _ hinv]
    · have hinv := lowerFromCopy1List_right_inv hk (fun _ h ↦ c.1.one_le_blocks h)
      dsimp only [mkLowerCarlitzArndt]; rw [lowerPrevEval_eq_inr _ _ _ hinv]
    · have hinv := lowerFromCopy2List_right_inv (k := k) (fun _ h ↦ c.1.one_le_blocks h)
      dsimp only [mkLowerCarlitzArndt]; rw [lowerEvenEval_eq_inr _ _ _ _ _ hinv]

@[simp] theorem lowerCarlitzArndtEvenSumEquiv_apply_inl_blocks {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (c : LowerCarlitzArndtEven k (n + k + 2)) :
    mapLowerSumBlocks (lowerCarlitzArndtEvenSumEquiv hk n (Sum.inl c)) =
      lowerEvenToSumList k c.1.1.blocks := by
  dsimp only [lowerCarlitzArndtEvenSumEquiv]; rw [Equiv.coe_fn_mk]; dsimp only
  cases hres : lowerEvenToSumList k c.1.1.blocks with
  | inl _ => rw [lowerEvenEval_eq_inl _ _ _ _ _ hres, mapLowerSumBlocks_inl]; rfl
  | inr s =>
    rcases s with _ | _
    · exact False.elim (lowerEven_not_inr_inl (by omega : 1 ≤ k)
        (ne_nil_of_sum_pos (by omega) c.1.1) c.2 (fun _ h ↦ c.1.1.one_le_blocks h)
        ((isLowerCarlitzArndt_iff k).mp c.1.2) hres)
    · rw [lowerEvenEval_eq_inr _ _ _ _ _ hres, mapLowerSumBlocks_inr_inr]; rfl

@[simp] theorem lowerCarlitzArndtEvenSumEquiv_apply_inr_blocks {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (c : LowerCarlitzArndt k (n + k - 1)) :
    mapLowerSumBlocks (lowerCarlitzArndtEvenSumEquiv hk n (Sum.inr c)) =
      lowerPrevToSumList k c.1.blocks := by
  dsimp only [lowerCarlitzArndtEvenSumEquiv]; rw [Equiv.coe_fn_mk]; dsimp only
  cases hres : lowerPrevToSumList k c.1.blocks with
  | inl _ => rw [lowerPrevEval_eq_inl _ _ _ hres, mapLowerSumBlocks_inl]; rfl
  | inr s =>
    rcases s with _ | _
    · rw [lowerPrevEval_eq_inr _ _ _ hres, mapLowerSumBlocks_inr_inl]; rfl
    · exact False.elim (lowerPrev_not_inr_inr hk (fun _ h ↦ c.1.one_le_blocks h)
        ((isLowerCarlitzArndt_iff k).mp c.2) hres)

@[simp] theorem lowerCarlitzArndtEvenSumEquiv_symm_inr_inl_blocks {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (c : LowerCarlitzArndt k n) :
    ((lowerCarlitzArndtEvenSumEquiv hk n).symm (Sum.inr (Sum.inl c))).elim
      (fun x ↦ x.1.1.blocks) (fun x ↦ x.1.blocks) = lowerFromCopy1List k c.1.blocks := by rfl

@[simp] theorem lowerCarlitzArndtEvenSumEquiv_symm_inr_inr_blocks {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (c : LowerCarlitzArndt k n) :
    ((lowerCarlitzArndtEvenSumEquiv hk n).symm (Sum.inr (Sum.inr c))).elim
      (fun x ↦ x.1.1.blocks) (fun x ↦ x.1.blocks) = lowerFromCopy2List k c.1.blocks := by rfl

/-- Cardinality identity `ca^e_{\ge k}(n + k + 2) + ca_{\ge k}(n + k - 1) =
ca_{\ge k}(n + k) + 2 * ca_{\ge k}(n)` for `2 ≤ k`. -/
theorem caLowerEvenCount_add_rec {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    caLowerEvenCount k (n + k + 2) + caLowerCount k (n + k - 1) =
      caLowerCount k (n + k) + 2 * caLowerCount k n := by
  have hcard := Fintype.card_congr (lowerCarlitzArndtEvenSumEquiv hk n)
  simp only [Fintype.card_sum] at hcard
  rw [caLowerEvenCount_def, caLowerCount_def, caLowerCount_def, caLowerCount_def]; omega

/-- Combined bijective recurrence
`CA_{\ge k}(n + k + 2) ⊕ CA_{\ge k}(n + k - 1) ≃ CA_{\ge k}(n + k + 1) ⊕
(CA_{\ge k}(n + k) ⊕ (CA_{\ge k}(n) ⊕ CA_{\ge k}(n)))` for `2 ≤ k`. -/
def lowerCarlitzArndtSumEquiv {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    LowerCarlitzArndt k (n + k + 2) ⊕ LowerCarlitzArndt k (n + k - 1) ≃
      LowerCarlitzArndt k (n + k + 1) ⊕
        (LowerCarlitzArndt k (n + k) ⊕ (LowerCarlitzArndt k n ⊕ LowerCarlitzArndt k n)) :=
  ((lowerCarlitzArndtEquivOddSumEven k (n + k + 2)).sumCongr (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
      ((lowerCarlitzArndtOddEquiv k (n + k + 1)).sumCongr
        (lowerCarlitzArndtEvenSumEquiv hk n)))

@[simp] theorem lowerCarlitzArndtSumEquiv_apply {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (x : LowerCarlitzArndt k (n + k + 2) ⊕ LowerCarlitzArndt k (n + k - 1)) :
    lowerCarlitzArndtSumEquiv hk n x =
      ((lowerCarlitzArndtOddEquiv k (n + k + 1)).sumCongr (lowerCarlitzArndtEvenSumEquiv hk n))
        (Equiv.sumAssoc _ _ _
          (((lowerCarlitzArndtEquivOddSumEven k (n + k + 2)).sumCongr (Equiv.refl _)) x)) := by
  rfl

@[simp] theorem lowerCarlitzArndtSumEquiv_symm_apply {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (y : LowerCarlitzArndt k (n + k + 1) ⊕
      (LowerCarlitzArndt k (n + k) ⊕ (LowerCarlitzArndt k n ⊕ LowerCarlitzArndt k n))) :
    (lowerCarlitzArndtSumEquiv hk n).symm y =
      ((lowerCarlitzArndtEquivOddSumEven k (n + k + 2)).symm.sumCongr (Equiv.refl _))
        ((Equiv.sumAssoc _ _ _).symm
          (((lowerCarlitzArndtOddEquiv k (n + k + 1)).symm.sumCongr
            (lowerCarlitzArndtEvenSumEquiv hk n).symm) y)) := by rfl

/-- Additive recurrence for `ca_{\ge k}` valid for all `1 ≤ k`:
`ca_{\ge k}(n + k + 2) + ca_{\ge k}(n + k - 1) =
ca_{\ge k}(n + k + 1) + ca_{\ge k}(n + k) + 2 * ca_{\ge k}(n)`. -/
theorem caLowerCount_rec_add {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    caLowerCount k (n + k + 2) + caLowerCount k (n + k - 1) =
      caLowerCount k (n + k + 1) + caLowerCount k (n + k) + 2 * caLowerCount k n := by
  by_cases hk1 : k = 1
  · subst hk1; simp only [Nat.add_sub_cancel, caLowerCount_one_eq]
    have h := caCount_add_three n
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega]; omega
  · have hcard := Fintype.card_congr (lowerCarlitzArndtSumEquiv (by omega : 2 ≤ k) n)
    simp only [Fintype.card_sum] at hcard
    rw [caLowerCount_def, caLowerCount_def, caLowerCount_def, caLowerCount_def, caLowerCount_def]
    omega

/-- Subtracted integer recurrence for `ca_{\ge k}` valid for all `1 ≤ k` and `k + 2 ≤ m`:
`(ca_{\ge k}(m) : ℤ) = ca_{\ge k}(m - 1) + ca_{\ge k}(m - 2) - ca_{\ge k}(m - 3) +
2 * ca_{\ge k}(m - k - 2)`. -/
theorem caLowerCount_rec_int {k m : ℕ} (hk : 1 ≤ k) (hm : k + 2 ≤ m) :
    (caLowerCount k m : ℤ) =
      (caLowerCount k (m - 1) : ℤ) + caLowerCount k (m - 2) - caLowerCount k (m - 3) +
        2 * caLowerCount k (m - k - 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := caLowerCount_rec_add hk n
  rw [show n + (k + 2) = n + k + 2 by omega, show n + k + 2 - 1 = n + k + 1 by omega,
    show n + k + 2 - 2 = n + k by omega, show n + k + 2 - 3 = n + k - 1 by omega,
    show n + k + 2 - k - 2 = n by omega]; omega

/-- Full statement of `\label{gek}` proved combinatorially: initial values
`ca_{\ge k}(n) = 1` (`n ≤ k + 1`) and `ca_{\ge k}(k + 2) = 3` together with `caLowerCount_rec_int`.
-/
theorem caLowerCount_gek_of_bij {k : ℕ} (hk : 1 ≤ k) :
    (∀ n, n ≤ k + 1 → caLowerCount k n = 1) ∧ caLowerCount k (k + 2) = 3 ∧
      ∀ m, k + 2 ≤ m → (caLowerCount k m : ℤ) = (caLowerCount k (m - 1) : ℤ) +
        caLowerCount k (m - 2) - caLowerCount k (m - 3) + 2 * caLowerCount k (m - k - 2) :=
  ⟨fun _ hn ↦ caLowerCount_eq_one_of_le hn, caLowerCount_add_two hk,
    fun _ hm ↦ caLowerCount_rec_int hk hm⟩

private def isCA3 (n : ℕ) (a : List ℕ) : Prop :=
  (∀ x ∈ a, 1 ≤ x) ∧ a.sum = n ∧ PairwiseEvenRel (diffGe 3) a

private instance instDecidableIsCA3 (n : ℕ) (a : List ℕ) : Decidable (isCA3 n a) :=
  inferInstanceAs (Decidable ((∀ x ∈ a, 1 ≤ x) ∧ a.sum = n ∧ PairwiseEvenRel (diffGe 3) a))

private def boolPairLower10 : (List ℕ ⊕ List ℕ) × (List ℕ ⊕ (List ℕ ⊕ List ℕ)) → Bool
  | (Sum.inl a, Sum.inl b) =>
    decide (isCA3 10 a ∧ a.length % 2 = 0 ∧ lowerEvenToSumList 3 a = Sum.inl b ∧ isCA3 8 b)
  | (Sum.inl a, Sum.inr (Sum.inr b)) => decide (isCA3 10 a ∧ a.length % 2 = 0 ∧
      lowerEvenToSumList 3 a = Sum.inr (Sum.inr b) ∧ isCA3 5 b)
  | (Sum.inr a, Sum.inl b) => decide (isCA3 7 a ∧ lowerPrevToSumList 3 a = Sum.inl b ∧ isCA3 8 b)
  | (Sum.inr a, Sum.inr (Sum.inl b)) =>
    decide (isCA3 7 a ∧ lowerPrevToSumList 3 a = Sum.inr (Sum.inl b) ∧ isCA3 5 b)
  | _ => false

private theorem lowerEven_eq_of_map
    {x : LowerCarlitzArndtEven 3 10 ⊕ LowerCarlitzArndt 3 7}
    {y : LowerCarlitzArndt 3 8 ⊕ (LowerCarlitzArndt 3 5 ⊕ LowerCarlitzArndt 3 5)}
    (hm : mapLowerSumBlocks (lowerCarlitzArndtEvenSumEquiv (by decide : 2 ≤ 3) 5 x) =
      mapLowerSumBlocks y) :
    lowerCarlitzArndtEvenSumEquiv (by decide : 2 ≤ 3) 5 x = y := by
  cases he : lowerCarlitzArndtEvenSumEquiv (by decide : 2 ≤ 3) 5 x with
  | inl a => cases hy : y with
    | inl b =>
      rw [he, hy, mapLowerSumBlocks_inl, mapLowerSumBlocks_inl] at hm
      exact congrArg Sum.inl (Subtype.ext (Composition.ext (Sum.inl.inj hm)))
    | inr b =>
      rw [he, hy, mapLowerSumBlocks_inl] at hm
      rcases b with _ | _ <;> cases hm
  | inr a => cases hy : y with
    | inl b =>
      rw [he, hy, mapLowerSumBlocks_inl] at hm
      rcases a with _ | _ <;> cases hm
    | inr b =>
      rw [he, hy] at hm
      rcases a with _ | _ <;> rcases b with _ | _ <;>
        simp only [mapLowerSumBlocks_inr_inl, mapLowerSumBlocks_inr_inr] at hm
      · exact congrArg (Sum.inr ∘ Sum.inl)
          (Subtype.ext (Composition.ext (Sum.inl.inj (Sum.inr.inj hm))))
      · cases hm
      · cases hm
      · exact congrArg (Sum.inr ∘ Sum.inr)
          (Subtype.ext (Composition.ext (Sum.inr.inj (Sum.inr.inj hm))))

private lemma lowerEvenPair_witness {x : LowerCarlitzArndtEven 3 10 ⊕ LowerCarlitzArndt 3 7}
    {y : LowerCarlitzArndt 3 8 ⊕ (LowerCarlitzArndt 3 5 ⊕ LowerCarlitzArndt 3 5)}
    {p₁ : List ℕ ⊕ List ℕ} {p₂ : List ℕ ⊕ (List ℕ ⊕ List ℕ)}
    (hp₁ : x.map (fun a ↦ a.1.1.blocks) (fun a ↦ a.1.blocks) = p₁)
    (hp₂ : mapLowerSumBlocks y = p₂)
    (hm : mapLowerSumBlocks (lowerCarlitzArndtEvenSumEquiv (by decide : 2 ≤ 3) 5 x) =
      mapLowerSumBlocks y) :
    ∃ (x' : LowerCarlitzArndtEven 3 10 ⊕ LowerCarlitzArndt 3 7)
      (y' : LowerCarlitzArndt 3 8 ⊕ (LowerCarlitzArndt 3 5 ⊕ LowerCarlitzArndt 3 5)),
      x'.map (fun a ↦ a.1.1.blocks) (fun a ↦ a.1.blocks) = p₁ ∧
      mapLowerSumBlocks y' = p₂ ∧
      lowerCarlitzArndtEvenSumEquiv (by decide : 2 ≤ 3) 5 x' = y' ∧
      (lowerCarlitzArndtEvenSumEquiv (by decide : 2 ≤ 3) 5).symm y' = x' :=
  have hxy := lowerEven_eq_of_map hm
  ⟨x, y, hp₁, hp₂, hxy, by rw [← hxy, Equiv.symm_apply_apply]⟩

private theorem check_lowerEvenPair_k3_n10
    (p : (List ℕ ⊕ List ℕ) × (List ℕ ⊕ (List ℕ ⊕ List ℕ))) (hp : boolPairLower10 p = true) :
    ∃ (x : LowerCarlitzArndtEven 3 10 ⊕ LowerCarlitzArndt 3 7)
      (y : LowerCarlitzArndt 3 8 ⊕ (LowerCarlitzArndt 3 5 ⊕ LowerCarlitzArndt 3 5)),
      x.map (fun a ↦ a.1.1.blocks) (fun a ↦ a.1.blocks) = p.1 ∧
      mapLowerSumBlocks y = p.2 ∧ lowerCarlitzArndtEvenSumEquiv (by decide : 2 ≤ 3) 5 x = y ∧
      (lowerCarlitzArndtEvenSumEquiv (by decide : 2 ≤ 3) 5).symm y = x := by
  rcases p with ⟨r | r, s | s | s⟩ <;> simp only [boolPairLower10, decide_eq_true_eq] at hp
  · refine lowerEvenPair_witness
      (x := Sum.inl ⟨mkLowerCarlitzArndt 3 10 r hp.1.1 hp.1.2.1 hp.1.2.2, hp.2.1⟩)
      (y := Sum.inl (mkLowerCarlitzArndt 3 8 s hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2))
      rfl rfl ?_
    rw [lowerCarlitzArndtEvenSumEquiv_apply_inl_blocks, mapLowerSumBlocks_inl]
    simpa [mkLowerCarlitzArndt] using hp.2.2.1
  · simp at hp
  · refine lowerEvenPair_witness
      (x := Sum.inl ⟨mkLowerCarlitzArndt 3 10 r hp.1.1 hp.1.2.1 hp.1.2.2, hp.2.1⟩)
      (y := Sum.inr (Sum.inr
        (mkLowerCarlitzArndt 3 5 s hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2)))
      rfl rfl ?_
    rw [lowerCarlitzArndtEvenSumEquiv_apply_inl_blocks, mapLowerSumBlocks_inr_inr]
    simpa [mkLowerCarlitzArndt] using hp.2.2.1
  · refine lowerEvenPair_witness (x := Sum.inr (mkLowerCarlitzArndt 3 7 r hp.1.1 hp.1.2.1 hp.1.2.2))
      (y := Sum.inl (mkLowerCarlitzArndt 3 8 s hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2)) rfl rfl ?_
    rw [lowerCarlitzArndtEvenSumEquiv_apply_inr_blocks, mapLowerSumBlocks_inl]
    simpa [mkLowerCarlitzArndt] using hp.2.1
  · refine lowerEvenPair_witness (x := Sum.inr (mkLowerCarlitzArndt 3 7 r hp.1.1 hp.1.2.1 hp.1.2.2))
      (y := Sum.inr (Sum.inl (mkLowerCarlitzArndt 3 5 s hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2))) rfl rfl ?_
    rw [lowerCarlitzArndtEvenSumEquiv_apply_inr_blocks, mapLowerSumBlocks_inr_inl]
    simpa [mkLowerCarlitzArndt] using hp.2.1
  · simp at hp

private lemma caLowerStep_k3 (m a b c d e : ℕ) (hm : 5 ≤ m) (ha : caLowerCount 3 (m - 1) = a)
    (hb : caLowerCount 3 (m - 2) = b) (hc : caLowerCount 3 (m - 3) = c)
    (hd : caLowerCount 3 (m - 5) = d) (he : (e : ℤ) = a + b - c + 2 * d) :
    caLowerCount 3 m = e := by
  have h := caLowerCount_rec_int (k := 3) (m := m) (by decide) hm
  rw [show m - 3 - 2 = m - 5 by omega, ha, hb, hc, hd] at h; omega

/-- Verification of all `19` pairs of `CA^o_{\ge 3}(10) ≃ CA_{\ge 3}(9)` and all `19` pairs of
`CA^e_{\ge 3}(10) ⊕ CA_{\ge 3}(7) ≃ CA_{\ge 3}(8) ⊕ 2 CA_{\ge 3}(5)` under
`lowerCarlitzArndtOddEquiv` and `lowerCarlitzArndtEvenSumEquiv`. -/
theorem lowerCarlitzArndtBij_table_k3_n10 :
    let oddPairs : List (List ℕ × List ℕ) :=
      [([10], [9]), ([8, 1, 1], [8, 1]), ([7, 2, 1], [7, 2]), ([7, 1, 2], [7, 1, 1]),
       ([6, 3, 1], [6, 3]), ([6, 2, 2], [6, 2, 1]), ([6, 1, 3], [6, 1, 2]), ([5, 2, 3], [5, 2, 2]),
       ([5, 1, 4], [5, 1, 3]), ([4, 1, 5], [4, 1, 4]), ([3, 6, 1], [3, 6]), ([2, 7, 1], [2, 7]),
       ([2, 6, 2], [2, 6, 1]), ([2, 5, 3], [2, 5, 2]), ([1, 8, 1], [1, 8]), ([1, 7, 2], [1, 7, 1]),
       ([1, 6, 3], [1, 6, 2]), ([1, 5, 4], [1, 5, 3]), ([1, 4, 5], [1, 4, 4])]
    let evenPairs : List ((List ℕ ⊕ List ℕ) × (List ℕ ⊕ (List ℕ ⊕ List ℕ))) :=
      [(Sum.inl [9, 1], Sum.inl [8]), (Sum.inl [8, 2], Sum.inl [7, 1]),
       (Sum.inl [7, 3], Sum.inl [6, 2]), (Sum.inl [4, 1, 4, 1], Sum.inl [4, 1, 3]),
       (Sum.inl [4, 1, 1, 4], Sum.inr (Sum.inr [4, 1])), (Sum.inl [3, 7], Sum.inl [2, 6]),
       (Sum.inl [2, 8], Sum.inl [1, 7]), (Sum.inl [1, 9], Sum.inr (Sum.inr [5])),
       (Sum.inl [1, 4, 4, 1], Sum.inl [1, 4, 3]), (Sum.inl [1, 4, 1, 4], Sum.inr (Sum.inr [1, 4])),
       (Sum.inr [7], Sum.inr (Sum.inl [5])), (Sum.inr [6, 1], Sum.inl [6, 1, 1]),
       (Sum.inr [5, 2], Sum.inl [5, 2, 1]), (Sum.inr [5, 1, 1], Sum.inl [5, 1, 2]),
       (Sum.inr [4, 1, 2], Sum.inr (Sum.inl [4, 1])), (Sum.inr [2, 5], Sum.inl [2, 5, 1]),
       (Sum.inr [1, 6], Sum.inl [1, 6, 1]), (Sum.inr [1, 5, 1], Sum.inl [1, 5, 2]),
       (Sum.inr [1, 4, 2], Sum.inr (Sum.inl [1, 4]))]
    caLowerOddCount 3 10 = 19 ∧ caLowerEvenCount 3 10 = 10 ∧
      caLowerCount 3 9 = 19 ∧ caLowerCount 3 8 = 13 ∧ caLowerCount 3 7 = 9 ∧
      caLowerCount 3 5 = 3 ∧ caLowerCount 3 10 = 29 ∧
      (oddPairs.map Prod.fst).Nodup ∧ (evenPairs.map Prod.fst).Nodup ∧
      (∀ p ∈ oddPairs, ∃ (c : LowerCarlitzArndtOdd 3 10) (d : LowerCarlitzArndt 3 9),
        c.1.1.blocks = p.1 ∧ d.1.blocks = p.2 ∧ lowerCarlitzArndtOddEquiv 3 9 c = d ∧
        (lowerCarlitzArndtOddEquiv 3 9).symm d = c) ∧
      (∀ p ∈ evenPairs, ∃ (x : LowerCarlitzArndtEven 3 10 ⊕ LowerCarlitzArndt 3 7)
          (y : LowerCarlitzArndt 3 8 ⊕ (LowerCarlitzArndt 3 5 ⊕ LowerCarlitzArndt 3 5)),
          x.map (fun a ↦ a.1.1.blocks) (fun a ↦ a.1.blocks) = p.1 ∧ mapLowerSumBlocks y = p.2 ∧
          lowerCarlitzArndtEvenSumEquiv (by decide : 2 ≤ 3) 5 x = y ∧
          (lowerCarlitzArndtEvenSumEquiv (by decide : 2 ≤ 3) 5).symm y = x) := by
  intro oddPairs evenPairs
  rcases caLowerCount_table.2.1 with ⟨_, h2, h3, h4, h5, h6⟩
  have h7 := caLowerStep_k3 7 5 3 1 1 9 (by decide) h6 h5 h4 h2 (by decide)
  have h8 := caLowerStep_k3 8 9 5 3 1 13 (by decide) h7 h6 h5 h3 (by decide)
  have h9 := caLowerStep_k3 9 13 9 5 1 19 (by decide) h8 h7 h6 h4 (by decide)
  have h10 := caLowerStep_k3 10 19 13 9 3 29 (by decide) h9 h8 h7 h5 (by decide)
  have hodd_all : ∀ p ∈ oddPairs, isCA3 10 p.1 ∧ p.1.length % 2 = 1 ∧ isCA3 9 p.2 ∧
      oddDecLastList p.1 = p.2 ∧ oddIncLastList p.2 = p.1 := by decide
  refine ⟨by rw [caLowerOddCount_succ_eq 3 9, h9],
    by have hs := caLowerCount_eq_odd_add_even 3 10
       rw [caLowerOddCount_succ_eq 3 9, h9] at hs; omega,
    h9, h8, h7, h5, h10, by decide, by decide, fun p hp ↦ ?_, fun p hp ↦
      check_lowerEvenPair_k3_n10 p ((by decide : ∀ p ∈ evenPairs, boolPairLower10 p = true) p hp)⟩
  have h := hodd_all p hp
  exact ⟨⟨mkLowerCarlitzArndt 3 10 p.1 h.1.1 h.1.2.1 h.1.2.2, h.2.1⟩,
    mkLowerCarlitzArndt 3 9 p.2 h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2, rfl, rfl,
    Subtype.ext (Composition.ext h.2.2.2.1), Subtype.ext (Subtype.ext (Composition.ext h.2.2.2.2))⟩

end Papers.arxiv_2512_12354
