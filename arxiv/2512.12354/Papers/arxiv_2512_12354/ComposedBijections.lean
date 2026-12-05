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

public import Papers.arxiv_2512_12354.NoAdjOneBijection
public import Papers.arxiv_2512_12354.AuxiliaryBijections
public import Papers.arxiv_2512_12354.RecurrenceBijections

import Mathlib.Data.Fintype.Sum

/-!
# Composed Bijections and Restricted Pell Recurrence

Formalizes the two closing remarks of Section 3 of Brian Hopkins and Aram Tangboonduangjit,
*"Arndt and Carlitz Compositions"* (`ArndtCarlitz.tex`,
`arXiv:2512.12354`):

- **Direct and composed Section 3 bijections**:
  - `Papers.arxiv_2512_12354.noAdjOneEquivLowerOne :`
    `NoAdjOneComposition n ≃ LowerCarlitzArndt 1 n` identifying `C_{\widehat{1,1}}(n)` and
    `CA_{\ge 1}(n)` via `carlitzArndtEquivNoAdjOne` and `carlitzArndtEquivLowerOne`.
  - `Papers.arxiv_2512_12354.noAdjOneEquivLowerPellOne :`
    `NoAdjOneComposition n ≃ LowerPellComposition 1 n` composing `\label{without-11-bij}` with the
    `k = 1` case of `\label{aclowerP}`, together with count equalities and concrete examples
    (`Papers.arxiv_2512_12354.noAdjOneEquivLowerPellOne_examples`).
- **Restricted Pell recurrence (`p_{\ge k}(n)`)**:
  - `Papers.arxiv_2512_12354.lowerPellSumEquiv`: bijective recurrence for `P_{\ge k}(n)` (`2 ≤ k`)
    obtained by transporting `lowerCarlitzArndtSumEquiv` along `lowerCarlitzArndtEquivLowerPell`.
  - `Papers.arxiv_2512_12354.lowerPellCount_eq_one_of_le`,
    `Papers.arxiv_2512_12354.lowerPellCount_add_two`,
    `Papers.arxiv_2512_12354.lowerPellCount_rec_add`,
    `Papers.arxiv_2512_12354.lowerPellCount_rec_int`, and
    `Papers.arxiv_2512_12354.lowerPellCount_gek` (`1 ≤ k`).

## Main declarations

- `Papers.arxiv_2512_12354.noAdjOneEquivLowerOne`,
  `Papers.arxiv_2512_12354.noAdjOneCount_eq_caLowerCount_one`.
- `Papers.arxiv_2512_12354.noAdjOneEquivLowerPellOne`,
  `Papers.arxiv_2512_12354.noAdjOneCount_eq_lowerPellCount_one`,
  `Papers.arxiv_2512_12354.noAdjOneEquivLowerPellOne_examples`.
- `Papers.arxiv_2512_12354.lowerPellSumEquiv`,
  `Papers.arxiv_2512_12354.lowerPellCount_eq_one_of_le`,
  `Papers.arxiv_2512_12354.lowerPellCount_add_two`,
  `Papers.arxiv_2512_12354.lowerPellCount_rec_add`,
  `Papers.arxiv_2512_12354.lowerPellCount_rec_int`,
  `Papers.arxiv_2512_12354.lowerPellCount_gek`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`):

- Section 3 (first closing Remark combining `\label{without-11-bij}` and `k = 1` of
  `\label{aclowerP}`): `Papers.arxiv_2512_12354.noAdjOneEquivLowerOne`,
  `Papers.arxiv_2512_12354.noAdjOneCount_eq_caLowerCount_one`,
  `Papers.arxiv_2512_12354.noAdjOneEquivLowerPellOne`,
  `Papers.arxiv_2512_12354.noAdjOneCount_eq_lowerPellCount_one`,
  `Papers.arxiv_2512_12354.noAdjOneEquivLowerPellOne_examples`.
- Section 3 (second closing Remark on the recurrence for `p_{\ge k}(n)`):
  `Papers.arxiv_2512_12354.lowerPellSumEquiv`,
  `Papers.arxiv_2512_12354.lowerPellCount_eq_one_of_le`,
  `Papers.arxiv_2512_12354.lowerPellCount_add_two`,
  `Papers.arxiv_2512_12354.lowerPellCount_rec_add`,
  `Papers.arxiv_2512_12354.lowerPellCount_rec_int`,
  `Papers.arxiv_2512_12354.lowerPellCount_gek`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

/-! ### Composed bijections from Section 3 first closing remark -/

section ComposedLowerBijections

/-- Identification `C_{\widehat{1,1}}(n) ≃ CA_{\ge 1}(n)` obtained by composing the inverse of
`\label{without-11-bij}` with `CA(n) ≃ CA_{\ge 1}(n)`. -/
def noAdjOneEquivLowerOne (n : ℕ) : NoAdjOneComposition n ≃ LowerCarlitzArndt 1 n :=
  (carlitzArndtEquivNoAdjOne n).symm.trans (carlitzArndtEquivLowerOne n)

theorem noAdjOneEquivLowerOne_def (n : ℕ) :
    noAdjOneEquivLowerOne n =
      (carlitzArndtEquivNoAdjOne n).symm.trans (carlitzArndtEquivLowerOne n) := rfl

@[simp] theorem noAdjOneEquivLowerOne_apply_blocks (n : ℕ) (d : NoAdjOneComposition n) :
    (noAdjOneEquivLowerOne n d).1.blocks = noAdjOneToCAList d.1.blocks := by
  simp only [noAdjOneEquivLowerOne_def, Equiv.trans_apply, carlitzArndtEquivLowerOne_apply,
    carlitzArndtEquivNoAdjOne_symm_apply_blocks]

@[simp] theorem noAdjOneEquivLowerOne_symm_apply_blocks (n : ℕ) (c : LowerCarlitzArndt 1 n) :
    ((noAdjOneEquivLowerOne n).symm c).1.blocks = caToNoAdjOneList c.1.blocks := by
  simp only [noAdjOneEquivLowerOne_def, Equiv.symm_trans_apply, Equiv.symm_symm,
    carlitzArndtEquivLowerOne_symm_apply, carlitzArndtEquivNoAdjOne_apply_blocks]

/-- Cardinality equality `c_{\widehat{1,1}}(n) = ca_{\ge 1}(n)`. -/
theorem noAdjOneCount_eq_caLowerCount_one (n : ℕ) : noAdjOneCount n = caLowerCount 1 n := by
  rw [noAdjOneCount_def, caLowerCount_def, Fintype.card_congr (noAdjOneEquivLowerOne n)]

/-- Composed bijection `C_{\widehat{1,1}}(n) ≃ P_{\ge 1}(n)` obtained by composing the inverse of
`\label{without-11-bij}` with the `k = 1` case of `\label{aclowerP}`. -/
def noAdjOneEquivLowerPellOne (n : ℕ) : NoAdjOneComposition n ≃ LowerPellComposition 1 n :=
  (noAdjOneEquivLowerOne n).trans (lowerCarlitzArndtEquivLowerPell le_rfl n)

theorem noAdjOneEquivLowerPellOne_def (n : ℕ) :
    noAdjOneEquivLowerPellOne n =
      (noAdjOneEquivLowerOne n).trans (lowerCarlitzArndtEquivLowerPell le_rfl n) := rfl

@[simp] theorem noAdjOneEquivLowerPellOne_apply_blocks (n : ℕ) (d : NoAdjOneComposition n) :
    (noAdjOneEquivLowerPellOne n d).1.blocks =
      lowerCAToPellList (noAdjOneToCAList d.1.blocks) := by
  simp only [noAdjOneEquivLowerPellOne_def, Equiv.trans_apply,
    lowerCarlitzArndtEquivLowerPell_apply_blocks, noAdjOneEquivLowerOne_apply_blocks]

@[simp] theorem noAdjOneEquivLowerPellOne_symm_apply_blocks (n : ℕ)
    (p : LowerPellComposition 1 n) :
    ((noAdjOneEquivLowerPellOne n).symm p).1.blocks =
      caToNoAdjOneList (pellToLowerCAList p.1.blocks) := by
  simp only [noAdjOneEquivLowerPellOne_def, Equiv.symm_trans_apply,
    noAdjOneEquivLowerOne_symm_apply_blocks, lowerCarlitzArndtEquivLowerPell_symm_apply_blocks]

/-- Cardinality equality `c_{\widehat{1,1}}(n) = p_{\ge 1}(n)`. -/
theorem noAdjOneCount_eq_lowerPellCount_one (n : ℕ) : noAdjOneCount n = lowerPellCount 1 n := by
  rw [noAdjOneCount_def, lowerPellCount_def, Fintype.card_congr (noAdjOneEquivLowerPellOne n)]

/-- Concrete checks for `noAdjOneEquivLowerPellOne` at `n = 5` (`[2, 2, 1] ↔ [1, 1, 2, 1]`) and
`n = 10` (`[2, 2, 2, 2, 2] ↔ [1, 2, 1', 2, 1, 2, 1]`). -/
theorem noAdjOneEquivLowerPellOne_examples :
    (∃ (d₅ : NoAdjOneComposition 5) (p₅ : LowerPellComposition 1 5),
      d₅.1.blocks = [2, 2, 1] ∧ p₅.1.blocks = [.one, .one, .two, .one] ∧
      noAdjOneEquivLowerPellOne 5 d₅ = p₅ ∧
      (noAdjOneEquivLowerPellOne 5).symm p₅ = d₅) ∧
    (∃ (d₁₀ : NoAdjOneComposition 10) (p₁₀ : LowerPellComposition 1 10),
      d₁₀.1.blocks = [2, 2, 2, 2, 2] ∧
      p₁₀.1.blocks = [.one, .two, .onePrime, .two, .one, .two, .one] ∧
      noAdjOneEquivLowerPellOne 10 d₁₀ = p₁₀ ∧
      (noAdjOneEquivLowerPellOne 10).symm p₁₀ = d₁₀) := by
  let d₅ : NoAdjOneComposition 5 :=
    ⟨⟨[2, 2, 1], by decide, by decide⟩, (isNoAdjOne_iff).mpr (by decide)⟩
  let p₅ : LowerPellComposition 1 5 :=
    mkLowerPell 1 5 [.one, .one, .two, .one] (by decide) (by decide)
  let d₁₀ : NoAdjOneComposition 10 :=
    ⟨⟨[2, 2, 2, 2, 2], by decide, by decide⟩, (isNoAdjOne_iff).mpr (by decide)⟩
  let p₁₀ : LowerPellComposition 1 10 :=
    mkLowerPell 1 10 [.one, .two, .onePrime, .two, .one, .two, .one] (by decide) (by decide)
  exact ⟨⟨d₅, p₅, rfl, rfl, Subtype.ext (PellComposition.ext (by decide)),
      Subtype.ext (Composition.ext (by decide))⟩,
    ⟨d₁₀, p₁₀, rfl, rfl, Subtype.ext (PellComposition.ext (by decide)),
      Subtype.ext (Composition.ext (by decide))⟩⟩

end ComposedLowerBijections

/-! ### Recurrence for `p_{\ge k}(n)` from Section 3 second closing remark -/

section LowerPellRecurrence

/-- Bijective recurrence for `P_{\ge k}(n)` (`2 ≤ k`) obtained by conjugating
`lowerCarlitzArndtSumEquiv` through `lowerCarlitzArndtEquivLowerPell`. -/
def lowerPellSumEquiv {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    LowerPellComposition k (n + k + 2) ⊕ LowerPellComposition k (n + k - 1) ≃
      LowerPellComposition k (n + k + 1) ⊕
        (LowerPellComposition k (n + k) ⊕
          (LowerPellComposition k n ⊕ LowerPellComposition k n)) :=
  let e := fun m ↦ (lowerCarlitzArndtEquivLowerPell (by omega : 1 ≤ k) m).symm
  ((e (n + k + 2)).sumCongr (e (n + k - 1))).trans <|
    (lowerCarlitzArndtSumEquiv hk n).trans <|
      (e (n + k + 1)).symm.sumCongr <|
        (e (n + k)).symm.sumCongr ((e n).symm.sumCongr (e n).symm)

theorem lowerPellSumEquiv_def {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    lowerPellSumEquiv hk n =
      let e := fun m ↦ (lowerCarlitzArndtEquivLowerPell (by omega : 1 ≤ k) m).symm
      ((e (n + k + 2)).sumCongr (e (n + k - 1))).trans <|
        (lowerCarlitzArndtSumEquiv hk n).trans <|
          (e (n + k + 1)).symm.sumCongr <|
            (e (n + k)).symm.sumCongr ((e n).symm.sumCongr (e n).symm) := rfl

/-- Initial values `p_{\ge k}(n) = 1` for `1 ≤ k` and `n ≤ k + 1`. -/
theorem lowerPellCount_eq_one_of_le {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ k + 1) :
    lowerPellCount k n = 1 := by
  rw [← caLowerCount_eq_lowerPellCount hk n, caLowerCount_eq_one_of_le hn]

/-- Initial value `p_{\ge k}(k + 2) = 3` for `1 ≤ k`. -/
theorem lowerPellCount_add_two {k : ℕ} (hk : 1 ≤ k) : lowerPellCount k (k + 2) = 3 := by
  rw [← caLowerCount_eq_lowerPellCount hk (k + 2), caLowerCount_add_two hk]

/-- Additive recurrence for `p_{\ge k}(n)` valid for all `1 ≤ k`:
`p_{\ge k}(n + k + 2) + p_{\ge k}(n + k - 1) =
p_{\ge k}(n + k + 1) + p_{\ge k}(n + k) + 2 * p_{\ge k}(n)`. -/
theorem lowerPellCount_rec_add {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    lowerPellCount k (n + k + 2) + lowerPellCount k (n + k - 1) =
      lowerPellCount k (n + k + 1) + lowerPellCount k (n + k) + 2 * lowerPellCount k n := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [← caLowerCount_eq_lowerPellCount le_rfl]
    exact caLowerCount_rec_add le_rfl n
  · have hcard := Fintype.card_congr (lowerPellSumEquiv (by omega : 2 ≤ k) n)
    simp only [Fintype.card_sum, ← lowerPellCount_def] at hcard
    omega

/-- Subtracted integer recurrence for `p_{\ge k}(m)` valid for `1 ≤ k` and `k + 2 ≤ m`:
`(p_{\ge k}(m) : ℤ) = p_{\ge k}(m - 1) + p_{\ge k}(m - 2) - p_{\ge k}(m - 3) +
2 * p_{\ge k}(m - k - 2)`. -/
theorem lowerPellCount_rec_int {k m : ℕ} (hk : 1 ≤ k) (hm : k + 2 ≤ m) :
    (lowerPellCount k m : ℤ) =
      (lowerPellCount k (m - 1) : ℤ) + lowerPellCount k (m - 2) - lowerPellCount k (m - 3) +
        2 * lowerPellCount k (m - k - 2) := by
  rw [← caLowerCount_eq_lowerPellCount hk m,
    ← caLowerCount_eq_lowerPellCount hk (m - 1),
    ← caLowerCount_eq_lowerPellCount hk (m - 2),
    ← caLowerCount_eq_lowerPellCount hk (m - 3),
    ← caLowerCount_eq_lowerPellCount hk (m - k - 2)]
  exact caLowerCount_rec_int hk hm

/-- Combined initial values and linear recurrence for `p_{\ge k}` (`1 ≤ k`). -/
theorem lowerPellCount_gek {k : ℕ} (hk : 1 ≤ k) :
    (∀ n, n ≤ k + 1 → lowerPellCount k n = 1) ∧ lowerPellCount k (k + 2) = 3 ∧
      ∀ m, k + 2 ≤ m →
        (lowerPellCount k m : ℤ) =
          (lowerPellCount k (m - 1) : ℤ) + lowerPellCount k (m - 2) - lowerPellCount k (m - 3) +
            2 * lowerPellCount k (m - k - 2) :=
  ⟨fun _ hn ↦ lowerPellCount_eq_one_of_le hk hn, lowerPellCount_add_two hk,
    fun _ hm ↦ lowerPellCount_rec_int hk hm⟩

end LowerPellRecurrence

end Papers.arxiv_2512_12354
