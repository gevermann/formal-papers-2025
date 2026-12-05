module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "The Chung-Graham Expansion",
   arXiv:2504.00314 (v1), https://arxiv.org/abs/2504.00314 (2025). Original paper copyright (c)
   2025 Sungkon Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Finsupp.Lex
public import Papers.arxiv_2504_00314.Recurrence

/-!
# Colexicographic Order, Maximal Prefixes, Tuples, and Proper Blocks

This module formalizes the colexicographic order on coefficient sequences, least upper bounds
in a set, Lemma 5.2 (maximality of `maximalSeq d n`), finite-tuple conversions, order-preserving
concatenation, and upper/lower proper blocks from Section 5 of Sungkon Chang,
*"The Chung-Graham Expansion"* (`arXiv:2504.00314v1`).

## Main declarations

* `toColex_lt_iff`, `toColex_le_iff`, `toColex_trichotomy`, `toColex_lt_of_seqOrd_lt`,
  `seqOrd_le_of_toColex_lt`, `seqOrd_le_of_toColex_le`: colexicographic order on `ℕ →₀ ℕ`.
* `IsLubIn`, `isLubIn_iff`, `IsLubIn.unique`: least upper bound of a sequence inside a set `E`.
* `toColex_le_maximalSeq`: maximality of `maximalSeq d n` among `IsChungGraham d` sequences of
  order at most `n` (Lemma 5.2).
* `StartsWithMaximal`: agreement on `[0, n)` with `maximalSeq d n`, with `startsWithMaximal_iff`,
  `StartsWithMaximal.one_le`, `StartsWithMaximal.pos`, `StartsWithMaximal.apply`, and
  `StartsWithMaximal.unique`.
* `ofTuple`, `toTuple`, `concatSeq`: finite-tuple conversions and order-preserving concatenation
  $\epsilon \vee \tau$.
* `IsUpperProperTuple`, `IsLowerProperTuple`, `IsUpperProperBlock`, `IsLowerProperBlock`:
  upper and lower proper blocks with structural characterizations and `seqOrd_ofTuple` lemmas.

## Source correspondence

* `CG-Decomp-public.tex` (`arXiv:2504.00314v1`), Section 5:
  * Colexicographic order and $\lub_\mathcal{E}$ (lines 559–573) — `toColex_lt_iff`,
    `toColex_le_iff`, `toColex_trichotomy`, `toColex_lt_of_seqOrd_lt`, `IsLubIn`.
  * Lemma 5.2 (`\label{lem:maximal}`, lines 579–600) — `toColex_le_maximalSeq`.
  * Proper blocks (`\label{def:proper}`, lines 606–617) — `IsUpperProperTuple`,
    `IsLowerProperTuple`, `IsUpperProperBlock`, `IsLowerProperBlock`.
  * Concatenation $\vee$ (lines 641–643) — `concatSeq`.

## Formalization Notes

* None in this module (see `Blocks.lean` for Section 5 prose discrepancies).
-/

public section

namespace Papers.arxiv_2504_00314

private theorem two_le_of_pos_of_even {d : ℕ} (hd_pos : 0 < d) (hd_even : Even d) : 2 ≤ d := by
  rcases hd_even with ⟨k, rfl⟩
  omega

/-! ### Colexicographic order and least upper bounds -/

/-- Characterization of strict colexicographic order `toColex ε < toColex τ` on `ℕ →₀ ℕ`. -/
theorem toColex_lt_iff {ε τ : ℕ →₀ ℕ} :
    toColex ε < toColex τ ↔ ∃ l, (∀ k, l < k → ε k = τ k) ∧ ε l < τ l := by
  rw [Finsupp.Colex.lt_iff]
  rfl

/-- Characterization of non-strict colexicographic order `toColex ε ≤ toColex τ` on `ℕ →₀ ℕ`. -/
theorem toColex_le_iff {ε τ : ℕ →₀ ℕ} :
    toColex ε ≤ toColex τ ↔ ε = τ ∨ ∃ l, (∀ k, l < k → ε k = τ k) ∧ ε l < τ l := by
  rw [le_iff_eq_or_lt, toColex_inj, toColex_lt_iff]

/-- Trichotomy for the colexicographic order on `ℕ →₀ ℕ`. -/
theorem toColex_trichotomy (ε τ : ℕ →₀ ℕ) :
    toColex ε < toColex τ ∨ ε = τ ∨ toColex τ < toColex ε := by
  rcases lt_trichotomy (toColex ε) (toColex τ) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (toColex_inj.mp heq))
  · exact Or.inr (Or.inr hgt)

/-- Strictly smaller `seqOrd` implies strictly smaller in the colexicographic order. -/
theorem toColex_lt_of_seqOrd_lt {ε τ : ℕ →₀ ℕ} (hord : seqOrd ε < seqOrd τ) :
    toColex ε < toColex τ := by
  have h1 : 1 ≤ seqOrd ε := one_le_seqOrd ε
  have hτ : τ ≠ 0 := by
    intro h0
    subst h0
    rw [seqOrd_zero] at hord
    omega
  rw [toColex_lt_iff]
  refine ⟨seqOrd τ - 1, fun k hk ↦ ?_, ?_⟩
  · have hk_ord_τ : seqOrd τ ≤ k := by omega
    rw [apply_eq_zero_of_seqOrd_le (hord.le.trans hk_ord_τ), apply_eq_zero_of_seqOrd_le hk_ord_τ]
  · have := apply_eq_zero_of_seqOrd_le (show seqOrd ε ≤ seqOrd τ - 1 by omega)
    have := apply_seqOrd_sub_one_ne_zero hτ
    omega

/-- Strict colexicographic inequality implies non-strict inequality of orders `seqOrd`. -/
theorem seqOrd_le_of_toColex_lt {ε τ : ℕ →₀ ℕ} (hlt : toColex ε < toColex τ) :
    seqOrd ε ≤ seqOrd τ := by
  rw [toColex_lt_iff] at hlt
  rcases hlt with ⟨l, heq, hlt_l⟩
  have hl_lt : l < seqOrd τ := lt_seqOrd_of_ne_zero (by omega)
  rw [seqOrd_le_iff (one_le_seqOrd τ)]
  intro k hk
  rw [heq k (hl_lt.trans_le hk)]
  exact apply_eq_zero_of_seqOrd_le hk

/-- Non-strict colexicographic inequality implies non-strict inequality of orders `seqOrd`. -/
theorem seqOrd_le_of_toColex_le {ε τ : ℕ →₀ ℕ} (hle : toColex ε ≤ toColex τ) :
    seqOrd ε ≤ seqOrd τ := by
  rcases le_iff_eq_or_lt.mp hle with heq | hlt
  · rw [toColex_inj.mp heq]
  · exact seqOrd_le_of_toColex_lt hlt

/-- `IsLubIn E ε τ` holds when `τ` is the least element of `E` strictly above `ε` in the
colexicographic order. -/
def IsLubIn (E : Set (ℕ →₀ ℕ)) (ε τ : ℕ →₀ ℕ) : Prop :=
  τ ∈ E ∧ toColex ε < toColex τ ∧ ∀ σ ∈ E, toColex ε < toColex σ → toColex τ ≤ toColex σ

/-- Unfolding equivalence for `IsLubIn`. -/
theorem isLubIn_iff {E : Set (ℕ →₀ ℕ)} {ε τ : ℕ →₀ ℕ} :
    IsLubIn E ε τ ↔
      τ ∈ E ∧ toColex ε < toColex τ ∧ ∀ σ ∈ E, toColex ε < toColex σ → toColex τ ≤ toColex σ :=
  Iff.rfl

/-- Uniqueness of the least upper bound in `E` above `ε`. -/
theorem IsLubIn.unique {E : Set (ℕ →₀ ℕ)} {ε τ₁ τ₂ : ℕ →₀ ℕ}
    (h₁ : IsLubIn E ε τ₁) (h₂ : IsLubIn E ε τ₂) : τ₁ = τ₂ := by
  rw [isLubIn_iff] at h₁ h₂
  exact toColex_inj.mp (le_antisymm (h₁.2.2 τ₂ h₂.1 h₂.2.1) (h₂.2.2 τ₁ h₁.1 h₁.2.1))

/-! ### Maximality of `maximalSeq` and maximal prefixes -/

/-- For positive even `d`, `maximalSeq d n` is colexicographically largest among all sequences
of order `≤ n` satisfying `IsChungGraham d`. -/
theorem toColex_le_maximalSeq {d n : ℕ} (hd_pos : 0 < d) (hd_even : Even d) (hn : 1 ≤ n)
    {ε : ℕ →₀ ℕ} (hε : IsChungGraham d ε) (hord : seqOrd ε ≤ n) :
    toColex ε ≤ toColex (maximalSeq d n) := by
  have hd2 : 2 ≤ d := two_le_of_pos_of_even hd_pos hd_even
  have hA2 : 2 ≤ paramA d := two_le_paramA hd2
  have hB2 : 2 ≤ paramB d := two_le_paramB hd2
  by_contra hnot
  obtain ⟨l, heq, hlt_l⟩ := toColex_lt_iff.mp (lt_of_not_ge hnot)
  have hl_lt : l < n := by
    by_contra hge
    have hnl := Nat.le_of_not_lt hge
    rw [maximalSeq_apply_of_le hnl, apply_eq_zero_of_seqOrd_le (hord.trans hnl)] at hlt_l
    omega
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hl0 : l = 0 := by omega
    subst hl0
    rw [maximalSeq_apply_zero_one] at hlt_l
    have := hε.apply_zero_le
    omega
  · rcases eq_or_lt_of_le (by omega : l ≤ n - 1) with rfl | hlt_pred
    · rw [maximalSeq_apply_pred_of_two_le hn2] at hlt_l
      have := hε.apply_le_paramA (by omega : 1 ≤ n - 1)
      omega
    · have hn_sub : ε (n - 1) = paramA d := by
        rw [← heq (n - 1) hlt_pred, maximalSeq_apply_pred_of_two_le hn2]
      rcases Nat.eq_zero_or_pos l with rfl | hl1
      · rw [maximalSeq_apply_zero_of_two_le hn2] at hlt_l
        have := hε.apply_zero_le
        have := (isChungGraham_iff.mp hε).2.1 (n - 1) (by omega) hn_sub
          fun k hk1 hkn ↦ by rw [← heq k hk1, maximalSeq_apply_of_one_le_lt hk1 hkn]
        omega
      · rw [maximalSeq_apply_of_one_le_lt hl1 hlt_pred] at hlt_l
        have hl_eq : ε l = paramA d := by
          have := hε.apply_le_paramA hl1
          omega
        obtain ⟨c, hlc, hcn, hc_le⟩ :=
          (isChungGraham_iff.mp hε).2.2 l (n - 1) hl1 hlt_pred hl_eq hn_sub
        rw [← heq c hlc, maximalSeq_apply_of_one_le_lt (by omega) hcn] at hc_le
        omega

/-- `StartsWithMaximal d n ε` means `n ≥ 1` and `ε` agrees with `maximalSeq d n` on all
`0`-based indices `< n`. -/
def StartsWithMaximal (d n : ℕ) (ε : ℕ →₀ ℕ) : Prop :=
  1 ≤ n ∧ ∀ k < n, ε k = maximalSeq d n k

/-- Unfolding equivalence for `StartsWithMaximal`. -/
theorem startsWithMaximal_iff {d n : ℕ} {ε : ℕ →₀ ℕ} :
    StartsWithMaximal d n ε ↔ 1 ≤ n ∧ ∀ k < n, ε k = maximalSeq d n k :=
  Iff.rfl

/-- Lower bound `1 ≤ n` from `StartsWithMaximal d n ε`. -/
theorem StartsWithMaximal.one_le {d n : ℕ} {ε : ℕ →₀ ℕ} (h : StartsWithMaximal d n ε) :
    1 ≤ n :=
  h.1

/-- Positivity `0 < n` from `StartsWithMaximal d n ε`. -/
theorem StartsWithMaximal.pos {d n : ℕ} {ε : ℕ →₀ ℕ} (h : StartsWithMaximal d n ε) :
    0 < n :=
  h.1

/-- Prefix agreement on indices `k < n` from `StartsWithMaximal d n ε`. -/
theorem StartsWithMaximal.apply {d n : ℕ} {ε : ℕ →₀ ℕ} (h : StartsWithMaximal d n ε)
    {k : ℕ} (hk : k < n) : ε k = maximalSeq d n k :=
  h.2 k hk

private theorem startsWithMaximal_lt_absurd {d n₁ n₂ : ℕ} (hd : 2 ≤ d) {ε : ℕ →₀ ℕ}
    (h₁ : StartsWithMaximal d n₁ ε) (h₂ : StartsWithMaximal d n₂ ε) (hlt : n₁ < n₂) : False := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  have hB2 : 2 ≤ paramB d := two_le_paramB hd
  rw [startsWithMaximal_iff] at h₁ h₂
  have hn2 : 2 ≤ n₂ := by omega
  rcases eq_or_lt_of_le h₁.1 with hn1 | hn1
  · rw [← hn1] at h₁ hlt
    have he0_1 : ε 0 = paramB d := by rw [h₁.2 0 (by omega), maximalSeq_apply_zero_one]
    have he0_2 : ε 0 = paramB d - 1 := by
      rw [h₂.2 0 (by omega), maximalSeq_apply_zero_of_two_le hn2]
    omega
  · have hp1 : ε (n₁ - 1) = paramA d := by
      rw [h₁.2 (n₁ - 1) (by omega), maximalSeq_apply_pred_of_two_le hn1]
    have hp2 : ε (n₁ - 1) = paramA d - 1 := by
      rw [h₂.2 (n₁ - 1) (by omega), maximalSeq_apply_of_one_le_lt (by omega) (by omega)]
    omega

/-- For `2 ≤ d`, at most one `n` can satisfy `StartsWithMaximal d n ε`. -/
theorem StartsWithMaximal.unique {d n₁ n₂ : ℕ} (hd : 2 ≤ d) {ε : ℕ →₀ ℕ}
    (h₁ : StartsWithMaximal d n₁ ε) (h₂ : StartsWithMaximal d n₂ ε) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact (startsWithMaximal_lt_absurd hd h₁ h₂ hlt).elim
  · rfl
  · exact (startsWithMaximal_lt_absurd hd h₂ h₁ hgt).elim

/-! ### Finite-tuple bridge and sequence concatenation -/

/-- Converts a finite list `b : List ℕ` into a finitely supported sequence `ℕ →₀ ℕ`. -/
noncomputable def ofTuple (b : List ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range b.length) (fun i ↦ if h : i < b.length then b[i] else 0)
    fun _ hi ↦ by
      rw [Finset.mem_range]
      by_contra hnot
      exact hi (dite_eq_right_iff.mpr fun h ↦ absurd h hnot)

/-- Explicit unfolding equation for `ofTuple`. -/
theorem ofTuple_def (b : List ℕ) :
    ofTuple b =
      Finsupp.onFinset (Finset.range b.length) (fun i ↦ if h : i < b.length then b[i] else 0)
        (fun _ hi ↦ by
          rw [Finset.mem_range]
          by_contra hnot
          exact hi (dite_eq_right_iff.mpr fun h ↦ absurd h hnot)) := by
  rfl

/-- Evaluation of `ofTuple b` at index `k`. -/
@[simp]
theorem ofTuple_apply (b : List ℕ) (k : ℕ) :
    ofTuple b k = if h : k < b.length then b[k] else 0 := by
  rw [ofTuple_def, Finsupp.onFinset_apply]

/-- The empty tuple maps to the zero coefficient sequence. -/
@[simp]
theorem ofTuple_nil : ofTuple [] = 0 := by
  ext k
  simp

/-- A singleton tuple `[c]` maps to `Finsupp.single 0 c`. -/
theorem ofTuple_singleton (c : ℕ) : ofTuple [c] = Finsupp.single 0 c := by
  ext k
  cases k <;> simp

/-- Pointwise value of `ofTuple (b₁ ++ b₂)`. -/
theorem ofTuple_append_apply (b₁ b₂ : List ℕ) (k : ℕ) :
    ofTuple (b₁ ++ b₂) k =
      if k < b₁.length then ofTuple b₁ k else ofTuple b₂ (k - b₁.length) := by
  simp only [ofTuple_apply, List.length_append]
  by_cases h1 : k < b₁.length
  · simp only [h1, ↓reduceIte, ↓reduceDIte, show k < b₁.length + b₂.length by omega,
      List.getElem_append_left]
  · have hge : b₁.length ≤ k := Nat.le_of_not_lt h1
    simp only [h1, ↓reduceIte]
    by_cases h2 : k - b₁.length < b₂.length
    · simp only [show k < b₁.length + b₂.length by omega, h2, ↓reduceDIte,
        List.getElem_append_right hge]
    · simp only [show ¬ k < b₁.length + b₂.length by omega, h2, ↓reduceDIte]

/-- Appending tuples corresponds to adding `ofTuple b₁` and a shifted `ofTuple b₂`. -/
theorem ofTuple_append (b₁ b₂ : List ℕ) :
    ofTuple (b₁ ++ b₂) = ofTuple b₁ + (ofTuple b₂).mapDomain (· + b₁.length) := by
  ext k
  rw [ofTuple_append_apply, Finsupp.add_apply]
  by_cases h1 : k < b₁.length
  · simp only [h1, ↓reduceIte]
    have hnot : k ∉ Set.range (· + b₁.length) := by
      rintro ⟨m, hm⟩
      dsimp only at hm
      omega
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, add_zero]
  · simp only [h1, ↓reduceIte, show ofTuple b₁ k = 0 by simp [h1], zero_add]
    conv_rhs => rw [show k = (k - b₁.length) + b₁.length by omega]
    rw [Finsupp.mapDomain_apply_of_injective (add_left_injective b₁.length)]

/-- Appending `[0]` to a tuple does not change its image under `ofTuple`. -/
theorem ofTuple_append_singleton_zero (b : List ℕ) : ofTuple (b ++ [0]) = ofTuple b := by
  ext k
  rw [ofTuple_append_apply]
  by_cases hk : k < b.length
  · simp [hk]
  · simp only [hk, ↓reduceIte, ofTuple_singleton, Finsupp.single_apply]
    split_ifs <;> simp [hk]

/-- For a nonempty tuple `b`, `seqOrd (ofTuple b) ≤ b.length`. -/
theorem seqOrd_ofTuple_le {b : List ℕ} (hb : b ≠ []) : seqOrd (ofTuple b) ≤ b.length := by
  rw [seqOrd_le_iff (List.length_pos_iff.mpr hb)]
  intro k hk
  simp [Nat.not_lt.mpr hk]

/-- For a nonempty tuple `b` whose last entry is nonzero, `seqOrd (ofTuple b) = b.length`. -/
theorem seqOrd_ofTuple_eq_of_getLast_ne_zero {b : List ℕ} (hb : b ≠ [])
    (hlast : b.getLast hb ≠ 0) : seqOrd (ofTuple b) = b.length := by
  have hlen : 1 ≤ b.length := List.length_pos_iff.mpr hb
  have hne : ofTuple b ≠ 0 := by
    intro h0
    have hk := congrArg (fun f : ℕ →₀ ℕ ↦ f (b.length - 1)) h0
    simp only [ofTuple_apply, Finsupp.coe_zero, Pi.zero_apply,
      show b.length - 1 < b.length by omega, ↓reduceDIte, ← List.getLast_eq_getElem hb] at hk
    exact hlast hk
  rw [seqOrd_eq_iff hlen hne]
  refine ⟨?_, fun k hk ↦ by simp [Nat.not_lt.mpr hk]⟩
  simp only [ofTuple_apply, show b.length - 1 < b.length by omega, ↓reduceDIte,
    ← List.getLast_eq_getElem hb]
  exact hlast

/-- Any singleton tuple `[c]` maps to a sequence of order `1`. -/
theorem seqOrd_ofTuple_singleton (c : ℕ) : seqOrd (ofTuple [c]) = 1 := by
  rw [ofTuple_singleton]
  by_cases hc : c = 0
  · subst hc
    simp
  · exact seqOrd_single hc

/-- Converts a coefficient sequence `ε : ℕ →₀ ℕ` to its canonical finite tuple of length
`seqOrd ε`. -/
def toTuple (ε : ℕ →₀ ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (seqOrd ε) ↦ ε i)

/-- Explicit unfolding equation for `toTuple`. -/
theorem toTuple_def (ε : ℕ →₀ ℕ) :
    toTuple ε = List.ofFn (fun i : Fin (seqOrd ε) ↦ ε i) := by
  rfl

/-- Length of `toTuple ε` equals `seqOrd ε`. -/
@[simp]
theorem toTuple_length (ε : ℕ →₀ ℕ) : (toTuple ε).length = seqOrd ε := by
  rw [toTuple_def, List.length_ofFn]

/-- `toTuple ε` is always nonempty because `1 ≤ seqOrd ε`. -/
theorem toTuple_ne_nil (ε : ℕ →₀ ℕ) : toTuple ε ≠ [] := by
  rw [← List.length_pos_iff, toTuple_length]
  exact seqOrd_pos ε

/-- Entry `i` of `toTuple ε` equals `ε i`. -/
@[simp]
theorem toTuple_getElem (ε : ℕ →₀ ℕ) (i : ℕ) (hi : i < (toTuple ε).length) :
    (toTuple ε)[i] = ε i := by
  simp only [toTuple_def, List.getElem_ofFn]

/-- Converting `toTuple ε` back via `ofTuple` recovers `ε`. -/
@[simp]
theorem ofTuple_toTuple (ε : ℕ →₀ ℕ) : ofTuple (toTuple ε) = ε := by
  ext k
  rw [ofTuple_apply]
  by_cases hk : k < (toTuple ε).length
  · simp only [hk, ↓reduceDIte, toTuple_getElem]
  · simp only [hk, ↓reduceDIte]
    rw [toTuple_length] at hk
    exact (apply_eq_zero_of_seqOrd_le (Nat.le_of_not_lt hk)).symm

/-- Canonical tuple of the zero sequence is `[0]`. -/
@[simp]
theorem toTuple_zero : toTuple 0 = [0] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hi0 : i = 0 := by
      simp at hi1
      omega
    subst hi0
    simp

/-- For nonzero `ε`, the last element of `toTuple ε` is nonzero. -/
theorem toTuple_getLast_ne_zero {ε : ℕ →₀ ℕ} (hε : ε ≠ 0) :
    (toTuple ε).getLast (toTuple_ne_nil ε) ≠ 0 := by
  rw [List.getLast_eq_getElem, toTuple_getElem, toTuple_length]
  exact apply_seqOrd_sub_one_ne_zero hε

/-- If `seqOrd (ofTuple b) = b.length`, then `toTuple (ofTuple b) = b`. -/
theorem toTuple_ofTuple_eq {b : List ℕ} (hb : seqOrd (ofTuple b) = b.length) :
    toTuple (ofTuple b) = b := by
  apply List.ext_getElem
  · rw [toTuple_length, hb]
  · intro i _ hi2
    simp only [toTuple_getElem, ofTuple_apply, hi2, ↓reduceDIte]

/-- Order-preserving concatenation $\epsilon \vee \tau$: entries `< seqOrd ε` come from `ε`,
and entries `≥ seqOrd ε` come from `τ` shifted by `seqOrd ε`. -/
noncomputable def concatSeq (ε τ : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  ε + τ.mapDomain (· + seqOrd ε)

/-- Explicit unfolding equation for `concatSeq`. -/
theorem concatSeq_def (ε τ : ℕ →₀ ℕ) :
    concatSeq ε τ = ε + τ.mapDomain (· + seqOrd ε) := by
  rfl

/-- Evaluation of `concatSeq ε τ` at any index `i`. -/
theorem concatSeq_apply (ε τ : ℕ →₀ ℕ) (i : ℕ) :
    concatSeq ε τ i = if i < seqOrd ε then ε i else τ (i - seqOrd ε) := by
  rw [concatSeq_def, Finsupp.add_apply]
  by_cases hi : i < seqOrd ε
  · simp only [hi, ↓reduceIte]
    have hnot : i ∉ Set.range (· + seqOrd ε) := by
      rintro ⟨m, hm⟩
      dsimp only at hm
      omega
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, add_zero]
  · simp only [hi, ↓reduceIte]
    rw [apply_eq_zero_of_seqOrd_le (Nat.le_of_not_lt hi), zero_add]
    conv_lhs => rw [show i = (i - seqOrd ε) + seqOrd ε by omega]
    rw [Finsupp.mapDomain_apply_of_injective (add_left_injective (seqOrd ε))]

/-- On indices `< seqOrd ε`, `concatSeq ε τ` agrees with `ε`. -/
theorem concatSeq_apply_lt (ε τ : ℕ →₀ ℕ) {i : ℕ} (hi : i < seqOrd ε) :
    concatSeq ε τ i = ε i := by
  simp [concatSeq_apply, hi]

/-- On indices `≥ seqOrd ε`, `concatSeq ε τ` shifts `τ` by `seqOrd ε`. -/
theorem concatSeq_apply_ge (ε τ : ℕ →₀ ℕ) {i : ℕ} (hi : seqOrd ε ≤ i) :
    concatSeq ε τ i = τ (i - seqOrd ε) := by
  simp [concatSeq_apply, Nat.not_lt.mpr hi]

/-- Concatenating `0` on the right leaves `ε` unchanged. -/
@[simp]
theorem concatSeq_zero_right (ε : ℕ →₀ ℕ) : concatSeq ε 0 = ε := by
  rw [concatSeq_def, Finsupp.mapDomain_zero, add_zero]

/-- Concatenation of `ofTuple b₁` and `ofTuple b₂` equals `ofTuple (b₁ ++ b₂)` whenever
`seqOrd (ofTuple b₁) = b₁.length`. -/
theorem concatSeq_ofTuple {b₁ : List ℕ} (hb₁ : seqOrd (ofTuple b₁) = b₁.length) (b₂ : List ℕ) :
    concatSeq (ofTuple b₁) (ofTuple b₂) = ofTuple (b₁ ++ b₂) := by
  ext i
  rw [concatSeq_apply, hb₁, ofTuple_append_apply]

/-- Order of `concatSeq ε τ` when `τ ≠ 0`. -/
theorem seqOrd_concatSeq {ε τ : ℕ →₀ ℕ} (hτ : τ ≠ 0) :
    seqOrd (concatSeq ε τ) = seqOrd ε + seqOrd τ := by
  have h1 : 1 ≤ seqOrd ε + seqOrd τ := by
    have := one_le_seqOrd ε
    omega
  have hne : concatSeq ε τ ≠ 0 := by
    intro h0
    have hk := congrArg (fun f : ℕ →₀ ℕ ↦ f (seqOrd ε + (seqOrd τ - 1))) h0
    rw [concatSeq_apply_ge ε τ (by omega), Finsupp.coe_zero, Pi.zero_apply,
      show seqOrd ε + (seqOrd τ - 1) - seqOrd ε = seqOrd τ - 1 by omega] at hk
    exact apply_seqOrd_sub_one_ne_zero hτ hk
  rw [seqOrd_eq_iff h1 hne]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have := one_le_seqOrd τ
    rw [concatSeq_apply_ge ε τ (by omega),
      show seqOrd ε + seqOrd τ - 1 - seqOrd ε = seqOrd τ - 1 by omega]
    exact apply_seqOrd_sub_one_ne_zero hτ
  · rw [concatSeq_apply_ge ε τ (by omega)]
    exact apply_eq_zero_of_seqOrd_le (by omega)

/-- Upper bound `seqOrd (concatSeq ε τ) ≤ seqOrd ε + seqOrd τ` for arbitrary `τ`. -/
theorem seqOrd_concatSeq_le (ε τ : ℕ →₀ ℕ) :
    seqOrd (concatSeq ε τ) ≤ seqOrd ε + seqOrd τ := by
  by_cases hτ : τ = 0
  · subst hτ
    simp only [concatSeq_zero_right]
    omega
  · rw [seqOrd_concatSeq hτ]

/-! ### Upper and lower proper blocks -/

/-- Upper proper block tuple: for some `n ≥ 2` and `c < maximalSeq d n 1`, the tuple
`(c, β^(n)_3, ..., β^(n)_n)` in `0`-based indexing. -/
def IsUpperProperTuple (d : ℕ) (b : List ℕ) : Prop :=
  ∃ n ≥ 2, ∃ c < maximalSeq d n 1,
    b = c :: List.ofFn (fun i : Fin (n - 2) ↦ maximalSeq d n (i.1 + 2))

/-- Explicit unfolding equivalence for `IsUpperProperTuple`. -/
theorem isUpperProperTuple_def {d : ℕ} {b : List ℕ} :
    IsUpperProperTuple d b ↔
      ∃ n ≥ 2, ∃ c < maximalSeq d n 1,
        b = c :: List.ofFn (fun i : Fin (n - 2) ↦ maximalSeq d n (i.1 + 2)) :=
  Iff.rfl

private theorem ofFn_maximalSeq_upper {d m : ℕ} :
    List.ofFn (fun i : Fin (m + 1) ↦ maximalSeq d (m + 3) (i.1 + 2)) =
      List.replicate m (paramA d - 1) ++ [paramA d] := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  simp only [List.getElem_ofFn]
  have hi_lt : i < m + 1 := by simpa using hi1
  by_cases him : i < m
  · rw [maximalSeq_apply_of_one_le_lt (by omega) (by omega),
      List.getElem_append_left (by simp [him]), List.getElem_replicate]
  · have him_eq : i = m := by omega
    subst him_eq
    rw [show i + 2 = i + 3 - 1 by omega, maximalSeq_apply_pred_of_two_le (by omega),
      List.getElem_append_right (by simp)]
    simp

private theorem ofFn_maximalSeq_lower {d m : ℕ} :
    List.ofFn (fun i : Fin (m + 1) ↦ maximalSeq d (m + 2) (i.1 + 1)) =
      List.replicate m (paramA d - 1) ++ [paramA d] := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  simp only [List.getElem_ofFn]
  have hi_lt : i < m + 1 := by simpa using hi1
  by_cases him : i < m
  · rw [maximalSeq_apply_of_one_le_lt (by omega) (by omega),
      List.getElem_append_left (by simp [him]), List.getElem_replicate]
  · have him_eq : i = m := by omega
    subst him_eq
    rw [show i + 1 = i + 2 - 1 by omega, maximalSeq_apply_pred_of_two_le (by omega),
      List.getElem_append_right (by simp)]
    simp

/-- Explicit structural characterization of upper proper tuples for `2 ≤ d`. -/
theorem isUpperProperTuple_iff {d : ℕ} (hd : 2 ≤ d) {b : List ℕ} :
    IsUpperProperTuple d b ↔
      (∃ c < paramA d, b = [c]) ∨
        ∃ m c, c < paramA d - 1 ∧ b = c :: (List.replicate m (paramA d - 1) ++ [paramA d]) := by
  have hA2 : 2 ≤ paramA d := two_le_paramA hd
  rw [isUpperProperTuple_def]
  constructor
  · rintro ⟨n, hn2, c, hc, rfl⟩
    rcases eq_or_lt_of_le hn2 with rfl | hn3
    · refine Or.inl ⟨c, ?_, by simp⟩
      rwa [show (1 : ℕ) = 2 - 1 by rfl, maximalSeq_apply_pred_of_two_le le_rfl] at hc
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
      refine Or.inr ⟨m, c, ?_, ?_⟩
      · rwa [maximalSeq_apply_of_one_le_lt le_rfl (by omega)] at hc
      · rw [show m + 3 - 2 = m + 1 by omega, ofFn_maximalSeq_upper]
  · rintro (⟨c, hc, rfl⟩ | ⟨m, c, hc, rfl⟩)
    · refine ⟨2, le_rfl, c, ?_, by simp⟩
      rwa [show (1 : ℕ) = 2 - 1 by rfl, maximalSeq_apply_pred_of_two_le le_rfl]
    · refine ⟨m + 3, by omega, c, ?_, ?_⟩
      · rwa [maximalSeq_apply_of_one_le_lt le_rfl (by omega)]
      · rw [show m + 3 - 2 = m + 1 by omega, ofFn_maximalSeq_upper]

/-- For `2 ≤ d`, `[0]` is an upper proper tuple. -/
theorem isUpperProperTuple_zero_singleton {d : ℕ} (hd : 2 ≤ d) : IsUpperProperTuple d [0] := by
  rw [isUpperProperTuple_iff hd]
  exact Or.inl ⟨0, one_le_paramA hd, rfl⟩

/-- Lower proper block tuple: for some `m ≥ 1` and `c < maximalSeq d m 0`, the tuple
`(c, β^(m)_2, ..., β^(m)_m)` in `0`-based indexing. -/
def IsLowerProperTuple (d : ℕ) (b : List ℕ) : Prop :=
  ∃ m ≥ 1, ∃ c < maximalSeq d m 0,
    b = c :: List.ofFn (fun i : Fin (m - 1) ↦ maximalSeq d m (i.1 + 1))

/-- Explicit unfolding equivalence for `IsLowerProperTuple`. -/
theorem isLowerProperTuple_def {d : ℕ} {b : List ℕ} :
    IsLowerProperTuple d b ↔
      ∃ m ≥ 1, ∃ c < maximalSeq d m 0,
        b = c :: List.ofFn (fun i : Fin (m - 1) ↦ maximalSeq d m (i.1 + 1)) :=
  Iff.rfl

/-- Explicit structural characterization of lower proper tuples for `2 ≤ d`. -/
theorem isLowerProperTuple_iff {d : ℕ} (hd : 2 ≤ d) {b : List ℕ} :
    IsLowerProperTuple d b ↔
      (∃ c < paramB d, b = [c]) ∨
        ∃ m c, c < paramB d - 1 ∧ b = c :: (List.replicate m (paramA d - 1) ++ [paramA d]) := by
  have hB2 : 2 ≤ paramB d := two_le_paramB hd
  rw [isLowerProperTuple_def]
  constructor
  · rintro ⟨m, hm1, c, hc, rfl⟩
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · refine Or.inl ⟨c, ?_, by simp⟩
      rwa [maximalSeq_apply_zero_one] at hc
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm2
      refine Or.inr ⟨k, c, ?_, ?_⟩
      · rwa [maximalSeq_apply_zero_of_two_le (by omega)] at hc
      · rw [show k + 2 - 1 = k + 1 by omega, ofFn_maximalSeq_lower]
  · rintro (⟨c, hc, rfl⟩ | ⟨k, c, hc, rfl⟩)
    · refine ⟨1, le_rfl, c, ?_, by simp⟩
      rwa [maximalSeq_apply_zero_one]
    · refine ⟨k + 2, by omega, c, ?_, ?_⟩
      · rwa [maximalSeq_apply_zero_of_two_le (by omega)]
      · rw [show k + 2 - 1 = k + 1 by omega, ofFn_maximalSeq_lower]

/-- For `1 ≤ d`, `[0]` is a lower proper tuple. -/
theorem isLowerProperTuple_zero_singleton {d : ℕ} (hd : 1 ≤ d) : IsLowerProperTuple d [0] := by
  rw [isLowerProperTuple_def]
  refine ⟨1, le_rfl, 0, ?_, by simp⟩
  rw [maximalSeq_apply_zero_one]
  exact one_le_paramB hd

/-- For `1 ≤ d`, every upper proper tuple is also a lower proper tuple. -/
theorem IsUpperProperTuple.isLowerProperTuple {d : ℕ} (hd : 1 ≤ d) {b : List ℕ}
    (hb : IsUpperProperTuple d b) : IsLowerProperTuple d b := by
  rw [isUpperProperTuple_def] at hb
  rw [isLowerProperTuple_def]
  rcases hb with ⟨n, hn2, c, hc, rfl⟩
  have hAB : paramA d ≤ paramB d := paramA_le_paramB hd
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · rw [show (1 : ℕ) = 2 - 1 by rfl, maximalSeq_apply_pred_of_two_le le_rfl] at hc
    refine ⟨1, le_rfl, c, ?_, by simp⟩
    rw [maximalSeq_apply_zero_one]
    exact lt_of_lt_of_le hc hAB
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn3
    rw [maximalSeq_apply_of_one_le_lt le_rfl (by omega)] at hc
    refine ⟨k + 2, by omega, c, ?_, ?_⟩
    · rw [maximalSeq_apply_zero_of_two_le (by omega)]
      omega
    · congr 1
      rw [show k + 3 - 2 = k + 1 by omega, show k + 2 - 1 = k + 1 by omega,
        ofFn_maximalSeq_upper, ofFn_maximalSeq_lower]

/-- Pointwise evaluation of `ofTuple (c :: (List.replicate r (paramA d - 1) ++ [paramA d]))`. -/
theorem ofTuple_longBlock_apply (d r c k : ℕ) :
    ofTuple (c :: (List.replicate r (paramA d - 1) ++ [paramA d])) k =
      if k = 0 then c
      else if k < r + 1 then paramA d - 1
      else if k = r + 1 then paramA d
      else 0 := by
  rw [ofTuple_apply]
  cases k with
  | zero => simp
  | succ k' =>
    by_cases hk_mid : k' < r
    · have hk_lt : k' + 1 < (c :: (List.replicate r (paramA d - 1) ++ [paramA d])).length := by
        simp
        omega
      simp only [hk_lt, ↓reduceDIte]
      rw [List.getElem_cons_succ, List.getElem_append_left (by simp [hk_mid]),
        List.getElem_replicate]
      simp [show k' + 1 < r + 1 by omega]
    · by_cases hk_last : k' = r
      · subst hk_last
        have hk_lt : k' + 1 < (c :: (List.replicate k' (paramA d - 1) ++ [paramA d])).length := by
          simp
        simp only [hk_lt, ↓reduceDIte]
        rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
        simp
      · have hk_ge : ¬ k' + 1 < (c :: (List.replicate r (paramA d - 1) ++ [paramA d])).length := by
          simp
          omega
        simp only [hk_ge, ↓reduceDIte, show k' + 1 ≠ 0 by omega,
          show ¬ k' + 1 < r + 1 by omega, show k' + 1 ≠ r + 1 by omega, ↓reduceIte]

/-- Every upper proper tuple `b` satisfies `seqOrd (ofTuple b) = b.length`. -/
theorem IsUpperProperTuple.seqOrd_ofTuple {d : ℕ} {b : List ℕ}
    (hb : IsUpperProperTuple d b) : seqOrd (ofTuple b) = b.length := by
  rw [isUpperProperTuple_def] at hb
  rcases hb with ⟨n, hn2, c, hc, rfl⟩
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · simp [seqOrd_ofTuple_singleton]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn3
    rw [show k + 3 - 2 = k + 1 by omega, ofFn_maximalSeq_upper]
    have hApos : paramA d ≠ 0 := by
      rw [maximalSeq_apply_of_one_le_lt le_rfl (by omega)] at hc
      omega
    refine seqOrd_ofTuple_eq_of_getLast_ne_zero (List.cons_ne_nil _ _) ?_
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast_append_right (List.cons_ne_nil _ _)]
    simpa using hApos

/-- Every lower proper tuple `b` satisfies `seqOrd (ofTuple b) = b.length`. -/
theorem IsLowerProperTuple.seqOrd_ofTuple {d : ℕ} {b : List ℕ}
    (hb : IsLowerProperTuple d b) : seqOrd (ofTuple b) = b.length := by
  rw [isLowerProperTuple_def] at hb
  rcases hb with ⟨m, hm1, c, hc, rfl⟩
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · simp [seqOrd_ofTuple_singleton]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm2
    rw [show k + 2 - 1 = k + 1 by omega, ofFn_maximalSeq_lower]
    have hApos : paramA d ≠ 0 := by
      rw [maximalSeq_apply_zero_of_two_le (by omega)] at hc
      have hB : 2 ≤ paramB d := by omega
      by_cases hd2 : 2 ≤ d
      · exact Nat.ne_of_gt (one_le_paramA hd2)
      · have hd_cases : d = 0 ∨ d = 1 := by omega
        rcases hd_cases with rfl | rfl <;> (rw [paramB_def] at hB; revert hB; decide)
    refine seqOrd_ofTuple_eq_of_getLast_ne_zero (List.cons_ne_nil _ _) ?_
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
      List.getLast_append_right (List.cons_ne_nil _ _)]
    simpa using hApos

/-- Upper proper block as a finitely supported coefficient sequence `ℕ →₀ ℕ`. -/
def IsUpperProperBlock (d : ℕ) (ζ : ℕ →₀ ℕ) : Prop :=
  ∃ b, IsUpperProperTuple d b ∧ ofTuple b = ζ

/-- Unfolding equivalence for `IsUpperProperBlock`. -/
theorem isUpperProperBlock_iff {d : ℕ} {ζ : ℕ →₀ ℕ} :
    IsUpperProperBlock d ζ ↔ ∃ b, IsUpperProperTuple d b ∧ ofTuple b = ζ :=
  Iff.rfl

/-- Lower proper block as a finitely supported coefficient sequence `ℕ →₀ ℕ`. -/
def IsLowerProperBlock (d : ℕ) (ζ : ℕ →₀ ℕ) : Prop :=
  ∃ b, IsLowerProperTuple d b ∧ ofTuple b = ζ

/-- Unfolding equivalence for `IsLowerProperBlock`. -/
theorem isLowerProperBlock_iff {d : ℕ} {ζ : ℕ →₀ ℕ} :
    IsLowerProperBlock d ζ ↔ ∃ b, IsLowerProperTuple d b ∧ ofTuple b = ζ :=
  Iff.rfl

/-- For `2 ≤ d`, `0` is an upper proper block. -/
theorem isUpperProperBlock_zero {d : ℕ} (hd : 2 ≤ d) : IsUpperProperBlock d 0 :=
  ⟨[0], isUpperProperTuple_zero_singleton hd, by simp [ofTuple_singleton]⟩

/-- For `1 ≤ d`, `0` is a lower proper block. -/
theorem isLowerProperBlock_zero {d : ℕ} (hd : 1 ≤ d) : IsLowerProperBlock d 0 :=
  ⟨[0], isLowerProperTuple_zero_singleton hd, by simp [ofTuple_singleton]⟩

/-- For `1 ≤ d`, every upper proper block is also a lower proper block. -/
theorem IsUpperProperBlock.isLowerProperBlock {d : ℕ} (hd : 1 ≤ d) {ζ : ℕ →₀ ℕ}
    (hζ : IsUpperProperBlock d ζ) : IsLowerProperBlock d ζ := by
  rcases isUpperProperBlock_iff.mp hζ with ⟨b, hb, rfl⟩
  exact isLowerProperBlock_iff.mpr ⟨b, hb.isLowerProperTuple hd, rfl⟩

end Papers.arxiv_2504_00314

end
