module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2507_02526.WordDefs

/-!
# Combinatorial Enumeration of Special $k$-ary $n$-Tuples

Cardinalities of symmetric, uniform, asymmetric, alternating, and left- or right-semi-symmetric
$k$-ary $n$-tuples over `ZMod k`, together with parity incompatibilities for alternating words
(`arXiv:2507.02526v1`, Chris J. Mitchell and Peter R. Wild, *New orientable sequences*, Lean with
standard axioms):

1. **Alternating words by length parity**:
   odd-length alternating words are symmetric (`IsAlternatingWord.isSymmetricWord_of_odd`) and not
   semi-symmetric, whereas even-length alternating words are left- and right-semi-symmetric and not
   symmetric.
2. **Exact tuple counts over `ZMod k`**:
   exact closed-form cardinalities for all nine tuple classes of Section 2.5
   (`card_isSymmetricWord`, `card_isUniformWord`, `card_isSymmetricWord_and_not_isUniformWord`,
   `card_isAsymmetricWord`, `card_isAlternatingWord`,
   `card_not_isUniformWord_and_not_isAlternatingWord_and_isSymmetricWord`,
   `card_isLeftSemiSymmetric`, `card_not_isUniformWord_and_isLeftSemiSymmetric`,
   `card_not_isUniformWord_and_not_isAlternatingWord_and_isLeftSemiSymmetric`), right-semi-symmetric
   duals, and bundled `tuple_counts_of_three_le`.

## Main declarations

- `nat_ceil_div_two`
- `IsAlternatingWord.isSymmetricWord_of_odd`, `IsAlternatingWord.not_isSymmetricWord_of_even`,
  `IsAlternatingWord.isLeftSemiSymmetric_of_even`,
  `IsAlternatingWord.not_isLeftSemiSymmetric_of_odd`
- `card_isSymmetricWord`, `card_isUniformWord`, `card_isSymmetricWord_and_not_isUniformWord`,
  `card_isAsymmetricWord`, `card_isAlternatingWord`,
  `card_not_isUniformWord_and_not_isAlternatingWord_and_isSymmetricWord`,
  `card_isLeftSemiSymmetric`, `card_not_isUniformWord_and_isLeftSemiSymmetric`,
  `card_not_isUniformWord_and_not_isAlternatingWord_and_isLeftSemiSymmetric`,
  `tuple_counts_of_three_le`

## Source correspondence

Formalizes Section 2.5 (`\label{lemma:tuple_numbers}`, lines 526–574) of
`arXiv:2507.02526` (`Orientable_tuple_construction_250703_w_bbl.tex`,
`arXiv:2507.02526v1`).

## Formalization notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Rational Ceiling Division and Alternating Parity Properties -/

section Helpers

/-- Exact integer identity `⌈(m : ℚ) / 2⌉₊ = (m + 1) / 2`. -/
theorem nat_ceil_div_two (m : ℕ) : ⌈(m : ℚ) / 2⌉₊ = (m + 1) / 2 := by
  rcases m with _ | m
  · simp
  · rw [Nat.ceil_eq_iff (by omega)]
    rcases Nat.even_or_odd' (m + 1) with ⟨q, hq | hq⟩
    · have hdiv : (m + 1 + 1) / 2 = q := by omega
      have hcast : ((m + 1 : ℕ) : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hq
      have hq1 : 1 ≤ q := by omega
      rw [hdiv, hcast, Nat.cast_sub hq1]
      exact ⟨by linarith, by linarith⟩
    · have hdiv : (m + 1 + 1) / 2 = q + 1 := by omega
      have hcast : ((m + 1 : ℕ) : ℚ) = 2 * (q : ℚ) + 1 := by exact_mod_cast hq
      rw [hdiv, hcast]; push_cast
      exact ⟨by linarith, by linarith⟩

private def symmetricWordEquiv (α : Type*) (n : ℕ) :
    {u : Fin n → α // IsSymmetricWord u} ≃ (Fin ((n + 1) / 2) → α) where
  toFun u i := u.1 ⟨i.1, by omega⟩
  invFun v :=
    ⟨fun j ↦ if hj : j.1 < (n + 1) / 2 then v ⟨j.1, hj⟩ else v ⟨n - 1 - j.1, by omega⟩, by
      rw [isSymmetricWord_iff_index]; intro i hi
      by_cases hi1 : i < (n + 1) / 2
      · by_cases hi2 : n - 1 - i < (n + 1) / 2 <;> simp only [hi1, hi2, ↓reduceDIte]
        · exact congrArg v (Fin.ext (by dsimp; omega))
        · exact congrArg v (Fin.ext (by dsimp; omega))
      · have hi2 : n - 1 - i < (n + 1) / 2 := by omega
        simp only [hi1, hi2, ↓reduceDIte]⟩
  left_inv u := by
    ext ⟨j, hj⟩; dsimp
    split_ifs with hlt
    · rfl
    · exact (isSymmetricWord_iff_index.mp u.2 j hj).symm
  right_inv v := by ext ⟨i, hi⟩; simp [hi]

private lemma sub_sub_mul_pred_eq_sub_sq {k M : ℕ} [NeZero k] :
    M - k - k * (k - 1) = M - k ^ 2 := by
  have hk : 1 ≤ k := NeZero.pos k
  have hsum : k + k * (k - 1) = k ^ 2 := by
    rcases k with _ | k'
    · omega
    · simp [sq, Nat.mul_succ, Nat.add_comm]
  rw [Nat.sub_sub, hsum]

private lemma card_filter_reverseWord_eq {k n : ℕ} [NeZero k]
    (P Q : (Fin n → ZMod k) → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ u, P u ↔ Q (reverseWord u)) :
    #{u : Fin n → ZMod k | P u} = #{u : Fin n → ZMod k | Q u} :=
  Finset.card_bij (fun u _ ↦ reverseWord u)
    (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, (hPQ u).mp (mem_filter.mp hu).2⟩)
    (fun _ _ _ _ h ↦ reverseWord_injective h)
    (fun u hu ↦ ⟨reverseWord u, mem_filter.mpr ⟨mem_univ _,
      (hPQ (reverseWord u)).mpr (by simpa using (mem_filter.mp hu).2)⟩,
      reverseWord_reverseWord u⟩)

/-- Every alternating word of odd length is symmetric. -/
theorem IsAlternatingWord.isSymmetricWord_of_odd {α : Type*} {n : ℕ} (hodd : Odd n)
    {u : Fin n → α} (hu : IsAlternatingWord u) : IsSymmetricWord u := by
  obtain ⟨⟨c₀, c₁, hc⟩, _⟩ := isAlternatingWord_iff.mp hu
  obtain ⟨q, rfl⟩ := hodd
  rw [isSymmetricWord_iff_index]; intro i hi; rw [hc, hc]
  have hpar : Even (2 * q - i) ↔ Even i :=
    ⟨fun ⟨r, hr⟩ ↦ ⟨q - r, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨q - r, by omega⟩⟩
  by_cases hi_ev : Even i <;> simp [hpar, hi_ev]

/-- No alternating word of even length is symmetric. -/
theorem IsAlternatingWord.not_isSymmetricWord_of_even {α : Type*} {n : ℕ} (heven : Even n)
    {u : Fin n → α} (hu : IsAlternatingWord u) : ¬ IsSymmetricWord u := by
  rcases le_or_gt n 1 with hn1 | hn2
  · exact (not_isAlternatingWord_of_le_one hn1 u hu).elim
  · obtain ⟨hne, hc⟩ := (isAlternatingWord_iff_of_two_le hn2).mp hu
    obtain ⟨q, rfl⟩ := heven
    intro hsym
    have h0 : u ⟨0, by omega⟩ = u ⟨q + q - 1, by omega⟩ :=
      isSymmetricWord_iff_index.mp hsym 0 (by omega)
    have hod : ¬ Even (q + q - 1) := by
      rw [show q + q - 1 = 2 * (q - 1) + 1 by omega]; rintro ⟨r, hr⟩; omega
    rw [hc ⟨q + q - 1, by omega⟩] at h0
    exact hne (by simpa [hod] using h0)

/-- Every alternating word of even length is left-semi-symmetric. -/
theorem IsAlternatingWord.isLeftSemiSymmetric_of_even {α : Type*} {n : ℕ} (heven : Even n)
    {u : Fin n → α} (hu : IsAlternatingWord u) : IsLeftSemiSymmetric u := by
  rcases le_or_gt n 1 with hn1 | hn2
  · exact (not_isAlternatingWord_of_le_one hn1 u hu).elim
  · obtain ⟨⟨c₀, c₁, hc⟩, _⟩ := isAlternatingWord_iff.mp hu
    obtain ⟨q, rfl⟩ := heven
    rw [isLeftSemiSymmetric_iff_index]; intro i hi; rw [hc, hc]
    have hpar : Even (q + q - 2 - i) ↔ Even i :=
      ⟨fun ⟨r, hr⟩ ↦ ⟨q - 1 - r, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨q - 1 - r, by omega⟩⟩
    by_cases hi_ev : Even i <;> simp [hpar, hi_ev]

/-- No alternating word of odd length is left-semi-symmetric. -/
theorem IsAlternatingWord.not_isLeftSemiSymmetric_of_odd {α : Type*} {n : ℕ} (hodd : Odd n)
    {u : Fin n → α} (hu : IsAlternatingWord u) : ¬ IsLeftSemiSymmetric u := by
  rcases le_or_gt n 1 with hn1 | hn2
  · exact (not_isAlternatingWord_of_le_one hn1 u hu).elim
  · obtain ⟨q, rfl⟩ := hodd
    obtain ⟨hne, hc⟩ := (isAlternatingWord_iff_of_two_le (by omega)).mp hu
    intro hl
    have h0 : u ⟨0, by omega⟩ = u ⟨2 * q - 1, by omega⟩ :=
      (isLeftSemiSymmetric_iff_index.mp hl 0 (by omega)).trans
        (congrArg u (Fin.ext (by dsimp; omega)))
    have hod : ¬ Even (2 * q - 1) := by
      rw [show 2 * q - 1 = 2 * (q - 1) + 1 by omega]; rintro ⟨r, hr⟩; omega
    rw [hc ⟨2 * q - 1, by omega⟩] at h0
    exact hne (by simpa [hod] using h0)

/-- Every alternating word of even length is right-semi-symmetric. -/
theorem IsAlternatingWord.isRightSemiSymmetric_of_even {α : Type*} {n : ℕ} (heven : Even n)
    {u : Fin n → α} (hu : IsAlternatingWord u) : IsRightSemiSymmetric u :=
  isLeftSemiSymmetric_reverseWord_iff.mp <|
    (isAlternatingWord_reverseWord_iff.mpr hu).isLeftSemiSymmetric_of_even heven

/-- No alternating word of odd length is right-semi-symmetric. -/
theorem IsAlternatingWord.not_isRightSemiSymmetric_of_odd {α : Type*} {n : ℕ} (hodd : Odd n)
    {u : Fin n → α} (hu : IsAlternatingWord u) : ¬ IsRightSemiSymmetric u := fun hr ↦
  (isAlternatingWord_reverseWord_iff.mpr hu).not_isLeftSemiSymmetric_of_odd hodd
    (isLeftSemiSymmetric_reverseWord_iff.mpr hr)

end Helpers

/-! ### 2. Counting Special Types of $k$-ary $n$-Tuples (Section 2.5) -/

section CountingTuples

/-- For `[NeZero k]`, the number of symmetric `k`-ary `n`-tuples is `k ^ ((n + 1) / 2)`. -/
theorem card_isSymmetricWord_eq_pow_div {k : ℕ} [NeZero k] (n : ℕ) :
    #{u : Fin n → ZMod k | IsSymmetricWord u} = k ^ ((n + 1) / 2) := by
  rw [show k ^ ((n + 1) / 2) = #(univ : Finset (Fin ((n + 1) / 2) → ZMod k)) by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]]
  exact Finset.card_bij
    (fun u hu ↦ symmetricWordEquiv (ZMod k) n ⟨u, (mem_filter.mp hu).2⟩)
    (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val ((symmetricWordEquiv (ZMod k) n).injective h))
    (fun v _ ↦
      let u := (symmetricWordEquiv (ZMod k) n).symm v
      ⟨u.1, mem_filter.mpr ⟨mem_univ _, u.2⟩,
        (symmetricWordEquiv (ZMod k) n).apply_symm_apply v⟩)

/-- For `[NeZero k]`, the number of symmetric `k`-ary `n`-tuples is `k ^ ⌈(n : ℚ) / 2⌉₊`. -/
theorem card_isSymmetricWord {k : ℕ} [NeZero k] (n : ℕ) :
    #{u : Fin n → ZMod k | IsSymmetricWord u} = k ^ ⌈(n : ℚ) / 2⌉₊ := by
  rw [nat_ceil_div_two, card_isSymmetricWord_eq_pow_div]

/-- For `[NeZero k]` and `1 ≤ n`, the number of uniform `k`-ary `n`-tuples is `k`. -/
theorem card_isUniformWord {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k | IsUniformWord u} = k := by
  have heq : (univ.filter fun u : Fin n → ZMod k ↦ IsUniformWord u) =
      univ.image (fun c : ZMod k ↦ fun _ : Fin n ↦ c) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image, isUniformWord_iff_exists_const hn]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  rw [heq, card_image_of_injective _ (fun _ _ h ↦ congrFun h ⟨0, hn⟩), card_univ, ZMod.card]

/-- For `[NeZero k]` and `1 ≤ n`, the number of symmetric non-uniform `k`-ary `n`-tuples is
`k ^ ((n + 1) / 2) - k`. -/
theorem card_isSymmetricWord_and_not_isUniformWord_eq_sub_pow_div {k n : ℕ} [NeZero k]
    (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k | IsSymmetricWord u ∧ ¬ IsUniformWord u} = k ^ ((n + 1) / 2) - k := by
  have hfilt : (univ.filter fun u : Fin n → ZMod k ↦ IsSymmetricWord u ∧ ¬ IsUniformWord u) =
      univ.filter IsSymmetricWord \ univ.filter IsUniformWord := by ext u; simp
  have hsub : univ.filter (IsUniformWord (α := ZMod k) (n := n)) ⊆
      univ.filter IsSymmetricWord := fun u hu ↦
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.isSymmetricWord⟩
  rw [hfilt, card_sdiff_of_subset hsub, card_isSymmetricWord_eq_pow_div, card_isUniformWord hn]

/-- For `[NeZero k]` and `1 ≤ n`, the number of symmetric non-uniform `k`-ary `n`-tuples is
`k ^ ⌈(n : ℚ) / 2⌉₊ - k`. -/
theorem card_isSymmetricWord_and_not_isUniformWord {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k | IsSymmetricWord u ∧ ¬ IsUniformWord u} =
      k ^ ⌈(n : ℚ) / 2⌉₊ - k := by
  rw [nat_ceil_div_two, card_isSymmetricWord_and_not_isUniformWord_eq_sub_pow_div hn]

/-- For `[NeZero k]` and `n ≤ 2`, there are no symmetric non-uniform `k`-ary `n`-tuples. -/
theorem card_isSymmetricWord_and_not_isUniformWord_of_le_two {k n : ℕ} [NeZero k] (hn : n ≤ 2) :
    #{u : Fin n → ZMod k | IsSymmetricWord u ∧ ¬ IsUniformWord u} = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun u _ h ↦ h.2 (isUniformWord_of_le_one (by omega) u)
  · rw [card_isSymmetricWord_and_not_isUniformWord_eq_sub_pow_div (by omega),
      show (n + 1) / 2 = 1 by omega, pow_one, Nat.sub_self]

/-- For `[NeZero k]`, the number of asymmetric `k`-ary `n`-tuples is
`k ^ n - k ^ ((n + 1) / 2)`. -/
theorem card_isAsymmetricWord_eq_sub_pow_div {k : ℕ} [NeZero k] (n : ℕ) :
    #{u : Fin n → ZMod k | IsAsymmetricWord u} = k ^ n - k ^ ((n + 1) / 2) := by
  have hfilt : (univ.filter fun u : Fin n → ZMod k ↦ IsAsymmetricWord u) =
      univ \ univ.filter IsSymmetricWord := by ext u; simp [isAsymmetricWord_iff]
  rw [hfilt, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, card_isSymmetricWord_eq_pow_div]

/-- For `[NeZero k]`, the number of asymmetric `k`-ary `n`-tuples is
`k ^ n - k ^ ⌈(n : ℚ) / 2⌉₊`. -/
theorem card_isAsymmetricWord {k : ℕ} [NeZero k] (n : ℕ) :
    #{u : Fin n → ZMod k | IsAsymmetricWord u} = k ^ n - k ^ ⌈(n : ℚ) / 2⌉₊ := by
  rw [nat_ceil_div_two, card_isAsymmetricWord_eq_sub_pow_div]

/-- For `[NeZero k]` and `2 ≤ n`, the number of alternating `k`-ary `n`-tuples is `k * (k - 1)`. -/
theorem card_isAlternatingWord {k n : ℕ} [NeZero k] (hn : 2 ≤ n) :
    #{u : Fin n → ZMod k | IsAlternatingWord u} = k * (k - 1) := by
  let P : Finset (ZMod k × ZMod k) := univ.filter fun p ↦ p.1 ≠ p.2
  have hP : #P = k * (k - 1) := by
    have hdiag : P = univ \ univ.image (fun x : ZMod k ↦ (x, x)) := by ext ⟨x, y⟩; simp [P, eq_comm]
    have hinj : Injective (fun x : ZMod k ↦ (x, x)) := fun _ _ h ↦ (Prod.mk.inj h).1
    rw [hdiag, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hinj, card_univ,
      card_univ, Fintype.card_prod, ZMod.card]
    rcases k with _ | k'
    · exact (NeZero.ne 0 rfl).elim
    · simp only [Nat.add_sub_cancel]
      have hmul : (k' + 1) * (k' + 1) = (k' + 1) * k' + (k' + 1) := by ring
      omega
  rw [← hP]
  refine Finset.card_bij (fun u _ ↦ (u ⟨0, by omega⟩, u ⟨1, by omega⟩))
    (fun u hu ↦
      mem_filter.mpr ⟨mem_univ _, ((isAlternatingWord_iff_of_two_le hn).mp (mem_filter.mp hu).2).1⟩)
    (fun u₁ hu₁ u₂ hu₂ heq ↦ by
      obtain ⟨_, h₁⟩ := (isAlternatingWord_iff_of_two_le hn).mp (mem_filter.mp hu₁).2
      obtain ⟨_, h₂⟩ := (isAlternatingWord_iff_of_two_le hn).mp (mem_filter.mp hu₂).2
      ext i; rw [h₁ i, h₂ i, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2])
    (fun ⟨c₀, c₁⟩ hp ↦ by
      let u : Fin n → ZMod k := fun i ↦ if Even i.1 then c₀ else c₁
      have hu0 : u ⟨0, by omega⟩ = c₀ := by simp [u]
      have hu1 : u ⟨1, by omega⟩ = c₁ := by simp [u]
      refine ⟨u, mem_filter.mpr ⟨mem_univ _, (isAlternatingWord_iff_of_two_le hn).mpr ?_⟩,
        Prod.ext hu0 hu1⟩
      rw [hu0, hu1]; exact ⟨(mem_filter.mp hp).2, fun _ ↦ rfl⟩)

/-- For `[NeZero k]` and `2 ≤ n`, the number of non-uniform non-alternating symmetric `k`-ary
`n`-tuples is `k ^ ((n + 1) / 2) - k ^ 2` when `Odd n` and `k ^ (n / 2) - k` when `Even n`. -/
theorem card_not_isUniformWord_and_not_isAlternatingWord_and_isSymmetricWord {k n : ℕ} [NeZero k]
    (hn : 2 ≤ n) :
    #{u : Fin n → ZMod k | ¬ IsUniformWord u ∧ ¬ IsAlternatingWord u ∧ IsSymmetricWord u} =
      if Odd n then k ^ ((n + 1) / 2) - k ^ 2 else k ^ (n / 2) - k := by
  split_ifs with hodd
  · have hfilt : (univ.filter fun u : Fin n → ZMod k ↦
        ¬ IsUniformWord u ∧ ¬ IsAlternatingWord u ∧ IsSymmetricWord u) =
        (univ.filter fun u ↦ IsSymmetricWord u ∧ ¬ IsUniformWord u) \
          univ.filter IsAlternatingWord := by
      ext u; simp only [mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    have hsub : univ.filter (IsAlternatingWord (α := ZMod k) (n := n)) ⊆
        univ.filter (fun u ↦ IsSymmetricWord u ∧ ¬ IsUniformWord u) := fun u hu ↦
      let ha := (mem_filter.mp hu).2
      mem_filter.mpr ⟨mem_univ _, ha.isSymmetricWord_of_odd hodd, ha.not_isUniformWord⟩
    rw [hfilt, card_sdiff_of_subset hsub,
      card_isSymmetricWord_and_not_isUniformWord_eq_sub_pow_div (by omega),
      card_isAlternatingWord hn, sub_sub_mul_pred_eq_sub_sq]
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have hfilt : (univ.filter fun u : Fin n → ZMod k ↦
        ¬ IsUniformWord u ∧ ¬ IsAlternatingWord u ∧ IsSymmetricWord u) =
        univ.filter (fun u ↦ IsSymmetricWord u ∧ ¬ IsUniformWord u) := by
      ext u; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hnu, _, hs⟩ ↦ ⟨hs, hnu⟩,
        fun ⟨hs, hnu⟩ ↦ ⟨hnu, fun ha ↦ ha.not_isSymmetricWord_of_even heven hs, hs⟩⟩
    obtain ⟨q, _⟩ := heven
    rw [hfilt, card_isSymmetricWord_and_not_isUniformWord_eq_sub_pow_div (by omega),
      show (n + 1) / 2 = n / 2 by omega]

/-- For `[NeZero k]` and `1 ≤ n`, the number of left-semi-symmetric `k`-ary `n`-tuples is
`k ^ ((n + 2) / 2)`. -/
theorem card_isLeftSemiSymmetric_eq_pow_div {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k | IsLeftSemiSymmetric u} = k ^ ((n + 2) / 2) := by
  let S := (univ.filter (IsSymmetricWord (α := ZMod k) (n := n - 1))) ×ˢ (univ : Finset (ZMod k))
  have hbij : #{u : Fin n → ZMod k | IsLeftSemiSymmetric u} = #S := by
    symm
    refine Finset.card_bij (fun p _ ↦ snocWord p.1 p.2)
      (fun p hp ↦ by
        simp only [S, mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
        rwa [isLeftSemiSymmetric_snocWord])
      (fun _ _ _ _ h ↦ Prod.ext ((snocWord_inj hn).mp h).1 ((snocWord_inj hn).mp h).2)
      (fun u hu ↦ by
        simp only [S, mem_product, mem_filter, mem_univ, true_and, and_true] at hu ⊢
        exact ⟨(wordPrefix u, u ⟨n - 1, by omega⟩), isLeftSemiSymmetric_iff.mp hu,
          snocWord_wordPrefix_last hn u⟩)
  rw [hbij, card_product, card_isSymmetricWord_eq_pow_div, card_univ, ZMod.card, ← pow_succ,
    show (n - 1 + 1) / 2 + 1 = (n + 2) / 2 by omega]

/-- For `[NeZero k]` and `1 ≤ n`, the number of left-semi-symmetric `k`-ary `n`-tuples is
`k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊`. -/
theorem card_isLeftSemiSymmetric {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k | IsLeftSemiSymmetric u} = k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ := by
  rw [nat_ceil_div_two (n + 1), card_isLeftSemiSymmetric_eq_pow_div hn]

/-- For `[NeZero k]` and `1 ≤ n`, the number of non-uniform left-semi-symmetric `k`-ary `n`-tuples
is `k ^ ((n + 2) / 2) - k`. -/
theorem card_not_isUniformWord_and_isLeftSemiSymmetric_eq_sub_pow_div {k n : ℕ} [NeZero k]
    (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k | ¬ IsUniformWord u ∧ IsLeftSemiSymmetric u} =
      k ^ ((n + 2) / 2) - k := by
  have hfilt : (univ.filter fun u : Fin n → ZMod k ↦ ¬ IsUniformWord u ∧ IsLeftSemiSymmetric u) =
      univ.filter IsLeftSemiSymmetric \ univ.filter IsUniformWord := by ext u; simp [and_comm]
  have hsub : univ.filter (IsUniformWord (α := ZMod k) (n := n)) ⊆
      univ.filter IsLeftSemiSymmetric := fun u hu ↦
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.isLeftSemiSymmetric⟩
  rw [hfilt, card_sdiff_of_subset hsub, card_isLeftSemiSymmetric_eq_pow_div hn,
    card_isUniformWord hn]

/-- For `[NeZero k]` and `1 ≤ n`, the number of non-uniform left-semi-symmetric `k`-ary `n`-tuples
is `k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ - k`. -/
theorem card_not_isUniformWord_and_isLeftSemiSymmetric {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k | ¬ IsUniformWord u ∧ IsLeftSemiSymmetric u} =
      k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ - k := by
  rw [nat_ceil_div_two (n + 1), card_not_isUniformWord_and_isLeftSemiSymmetric_eq_sub_pow_div hn]

/-- For `[NeZero k]` and `1 ≤ n`, the number of non-uniform non-alternating left-semi-symmetric
`k`-ary `n`-tuples is `k ^ ((n + 2) / 2) - k ^ 2` when `Even n` and `k ^ ((n + 1) / 2) - k` when
`Odd n`. -/
theorem card_not_isUniformWord_and_not_isAlternatingWord_and_isLeftSemiSymmetric {k n : ℕ}
    [NeZero k] (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k |
        ¬ IsUniformWord u ∧ ¬ IsAlternatingWord u ∧ IsLeftSemiSymmetric u} =
      if Even n then k ^ ((n + 2) / 2) - k ^ 2 else k ^ ((n + 1) / 2) - k := by
  split_ifs with heven
  · have hn2 : 2 ≤ n := by obtain ⟨q, rfl⟩ := heven; omega
    have hfilt : (univ.filter fun u : Fin n → ZMod k ↦
        ¬ IsUniformWord u ∧ ¬ IsAlternatingWord u ∧ IsLeftSemiSymmetric u) =
        (univ.filter fun u ↦ ¬ IsUniformWord u ∧ IsLeftSemiSymmetric u) \
          univ.filter IsAlternatingWord := by
      ext u; simp only [mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    have hsub : univ.filter (IsAlternatingWord (α := ZMod k) (n := n)) ⊆
        univ.filter (fun u ↦ ¬ IsUniformWord u ∧ IsLeftSemiSymmetric u) := fun u hu ↦
      let ha := (mem_filter.mp hu).2
      mem_filter.mpr ⟨mem_univ _, ha.not_isUniformWord, ha.isLeftSemiSymmetric_of_even heven⟩
    rw [hfilt, card_sdiff_of_subset hsub,
      card_not_isUniformWord_and_isLeftSemiSymmetric_eq_sub_pow_div hn,
      card_isAlternatingWord hn2, sub_sub_mul_pred_eq_sub_sq]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have hfilt : (univ.filter fun u : Fin n → ZMod k ↦
        ¬ IsUniformWord u ∧ ¬ IsAlternatingWord u ∧ IsLeftSemiSymmetric u) =
        univ.filter (fun u ↦ ¬ IsUniformWord u ∧ IsLeftSemiSymmetric u) := by
      ext u; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hnu, _, hl⟩ ↦ ⟨hnu, hl⟩,
        fun ⟨hnu, hl⟩ ↦ ⟨hnu, fun ha ↦ ha.not_isLeftSemiSymmetric_of_odd hodd hl, hl⟩⟩
    obtain ⟨q, _⟩ := hodd
    rw [hfilt, card_not_isUniformWord_and_isLeftSemiSymmetric_eq_sub_pow_div hn,
      show (n + 2) / 2 = (n + 1) / 2 by omega]

/-- For `[NeZero k]` and `1 ≤ n`, the number of right-semi-symmetric `k`-ary `n`-tuples is
`k ^ ((n + 2) / 2)`. -/
theorem card_isRightSemiSymmetric_eq_pow_div {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k | IsRightSemiSymmetric u} = k ^ ((n + 2) / 2) :=
  (card_filter_reverseWord_eq IsRightSemiSymmetric IsLeftSemiSymmetric
    fun _ ↦ isLeftSemiSymmetric_reverseWord_iff.symm).trans
    (card_isLeftSemiSymmetric_eq_pow_div hn)

/-- For `[NeZero k]` and `1 ≤ n`, the number of right-semi-symmetric `k`-ary `n`-tuples is
`k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊`. -/
theorem card_isRightSemiSymmetric {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k | IsRightSemiSymmetric u} = k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ := by
  rw [nat_ceil_div_two (n + 1), card_isRightSemiSymmetric_eq_pow_div hn]

/-- For `[NeZero k]` and `1 ≤ n`, the number of non-uniform right-semi-symmetric `k`-ary `n`-tuples
is `k ^ ((n + 2) / 2) - k`. -/
theorem card_not_isUniformWord_and_isRightSemiSymmetric_eq_sub_pow_div {k n : ℕ} [NeZero k]
    (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k | ¬ IsUniformWord u ∧ IsRightSemiSymmetric u} =
      k ^ ((n + 2) / 2) - k :=
  (card_filter_reverseWord_eq (fun u ↦ ¬ IsUniformWord u ∧ IsRightSemiSymmetric u)
    (fun u ↦ ¬ IsUniformWord u ∧ IsLeftSemiSymmetric u) fun _ ↦ by
      simp [isUniformWord_reverseWord_iff, isLeftSemiSymmetric_reverseWord_iff]).trans
    (card_not_isUniformWord_and_isLeftSemiSymmetric_eq_sub_pow_div hn)

/-- For `[NeZero k]` and `1 ≤ n`, the number of non-uniform right-semi-symmetric `k`-ary `n`-tuples
is `k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ - k`. -/
theorem card_not_isUniformWord_and_isRightSemiSymmetric {k n : ℕ} [NeZero k] (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k | ¬ IsUniformWord u ∧ IsRightSemiSymmetric u} =
      k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ - k := by
  rw [nat_ceil_div_two (n + 1), card_not_isUniformWord_and_isRightSemiSymmetric_eq_sub_pow_div hn]

/-- For `[NeZero k]` and `1 ≤ n`, the number of non-uniform non-alternating right-semi-symmetric
`k`-ary `n`-tuples is `k ^ ((n + 2) / 2) - k ^ 2` when `Even n` and `k ^ ((n + 1) / 2) - k` when
`Odd n`. -/
theorem card_not_isUniformWord_and_not_isAlternatingWord_and_isRightSemiSymmetric {k n : ℕ}
    [NeZero k] (hn : 1 ≤ n) :
    #{u : Fin n → ZMod k |
        ¬ IsUniformWord u ∧ ¬ IsAlternatingWord u ∧ IsRightSemiSymmetric u} =
      if Even n then k ^ ((n + 2) / 2) - k ^ 2 else k ^ ((n + 1) / 2) - k :=
  (card_filter_reverseWord_eq
    (fun u ↦ ¬ IsUniformWord u ∧ ¬ IsAlternatingWord u ∧ IsRightSemiSymmetric u)
    (fun u ↦ ¬ IsUniformWord u ∧ ¬ IsAlternatingWord u ∧ IsLeftSemiSymmetric u) fun _ ↦ by
      simp [isUniformWord_reverseWord_iff, isAlternatingWord_reverseWord_iff,
        isLeftSemiSymmetric_reverseWord_iff]).trans
    (card_not_isUniformWord_and_not_isAlternatingWord_and_isLeftSemiSymmetric hn)

/-- Bundled enumeration of all nine `k`-ary `n`-tuple classes for `[NeZero k]` and `3 ≤ n`. -/
theorem tuple_counts_of_three_le {k n : ℕ} [NeZero k] (hn : 3 ≤ n) :
    #{u : Fin n → ZMod k | IsSymmetricWord u} = k ^ ⌈(n : ℚ) / 2⌉₊ ∧
      #{u : Fin n → ZMod k | IsUniformWord u} = k ∧
      #{u : Fin n → ZMod k | IsSymmetricWord u ∧ ¬ IsUniformWord u} = k ^ ⌈(n : ℚ) / 2⌉₊ - k ∧
      #{u : Fin n → ZMod k | IsAsymmetricWord u} = k ^ n - k ^ ⌈(n : ℚ) / 2⌉₊ ∧
      #{u : Fin n → ZMod k | IsAlternatingWord u} = k * (k - 1) ∧
      #{u : Fin n → ZMod k | ¬ IsUniformWord u ∧ ¬ IsAlternatingWord u ∧ IsSymmetricWord u} =
        (if Odd n then k ^ ((n + 1) / 2) - k ^ 2 else k ^ (n / 2) - k) ∧
      #{u : Fin n → ZMod k | IsLeftSemiSymmetric u} = k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ ∧
      #{u : Fin n → ZMod k | ¬ IsUniformWord u ∧ IsLeftSemiSymmetric u} =
        k ^ ⌈((n + 1 : ℕ) : ℚ) / 2⌉₊ - k ∧
      #{u : Fin n → ZMod k | ¬ IsUniformWord u ∧ ¬ IsAlternatingWord u ∧ IsLeftSemiSymmetric u} =
        (if Even n then k ^ ((n + 2) / 2) - k ^ 2 else k ^ ((n + 1) / 2) - k) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  exact ⟨card_isSymmetricWord n, card_isUniformWord hn1,
    card_isSymmetricWord_and_not_isUniformWord hn1, card_isAsymmetricWord n,
    card_isAlternatingWord hn2,
    card_not_isUniformWord_and_not_isAlternatingWord_and_isSymmetricWord hn2,
    card_isLeftSemiSymmetric hn1, card_not_isUniformWord_and_isLeftSemiSymmetric hn1,
    card_not_isUniformWord_and_not_isAlternatingWord_and_isLeftSemiSymmetric hn1⟩

end CountingTuples

end Papers.arxiv_2507_02526
