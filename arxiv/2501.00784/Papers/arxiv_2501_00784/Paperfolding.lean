module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Cloitre's Self-Generating
   Sequence", arXiv:2501.00784v1, https://arxiv.org/abs/2501.00784v1. Original paper copyright (c)
   2025 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.HigherPaperfolding
public import Mathlib.Data.Int.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Ring

/-!
# Paperfolding Sequences

This module formalizes the paperfolding sequence foundations from Section 2 and Section 7 of
Jeffrey Shallit, *Cloitre's Self-Generating Sequence* (`arXiv:2501.00784v1`), in Lean with standard
axioms:

1. **Finite paperfolding words (`paperfoldingWord`)**: defined inductively for finite unfolding
   instruction words `f : List ℤ` by `P_ε = ε` and `P_{f a} = P_f ++ [a] ++ (-P_f)^R`. We establish
   the length formula `(paperfoldingWord f).length = 2 ^ f.length - 1`, `{-1, 1}`-alphabet
   closure, prefix monotonicity under word extension, the small-word evaluations `P_1`, `P_{11}`,
   and `P_{111}`, and the exact closed-form `2`-adic indexing formula at position `i - 1` (`1 ≤ i`).
2. **Infinite paperfolding sequences (`infPaperfolding`)**: the `1`-indexed sequence `P_f` for
   `f : ℕ → ℤ` (with `infPaperfolding f 0 = 1`), its binary recurrences `infPaperfolding_two_mul`,
   `infPaperfolding_two_mul_add_one`, `infPaperfolding_four_mul_add_one`, and
   `infPaperfolding_four_mul_add_three`, dyadic evaluation `infPaperfolding f (2 ^ n) = f n`,
   prefix-coherence uniqueness (`existsUnique_infPaperfolding`), and uncountability of the family
   of `{-1, 1}` paperfolding sequences (`not_countable_infPaperfolding`).
3. **Regular and `{0, 1}` paperfolding sequences (`regPaperfolding`, `regQ`, `genQ`)**: the
   regular `{-1, 1}` sequence `regPaperfolding`, the regular `{0, 1}` sequence `regQ` built on
   `TauCeti.higherPaperfolding 1`, exact bridges `regPaperfolding n = (-1 : ℤ) ^ regQ n` and
   correspondences with `TauCeti.paperfolding`, and the general `{0, 1}` paperfolding sequence
   `genQ f` supporting Section 7 extensions to arbitrary unfolding sequences.

## Main declarations

- `Papers.arxiv_2501_00784.paperfoldingWord`, `paperfoldingWord_nil`,
  `paperfoldingWord_append_singleton`, `length_paperfoldingWord`,
  `mem_paperfoldingWord_of_mem`, `paperfoldingWord_prefix_append_singleton`,
  `paperfoldingWord_prefix_of_prefix`, `factorization_two_lt_of_le_length_paperfoldingWord`,
  `paperfoldingWord_getElem`, `paperfoldingWord_getElem_eq_infPaperfolding`.
- `Papers.arxiv_2501_00784.infPaperfolding`, `infPaperfolding_def`, `infPaperfolding_zero`,
  `infPaperfolding_two_mul`, `infPaperfolding_two_mul_add_one`,
  `infPaperfolding_four_mul_add_one`, `infPaperfolding_four_mul_add_three`,
  `infPaperfolding_two_pow`, `infPaperfolding_mem_pm_one`,
  `existsUnique_infPaperfolding`, `not_countable_infPaperfolding`.
- `Papers.arxiv_2501_00784.regPaperfolding`, `regPaperfolding_def`,
  `regPaperfolding_zero`, `regPaperfolding_two_mul`, `regPaperfolding_two_mul_add_one`,
  `regPaperfolding_four_mul_add_one`, `regPaperfolding_four_mul_add_three`,
  `regPaperfolding_two_pow`, `regPaperfolding_eq_one_or_neg_one`.
- `Papers.arxiv_2501_00784.regQ`, `regQ_def`, `regQ_zero`, `regQ_two_mul`,
  `regQ_two_mul_add_one`, `regQ_four_mul_add_one`, `regQ_four_mul_add_three`, `regQ_lt_two`,
  `regQ_eq_zero_or_one`, `regPaperfolding_eq_neg_one_pow`,
  `regPaperfolding_succ_eq_tauCeti_paperfolding`, `regQ_succ_eq_tauCeti_paperfolding`.
- `Papers.arxiv_2501_00784.genQ`, `genQ_def`, `genQ_zero`, `genQ_two_mul`,
  `genQ_two_mul_add_one`, `genQ_lt_two`, `genQ_eq_zero_or_one`,
  `infPaperfolding_eq_neg_one_pow_genQ`, `genQ_const_one`.

## Source correspondence

- Section 2 (`cloitre.tex`, Equation `\eqref{fund}`): `paperfoldingWord`,
  `paperfoldingWord_nil`, `paperfoldingWord_append_singleton`.
- Section 2 (`cloitre.tex`, lines 173–187): prefix coherence (`paperfoldingWord_prefix_of_prefix`,
  `existsUnique_infPaperfolding`), dyadic identity (`infPaperfolding_two_pow`), and
  uncountability (`not_countable_infPaperfolding`).
- Section 2 (`cloitre.tex`, lines 188–199): `regPaperfolding` and concrete words
  `paperfoldingWord_one`, `paperfoldingWord_one_one`, `paperfoldingWord_one_one_one`.
- Section 3 & Section 4 (`cloitre.tex`, lines 210–212, 296–301): `regQ`,
  `regPaperfolding_eq_neg_one_pow`, `regQ_two_mul`, `regQ_four_mul_add_one`,
  `regQ_four_mul_add_three`.
- Section 7 (`cloitre.tex`): `genQ`, `infPaperfolding_eq_neg_one_pow_genQ`,
  `genQ_const_one`, `paperfoldingWord_prefix_infPaperfolding`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00784

/-! ### Private `2`-adic arithmetic helpers -/

private lemma exists_two_pow_mul_odd {n : ℕ} (hn : n ≠ 0) :
    ∃ v u : ℕ, Odd u ∧ 2 ^ v * u = n :=
  ⟨n.factorization 2, ordCompl[2] n,
    Nat.odd_iff.mpr (by have := Nat.not_dvd_ordCompl Nat.prime_two hn; omega),
    Nat.ordProj_mul_ordCompl_eq_self n 2⟩

private lemma factorization_two_and_ordCompl_of_eq {n v u : ℕ} (hu : Odd u)
    (h : 2 ^ v * u = n) :
    n.factorization 2 = v ∧ ordCompl[2] n = u := by
  have hu0 : u ≠ 0 := hu.pos.ne'
  have hnot2 : ¬ 2 ∣ u := by have := Nat.odd_iff.mp hu; omega
  have hv : n.factorization 2 = v := by
    rw [← h, Nat.factorization_mul (by positivity) hu0, Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero]
  refine ⟨hv, ?_⟩
  rw [hv, ← h, Nat.mul_div_cancel_left u (Nat.two_pow_pos v)]

/-! ### Finite paperfolding words -/

/-- The finite paperfolding word `P_f` associated with a finite list of unfolding instructions
`f : List ℤ`, defined by `P_ε = ε` and `P_{f a} = P_f ++ [a] ++ (-P_f)^R`. -/
def paperfoldingWord (f : List ℤ) : List ℤ :=
  List.rec [] (fun a _ ih ↦ ih ++ [a] ++ ih.reverse.map (- ·)) f.reverse

/-- Value of `paperfoldingWord` on the empty list `[]`. -/
@[simp, grind =]
theorem paperfoldingWord_nil : paperfoldingWord [] = [] := (rfl)

/-- Fundamental recurrence `P_{f a} = P_f ++ [a] ++ (-P_f)^R` for `paperfoldingWord`. -/
@[simp, grind =]
theorem paperfoldingWord_append_singleton (f : List ℤ) (a : ℤ) :
    paperfoldingWord (f ++ [a]) =
      paperfoldingWord f ++ [a] ++ (paperfoldingWord f).reverse.map (- ·) := by
  unfold paperfoldingWord
  rw [List.reverse_append]
  rfl

/-- Value of `paperfoldingWord` on a singleton list `[a]`. -/
@[simp, grind =]
theorem paperfoldingWord_singleton (a : ℤ) : paperfoldingWord [a] = [a] := by
  simpa using paperfoldingWord_append_singleton [] a

/-- The length of `paperfoldingWord f` is `2 ^ f.length - 1`. -/
@[simp, grind =]
theorem length_paperfoldingWord (f : List ℤ) :
    (paperfoldingWord f).length = 2 ^ f.length - 1 := by
  induction f using List.reverseRecOn with
  | nil => simp
  | append_singleton f a ih =>
    have hpos : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
    simp only [paperfoldingWord_append_singleton, List.length_append, List.length_singleton,
      List.length_map, List.length_reverse, ih]
    rw [pow_succ']
    omega

/-- Every entry of `paperfoldingWord f` lies in `{-1, 1}` whenever every entry of `f` lies in
`{-1, 1}`. -/
theorem mem_paperfoldingWord_of_mem {f : List ℤ} (hf : ∀ x ∈ f, x = 1 ∨ x = -1) :
    ∀ x ∈ paperfoldingWord f, x = 1 ∨ x = -1 := by
  induction f using List.reverseRecOn with
  | nil => simp
  | append_singleton f a ih =>
    have ha : a = 1 ∨ a = -1 := hf a (by simp)
    have hf' : ∀ x ∈ f, x = 1 ∨ x = -1 := fun x hx ↦ hf x (by simp [hx])
    intro x hx
    simp only [paperfoldingWord_append_singleton, List.mem_append, List.mem_singleton,
      List.mem_map, List.mem_reverse] at hx
    rcases hx with (hx | rfl) | ⟨y, hy, rfl⟩
    · exact ih hf' x hx
    · exact ha
    · rcases ih hf' y hy with rfl | rfl <;> simp

/-- `paperfoldingWord f` is a prefix of `paperfoldingWord (f ++ [a])`. -/
theorem paperfoldingWord_prefix_append_singleton (f : List ℤ) (a : ℤ) :
    paperfoldingWord f <+: paperfoldingWord (f ++ [a]) := by
  rw [paperfoldingWord_append_singleton, List.append_assoc]
  exact List.prefix_append _ _

/-- `paperfoldingWord` is monotone with respect to the prefix order on `List ℤ`. -/
theorem paperfoldingWord_prefix_of_prefix {f g : List ℤ} (h : f <+: g) :
    paperfoldingWord f <+: paperfoldingWord g := by
  obtain ⟨t, rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    rw [← List.append_assoc]
    exact ih.trans (paperfoldingWord_prefix_append_singleton _ _)

/-- Concrete evaluation `P_1 = 1` for `paperfoldingWord`. -/
theorem paperfoldingWord_one : paperfoldingWord [1] = [1] := (rfl)

/-- Concrete evaluation `P_{11} = 1, 1, -1` for `paperfoldingWord`. -/
theorem paperfoldingWord_one_one : paperfoldingWord [1, 1] = [1, 1, -1] := (rfl)

/-- Concrete evaluation `P_{111} = 1, 1, -1, 1, 1, -1, -1` for `paperfoldingWord`. -/
theorem paperfoldingWord_one_one_one :
    paperfoldingWord [1, 1, 1] = [1, 1, -1, 1, 1, -1, -1] := (rfl)

private theorem paperfoldingWord_spec (f : List ℤ) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ (paperfoldingWord f).length) :
    ∃ hv : i.factorization 2 < f.length,
      (paperfoldingWord f)[i - 1]'(by omega) =
        if ((ordCompl[2] i - 1) / 2) % 2 = 0 then f[i.factorization 2]'hv
        else -f[i.factorization 2]'hv := by
  induction f using List.reverseRecOn generalizing i with
  | nil =>
    simp at hi2
    omega
  | append_singleton f a ih =>
    set L : ℕ := (paperfoldingWord f).length
    have hL : L = 2 ^ f.length - 1 := length_paperfoldingWord f
    have hlen : (paperfoldingWord (f ++ [a])).length = 2 * L + 1 := by
      have hpos : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
      rw [length_paperfoldingWord, List.length_append, List.length_singleton, pow_succ']
      omega
    have hi2' : i ≤ 2 * L + 1 := hlen ▸ hi2
    rcases lt_trichotomy i (L + 1) with hiL | rfl | hiL
    · obtain ⟨hv, hget⟩ := ih i hi1 (by omega)
      have hv' : i.factorization 2 < (f ++ [a]).length := by simp; omega
      refine ⟨hv', ?_⟩
      have hpref : (paperfoldingWord (f ++ [a]))[i - 1]'(by omega) =
          (paperfoldingWord f)[i - 1]'(by omega) := by
        simp only [paperfoldingWord_append_singleton, List.append_assoc]
        exact List.getElem_append_left (by omega)
      rw [hpref, hget, List.getElem_append_left hv]
    · have hpow : L + 1 = 2 ^ f.length := by
        have hpos : 1 ≤ 2 ^ f.length := Nat.one_le_two_pow
        omega
      have hmul : 2 ^ f.length * 1 = L + 1 := by rw [mul_one, hpow]
      obtain ⟨hv_eq, hord_eq⟩ := factorization_two_and_ordCompl_of_eq odd_one hmul
      have hv' : (L + 1).factorization 2 < (f ++ [a]).length := by simp [hv_eq]
      refine ⟨hv', ?_⟩
      have hmid : (paperfoldingWord (f ++ [a]))[(L + 1) - 1]'(by omega) = a := by
        have hsub : (L + 1) - 1 = L := by omega
        simp only [hsub, paperfoldingWord_append_singleton]
        rw [List.getElem_append_left (by simp [L])]
        simp [L]
      have hf_mid : (f ++ [a])[(L + 1).factorization 2]'hv' = a := by
        simp_rw [hv_eq]
        simp
      rw [hmid, hf_mid, hord_eq]
      simp
    · set j : ℕ := 2 * L + 2 - i
      have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ L := by omega
      obtain ⟨hvj, hgetj⟩ := ih j hj1 hj2
      obtain ⟨v, u, hu_odd, hj_eq⟩ := exists_two_pow_mul_odd (by omega : j ≠ 0)
      obtain ⟨hv_j, hord_j⟩ := factorization_two_and_ordCompl_of_eq hu_odd hj_eq
      have hv_lt : v < f.length := by omega
      set d : ℕ := f.length - v - 1
      have hfl : f.length = v + (d + 1) := by omega
      have hu_pos : 1 ≤ u := hu_odd.pos
      have hu_lt : u < 2 ^ (d + 1) := by
        have hlt_pow : 2 ^ v * u < 2 ^ v * 2 ^ (d + 1) := by
          rw [hj_eq, ← pow_add, ← hfl]
          omega
        exact Nat.lt_of_mul_lt_mul_left hlt_pow
      have hpow_d1 : 2 ^ (d + 1) < 2 ^ (d + 2) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      set u' : ℕ := 2 ^ (d + 2) - u
      have hu'_odd : Odd u' := by
        have heven : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [pow_succ']
        have hu_mod : u % 2 = 1 := Nat.odd_iff.mp hu_odd
        exact Nat.odd_iff.mpr (by omega)
      have hi_eq : 2 ^ v * u' = i := by
        have hpow_f1 : 2 ^ (f.length + 1) = 2 ^ v * 2 ^ (d + 2) := by
          rw [show f.length + 1 = v + (d + 2) by omega, pow_add]
        have hij : i + j = 2 ^ (f.length + 1) := by omega
        rw [Nat.mul_sub, ← hpow_f1, hj_eq]
        omega
      obtain ⟨hv_i, hord_i⟩ := factorization_two_and_ordCompl_of_eq hu'_odd hi_eq
      have hv' : i.factorization 2 < (f ++ [a]).length := by simp; omega
      refine ⟨hv', ?_⟩
      have hright : (paperfoldingWord (f ++ [a]))[i - 1]'(by omega) =
          -(paperfoldingWord f)[j - 1]'(by omega) := by
        have hge : (paperfoldingWord f ++ [a]).length ≤ i - 1 := by simp; omega
        simp only [paperfoldingWord_append_singleton]
        rw [List.getElem_append_right hge, List.getElem_map, List.getElem_reverse]
        have hlen_prefix : (paperfoldingWord f ++ [a]).length = L + 1 := by simp [L]
        have hidx : (paperfoldingWord f).length - 1 - (i - 1 - (paperfoldingWord f ++ [a]).length) =
            j - 1 := by
          rw [hlen_prefix]
          change L - 1 - (i - 1 - (L + 1)) = j - 1
          omega
        simp_rw [hidx]
      have hf_eq : (f ++ [a])[i.factorization 2]'hv' = f[j.factorization 2]'hvj := by
        simp only [hv_i, hv_j]
        exact List.getElem_append_left hv_lt
      have hpar : (((ordCompl[2] i - 1) / 2) % 2 = 0) ↔
          ¬ (((ordCompl[2] j - 1) / 2) % 2 = 0) := by
        rw [hord_i, hord_j]
        set m_j : ℕ := (u - 1) / 2
        have hu_mod : u % 2 = 1 := Nat.odd_iff.mp hu_odd
        have hu_eq : u = 2 * m_j + 1 := by omega
        have hpow_even : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
        have hpow_d2 : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [pow_succ', hpow_even]; ring
        have hmj_lt : m_j < 2 * 2 ^ d := by rw [← hpow_even]; omega
        have hsub_i : (2 ^ (d + 2) - u - 1) / 2 = 2 * 2 ^ d - m_j - 1 := by
          rw [hpow_d2, hu_eq]
          omega
        change ((2 ^ (d + 2) - u - 1) / 2) % 2 = 0 ↔ ¬ m_j % 2 = 0
        rw [hsub_i]
        omega
      rw [hright, hgetj, hf_eq]
      by_cases hjpar : ((ordCompl[2] j - 1) / 2) % 2 = 0 <;> simp [hpar, hjpar]

/-- For `1 ≤ i ≤ (paperfoldingWord f).length`, the `2`-adic valuation `i.factorization 2` is
strictly less than `f.length`. -/
theorem factorization_two_lt_of_le_length_paperfoldingWord {f : List ℤ} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ (paperfoldingWord f).length) :
    i.factorization 2 < f.length :=
  (paperfoldingWord_spec f i hi1 hi2).1

/-- Exact closed-form indexing formula for `paperfoldingWord f`: for `1 ≤ i` and
`i ≤ (paperfoldingWord f).length`, writing `v := i.factorization 2` and
`m := (ordCompl[2] i - 1) / 2`, we have `(paperfoldingWord f)[i - 1] = f[v]` when `m` is even
and `-f[v]` when `m` is odd. -/
theorem paperfoldingWord_getElem {f : List ℤ} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ (paperfoldingWord f).length) :
    (paperfoldingWord f)[i - 1] =
      if ((ordCompl[2] i - 1) / 2) % 2 = 0 then
        f[i.factorization 2]'(factorization_two_lt_of_le_length_paperfoldingWord hi1 hi2)
      else
        -f[i.factorization 2]'(factorization_two_lt_of_le_length_paperfoldingWord hi1 hi2) :=
  (paperfoldingWord_spec f i hi1 hi2).2

/-! ### Infinite paperfolding sequences -/

/-- The `1`-indexed infinite paperfolding sequence `P_f : ℕ → ℤ` associated with an infinite
unfolding instruction sequence `f : ℕ → ℤ` (with `infPaperfolding f 0 = 1`). For `n ≥ 1`, writing
`n = 2 ^ v * (2 * m + 1)`, `infPaperfolding f n` equals `f v` if `m` is even and `-f v` if `m` is
odd. -/
def infPaperfolding (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 1
  else if ((ordCompl[2] n - 1) / 2) % 2 = 0 then f (n.factorization 2)
  else -f (n.factorization 2)

/-- Definitional unfolding of `infPaperfolding`. -/
theorem infPaperfolding_def (f : ℕ → ℤ) (n : ℕ) :
    infPaperfolding f n =
      if n = 0 then 1
      else if ((ordCompl[2] n - 1) / 2) % 2 = 0 then f (n.factorization 2)
      else -f (n.factorization 2) := (rfl)

/-- At index `0`, `infPaperfolding f 0 = 1`. -/
@[simp, grind =]
theorem infPaperfolding_zero (f : ℕ → ℤ) : infPaperfolding f 0 = 1 := (rfl)

/-- Doubling a positive index `k ≥ 1` shifts the unfolding instruction sequence:
`infPaperfolding f (2 * k) = infPaperfolding (fun i ↦ f (i + 1)) k`. -/
@[simp, grind =]
theorem infPaperfolding_two_mul (f : ℕ → ℤ) {k : ℕ} (hk : 1 ≤ k) :
    infPaperfolding f (2 * k) = infPaperfolding (fun i ↦ f (i + 1)) k := by
  obtain ⟨v, u, hu_odd, hk_eq⟩ := exists_two_pow_mul_odd (by omega : k ≠ 0)
  obtain ⟨hv_k, hord_k⟩ := factorization_two_and_ordCompl_of_eq hu_odd hk_eq
  have h2k_eq : 2 ^ (v + 1) * u = 2 * k := by rw [pow_succ', mul_assoc, hk_eq]
  obtain ⟨hv_2k, hord_2k⟩ := factorization_two_and_ordCompl_of_eq hu_odd h2k_eq
  have hk0 : k ≠ 0 := by omega
  have h2k0 : 2 * k ≠ 0 := by omega
  rw [infPaperfolding_def, infPaperfolding_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h2k0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), hord_2k, hord_k, hv_2k, hv_k]

/-- Unconditional doubling recurrence for `infPaperfolding`, including `k = 0`. -/
theorem infPaperfolding_two_mul_all (f : ℕ → ℤ) (k : ℕ) :
    infPaperfolding f (2 * k) = infPaperfolding (fun i ↦ f (i + 1)) k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact infPaperfolding_two_mul f (Nat.pos_of_ne_zero hk)

/-- At odd indices `2 * k + 1`, `infPaperfolding f (2 * k + 1)` alternates between `f 0` and
`-f 0` according to the parity of `k`. -/
@[simp, grind =]
theorem infPaperfolding_two_mul_add_one (f : ℕ → ℤ) (k : ℕ) :
    infPaperfolding f (2 * k + 1) = if k % 2 = 0 then f 0 else -f 0 := by
  have hodd : Odd (2 * k + 1) := odd_two_mul_add_one k
  have hmul : 2 ^ 0 * (2 * k + 1) = 2 * k + 1 := by simp
  obtain ⟨hv, hord⟩ := factorization_two_and_ordCompl_of_eq hodd hmul
  have hne : 2 * k + 1 ≠ 0 := Nat.succ_ne_zero _
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [infPaperfolding_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hord, hv, hdiv]

/-- At indices `4 * k + 1`, `infPaperfolding f (4 * k + 1) = f 0`. -/
@[simp, grind =]
theorem infPaperfolding_four_mul_add_one (f : ℕ → ℤ) (k : ℕ) :
    infPaperfolding f (4 * k + 1) = f 0 := by
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, infPaperfolding_two_mul_add_one]
  simp

/-- At indices `4 * k + 3`, `infPaperfolding f (4 * k + 3) = -f 0`. -/
@[simp, grind =]
theorem infPaperfolding_four_mul_add_three (f : ℕ → ℤ) (k : ℕ) :
    infPaperfolding f (4 * k + 3) = -f 0 := by
  rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, infPaperfolding_two_mul_add_one]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [hmod]

/-- At index `1`, `infPaperfolding f 1 = f 0`. -/
@[simp, grind =]
theorem infPaperfolding_one (f : ℕ → ℤ) : infPaperfolding f 1 = f 0 := by
  simpa using infPaperfolding_four_mul_add_one f 0

/-- At every power of two `2 ^ n`, `infPaperfolding f (2 ^ n) = f n`. -/
@[simp, grind =]
theorem infPaperfolding_two_pow (f : ℕ → ℤ) (n : ℕ) :
    infPaperfolding f (2 ^ n) = f n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ', infPaperfolding_two_mul f hpos, ih]

/-- Every value of `infPaperfolding f` lies in `{-1, 1}` whenever every value of `f` lies in
`{-1, 1}`. -/
theorem infPaperfolding_mem_pm_one {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (n : ℕ) :
    infPaperfolding f n = 1 ∨ infPaperfolding f n = -1 := by
  rw [infPaperfolding_def]
  split_ifs
  · exact Or.inl rfl
  · exact hf _
  · rcases hf (n.factorization 2) with h | h <;> simp [h]

/-- Exact agreement between `paperfoldingWord f` and `infPaperfolding g` when `g` extends `f`. -/
theorem paperfoldingWord_getElem_eq_infPaperfolding {f : List ℤ} (g : ℕ → ℤ)
    (hg : ∀ (j : ℕ) (hj : j < f.length), g j = f[j])
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ (paperfoldingWord f).length) :
    (paperfoldingWord f)[i - 1] = infPaperfolding g i := by
  have hv := factorization_two_lt_of_le_length_paperfoldingWord hi1 hi2
  have hi0 : i ≠ 0 := by omega
  rw [paperfoldingWord_getElem hi1 hi2, infPaperfolding_def]
  simp only [hi0, ↓reduceIte, hg _ hv]

/-- **Prefix-coherence uniqueness theorem**: for any unfolding sequence `f : ℕ → ℤ`,
`infPaperfolding f` is the unique sequence `p : ℕ → ℤ` with `p 0 = 1` whose `1`-indexed
`(2 ^ k - 1)`-prefixes equal `paperfoldingWord (List.ofFn (fun i : Fin k ↦ f i))` for all
`k : ℕ`. -/
theorem existsUnique_infPaperfolding (f : ℕ → ℤ) :
    ∃! p : ℕ → ℤ, p 0 = 1 ∧
      ∀ k : ℕ,
        List.ofFn (fun i : Fin (2 ^ k - 1) ↦ p (i + 1)) =
          paperfoldingWord (List.ofFn (fun i : Fin k ↦ f i)) := by
  have hex : ∀ k : ℕ,
      List.ofFn (fun i : Fin (2 ^ k - 1) ↦ infPaperfolding f (i + 1)) =
        paperfoldingWord (List.ofFn (fun i : Fin k ↦ f i)) := by
    intro k
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    rw [List.length_ofFn] at hj1
    simp only [List.getElem_ofFn]
    symm
    refine paperfoldingWord_getElem_eq_infPaperfolding f (fun m hm ↦ ?_) (i := j + 1)
      (by omega) ?_
    · simp
    · rw [length_paperfoldingWord, List.length_ofFn]
      omega
  refine ⟨infPaperfolding f, ⟨infPaperfolding_zero f, hex⟩, ?_⟩
  rintro p ⟨hp0, hpref⟩
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · exact hp0.trans (infPaperfolding_zero f).symm
  · have hlt : n - 1 < 2 ^ n - 1 := by
      have h2n : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    have heq : List.ofFn (fun i : Fin (2 ^ n - 1) ↦ p (i + 1)) =
        List.ofFn (fun i : Fin (2 ^ n - 1) ↦ infPaperfolding f (i + 1)) :=
      (hpref n).trans (hex n).symm
    have hget : (List.ofFn (fun i : Fin (2 ^ n - 1) ↦
          p (i + 1)))[n - 1]'(by simp only [List.length_ofFn]; exact hlt) =
        (List.ofFn (fun i : Fin (2 ^ n - 1) ↦
          infPaperfolding f (i + 1)))[n - 1]'(by simp only [List.length_ofFn]; exact hlt) := by
      simp only [heq]
    simp only [List.getElem_ofFn] at hget
    rwa [show n - 1 + 1 = n by omega] at hget

/-- **Uncountability of infinite paperfolding sequences**: the set of sequences `infPaperfolding f`
as `f` ranges over `ℕ → {-1, 1}` is uncountable. -/
theorem not_countable_infPaperfolding :
    ¬ Countable {p : ℕ → ℤ | ∃ f : ℕ → ℤ, (∀ i, f i = 1 ∨ f i = -1) ∧ p = infPaperfolding f} := by
  intro hcount
  let φ : (ℕ → Bool) →
      {p : ℕ → ℤ | ∃ f : ℕ → ℤ, (∀ i, f i = 1 ∨ f i = -1) ∧ p = infPaperfolding f} :=
    fun b ↦ ⟨infPaperfolding (fun i ↦ if b i then 1 else -1),
      ⟨fun i ↦ if b i then 1 else -1, fun i ↦ by cases b i <;> simp, rfl⟩⟩
  have hφ : Function.Injective φ := by
    intro b₁ b₂ h
    funext n
    have hval := congrFun (Subtype.ext_iff.mp h) (2 ^ n)
    simp only [φ, infPaperfolding_two_pow] at hval
    cases h1 : b₁ n <;> cases h2 : b₂ n <;> simp_all
  have hbool : Countable (ℕ → Bool) := hφ.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun m ↦ !(g m m))
  have hdiag := congrFun hn n
  cases hgn : g n n <;> simp_all

/-! ### Regular paperfolding sequences `regPaperfolding` and `regQ` -/

/-- The `1`-indexed regular paperfolding sequence `p_n` over `{-1, 1}`, obtained from the constant
unfolding sequence `1^ω` (with `regPaperfolding 0 = 1`). -/
def regPaperfolding : ℕ → ℤ :=
  infPaperfolding (fun _ ↦ 1)

/-- Definitional unfolding of `regPaperfolding`. -/
theorem regPaperfolding_def (n : ℕ) :
    regPaperfolding n = infPaperfolding (fun _ ↦ 1) n := (rfl)

/-- At index `0`, `regPaperfolding 0 = 1`. -/
@[simp, grind =]
theorem regPaperfolding_zero : regPaperfolding 0 = 1 := (rfl)

/-- Doubling a positive index preserves `regPaperfolding`:
`regPaperfolding (2 * k) = regPaperfolding k` for `k ≥ 1`. -/
@[simp, grind =]
theorem regPaperfolding_two_mul {k : ℕ} (hk : 1 ≤ k) :
    regPaperfolding (2 * k) = regPaperfolding k :=
  infPaperfolding_two_mul (fun _ ↦ 1) hk

/-- Unconditional doubling invariance `regPaperfolding (2 * k) = regPaperfolding k`. -/
theorem regPaperfolding_two_mul_all (k : ℕ) :
    regPaperfolding (2 * k) = regPaperfolding k :=
  infPaperfolding_two_mul_all (fun _ ↦ 1) k

/-- At odd indices `2 * k + 1`, `regPaperfolding (2 * k + 1)` alternates between `1` and `-1`. -/
@[simp, grind =]
theorem regPaperfolding_two_mul_add_one (k : ℕ) :
    regPaperfolding (2 * k + 1) = if k % 2 = 0 then 1 else -1 :=
  infPaperfolding_two_mul_add_one (fun _ ↦ 1) k

/-- At indices `4 * k + 1`, `regPaperfolding (4 * k + 1) = 1`. -/
@[simp, grind =]
theorem regPaperfolding_four_mul_add_one (k : ℕ) :
    regPaperfolding (4 * k + 1) = 1 :=
  infPaperfolding_four_mul_add_one (fun _ ↦ 1) k

/-- At indices `4 * k + 3`, `regPaperfolding (4 * k + 3) = -1`. -/
@[simp, grind =]
theorem regPaperfolding_four_mul_add_three (k : ℕ) :
    regPaperfolding (4 * k + 3) = -1 :=
  infPaperfolding_four_mul_add_three (fun _ ↦ 1) k

/-- At every power of two `2 ^ n`, `regPaperfolding (2 ^ n) = 1`. -/
@[simp, grind =]
theorem regPaperfolding_two_pow (n : ℕ) : regPaperfolding (2 ^ n) = 1 :=
  infPaperfolding_two_pow (fun _ ↦ 1) n

/-- Every value of `regPaperfolding` is `1` or `-1`. -/
theorem regPaperfolding_eq_one_or_neg_one (n : ℕ) :
    regPaperfolding n = 1 ∨ regPaperfolding n = -1 :=
  infPaperfolding_mem_pm_one (fun _ ↦ Or.inl rfl) n

/-- The `{0, 1}`-valued regular paperfolding sequence `q_n` (`q_0 = 0`, `q_{2n} = q_n`,
`q_{4n+1} = 0`, `q_{4n+3} = 1`), defined via `TauCeti.higherPaperfolding 1`. -/
def regQ (n : ℕ) : ℕ :=
  TauCeti.higherPaperfolding 1 n

/-- Definitional unfolding of `regQ`. -/
theorem regQ_def (n : ℕ) : regQ n = TauCeti.higherPaperfolding 1 n := (rfl)

/-- At index `0`, `regQ 0 = 0`. -/
@[simp, grind =]
theorem regQ_zero : regQ 0 = 0 :=
  TauCeti.higherPaperfolding_zero 1

/-- Doubling an index preserves `regQ`: `regQ (2 * k) = regQ k` for all `k : ℕ`. -/
@[simp, grind =]
theorem regQ_two_mul (k : ℕ) : regQ (2 * k) = regQ k :=
  TauCeti.higherPaperfolding_two_mul 1 k

/-- At odd indices `2 * k + 1`, `regQ (2 * k + 1) = k % 2`. -/
@[simp, grind =]
theorem regQ_two_mul_add_one (k : ℕ) : regQ (2 * k + 1) = k % 2 := by
  rw [regQ_def, TauCeti.higherPaperfolding_two_mul_add_one, pow_one]

/-- At indices `4 * k + 1`, `regQ (4 * k + 1) = 0`. -/
@[simp, grind =]
theorem regQ_four_mul_add_one (k : ℕ) : regQ (4 * k + 1) = 0 := by
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, regQ_two_mul_add_one]
  omega

/-- At indices `4 * k + 3`, `regQ (4 * k + 3) = 1`. -/
@[simp, grind =]
theorem regQ_four_mul_add_three (k : ℕ) : regQ (4 * k + 3) = 1 := by
  rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, regQ_two_mul_add_one]
  omega

/-- Every value of `regQ` is strictly less than `2`. -/
theorem regQ_lt_two (n : ℕ) : regQ n < 2 := by
  rw [regQ_def]
  simpa only [pow_one] using TauCeti.higherPaperfolding_lt_two_pow 1 n

/-- Every value of `regQ` is `0` or `1`. -/
theorem regQ_eq_zero_or_one (n : ℕ) : regQ n = 0 ∨ regQ n = 1 := by
  have h := regQ_lt_two n
  omega

/-- Exact sign-exponent bridge `p_n = (-1)^{q_n}` between `regPaperfolding` and `regQ` for all
`n : ℕ`. -/
theorem regPaperfolding_eq_neg_one_pow (n : ℕ) :
    regPaperfolding n = (-1 : ℤ) ^ regQ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk : 1 ≤ k := by omega
        rw [regPaperfolding_two_mul hk, regQ_two_mul]
        exact ih k (by omega)
      · rw [regPaperfolding_two_mul_add_one, regQ_two_mul_add_one]
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk]

/-- Bridge between `1`-indexed `regQ (i + 1)` and `0`-indexed `TauCeti.paperfolding i`. -/
theorem regQ_succ_eq_tauCeti_paperfolding (i : ℕ) :
    regQ (i + 1) = if TauCeti.paperfolding i then 1 else 0 :=
  TauCeti.higherPaperfolding_one_succ i

/-- Bridge between `1`-indexed `regPaperfolding (i + 1)` and `0`-indexed
`TauCeti.paperfolding i`. -/
theorem regPaperfolding_succ_eq_tauCeti_paperfolding (i : ℕ) :
    regPaperfolding (i + 1) = if TauCeti.paperfolding i then -1 else 1 := by
  rw [regPaperfolding_eq_neg_one_pow, regQ_succ_eq_tauCeti_paperfolding]
  cases TauCeti.paperfolding i <;> simp

/-! ### General `{0, 1}` paperfolding sequences `genQ` -/

/-- The general `{0, 1}`-valued paperfolding sequence `genQ f` associated with an unfolding
instruction sequence `f : ℕ → ℤ`, defined by `genQ f 0 = 0` and for `n ≥ 1`, `genQ f n = 0` if
`infPaperfolding f n = 1` and `1` otherwise. -/
def genQ (f : ℕ → ℤ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else if infPaperfolding f n = 1 then 0 else 1

/-- Definitional unfolding of `genQ`. -/
theorem genQ_def (f : ℕ → ℤ) (n : ℕ) :
    genQ f n = if n = 0 then 0 else if infPaperfolding f n = 1 then 0 else 1 := (rfl)

/-- At index `0`, `genQ f 0 = 0`. -/
@[simp, grind =]
theorem genQ_zero (f : ℕ → ℤ) : genQ f 0 = 0 := (rfl)

/-- Doubling the index shifts the unfolding instruction sequence in `genQ`:
`genQ f (2 * k) = genQ (fun i ↦ f (i + 1)) k`. -/
@[simp, grind =]
theorem genQ_two_mul (f : ℕ → ℤ) (k : ℕ) :
    genQ f (2 * k) = genQ (fun i ↦ f (i + 1)) k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have h2k0 : 2 * k ≠ 0 := by omega
    simp only [genQ_def, h2k0, hk0, ↓reduceIte, infPaperfolding_two_mul f hk]

/-- Odd-index evaluation formula for `genQ f (2 * k + 1)`. -/
@[simp, grind =]
theorem genQ_two_mul_add_one (f : ℕ → ℤ) (k : ℕ) :
    genQ f (2 * k + 1) =
      if k % 2 = 0 then (if f 0 = 1 then 0 else 1) else (if f 0 = -1 then 0 else 1) := by
  have hne : 2 * k + 1 ≠ 0 := Nat.succ_ne_zero _
  simp only [genQ_def, hne, ↓reduceIte, infPaperfolding_two_mul_add_one]
  by_cases hk : k % 2 = 0
  · simp [hk]
  · have hneg : (-f 0 = 1) ↔ (f 0 = -1) := by omega
    simp [hk, hneg]

/-- Evaluation of `genQ f` at indices `4 * k + 1`. -/
@[simp, grind =]
theorem genQ_four_mul_add_one (f : ℕ → ℤ) (k : ℕ) :
    genQ f (4 * k + 1) = if f 0 = 1 then 0 else 1 := by
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, genQ_two_mul_add_one]
  simp

/-- Evaluation of `genQ f` at indices `4 * k + 3`. -/
@[simp, grind =]
theorem genQ_four_mul_add_three (f : ℕ → ℤ) (k : ℕ) :
    genQ f (4 * k + 3) = if f 0 = -1 then 0 else 1 := by
  rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, genQ_two_mul_add_one]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [hmod]

/-- Every value of `genQ f` is strictly less than `2`. -/
theorem genQ_lt_two (f : ℕ → ℤ) (n : ℕ) : genQ f n < 2 := by
  rw [genQ_def]
  split_ifs <;> omega

/-- Every value of `genQ f` is `0` or `1`. -/
theorem genQ_eq_zero_or_one (f : ℕ → ℤ) (n : ℕ) : genQ f n = 0 ∨ genQ f n = 1 := by
  have h := genQ_lt_two f n
  omega

/-- Sign-exponent identity `infPaperfolding f n = (-1 : ℤ) ^ genQ f n` whenever `f` takes
values in `{-1, 1}`. -/
theorem infPaperfolding_eq_neg_one_pow_genQ {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (n : ℕ) : infPaperfolding f n = (-1 : ℤ) ^ genQ f n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases infPaperfolding_mem_pm_one hf n with h1 | hm1
    · have hq : genQ f n = 0 := by simp [genQ_def, hn0, h1]
      rw [h1, hq, pow_zero]
    · have hne1 : infPaperfolding f n ≠ 1 := by omega
      have hq : genQ f n = 1 := by simp [genQ_def, hn0, hne1]
      rw [hm1, hq, pow_one]

/-- Specializing `genQ` to the constant sequence `1^ω` recovers `regQ`. -/
@[simp, grind =]
theorem genQ_const_one (n : ℕ) : genQ (fun _ ↦ 1) n = regQ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hp : infPaperfolding (fun _ ↦ (1 : ℤ)) n = (-1 : ℤ) ^ regQ n :=
      regPaperfolding_eq_neg_one_pow n
    rcases regQ_eq_zero_or_one n with h0 | h1
    · rw [h0, pow_zero] at hp
      simp [genQ_def, hn0, hp, h0]
    · rw [h1, pow_one] at hp
      have hne : infPaperfolding (fun _ ↦ (1 : ℤ)) n ≠ 1 := by omega
      simp [genQ_def, hn0, hne, h1]

/-- Any finite paperfolding word `paperfoldingWord f` is a prefix of the `(2 ^ k - 1)`-prefix
of `infPaperfolding g` whenever `f.length ≤ k` and `g` extends `f`. -/
theorem paperfoldingWord_prefix_infPaperfolding {f : List ℤ} (g : ℕ → ℤ)
    (hg : ∀ (j : ℕ) (hj : j < f.length), g j = f[j]) {k : ℕ} (hk : f.length ≤ k) :
    paperfoldingWord f <+: List.ofFn (fun i : Fin (2 ^ k - 1) ↦ infPaperfolding g (i + 1)) := by
  have hfg : f <+: List.ofFn (fun i : Fin k ↦ g i) := by
    refine List.prefix_iff_getElem?.mpr fun j hj ↦ ?_
    have hjk : j < k := lt_of_lt_of_le hj hk
    simp [hjk, hg j hj]
  have hmono := paperfoldingWord_prefix_of_prefix hfg
  have huniq : List.ofFn (fun i : Fin (2 ^ k - 1) ↦ infPaperfolding g (i + 1)) =
      paperfoldingWord (List.ofFn (fun i : Fin k ↦ g i)) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    rw [List.length_ofFn] at hj1
    simp only [List.getElem_ofFn]
    symm
    refine paperfoldingWord_getElem_eq_infPaperfolding g (fun m hm ↦ ?_) (i := j + 1)
      (by omega) ?_
    · simp
    · rw [length_paperfoldingWord, List.length_ofFn]
      omega
  rwa [huniq]

end Papers.arxiv_2501_00784
