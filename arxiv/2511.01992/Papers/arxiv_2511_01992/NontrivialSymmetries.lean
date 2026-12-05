module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, "An Elementary Characterization of the
Gauss--Kuzmin Measure in the Theory of Continued Fractions", arXiv:2511.01992 (v1),
https://arxiv.org/abs/2511.01992v1 (Integers 25 (2025), Paper No. A89, 32 pp.). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2511_01992.GaussKuzmin

/-!
# Nontrivial Symmetries, Characteristic Numbers, and Length-3 Rigidity

Formalization of nontrivial permutation symmetries of Gauss--Kuzmin string probabilities,
characteristic numbers, and the non-existence of nontrivial symmetries for lengths at most `3`:
(1) nontrivial symmetries `HasNontrivialSymmetry` of finite digit strings and absence of nontrivial
symmetries for lengths at most `2`; (2) characteristic numbers `charNumber`
(`\chi(\mathbf{a}) = (p + q)(q' + q)`) and equivalence of `gaussKuzminProb` equality with
`charNumber` equality on equal-parity strings; and (3) explicit cubic characteristic-number
identities, adjacent-transposition asymmetry, and non-existence of nontrivial symmetries for all
positive-integer strings of length `3` under standard Lean axioms.

## Main declarations

`HasNontrivialSymmetry`, `hasNontrivialSymmetry_iff_exists_perm`, `hasNontrivialSymmetry_reverse`,
`not_hasNontrivialSymmetry_of_length_le_two`, `charNumber`, `one_le_charNumber`,
`four_le_charNumber`, `gaussKuzminProb_eq_abs_logb_charNumber`,
`gaussKuzminProb_eq_iff_charNumber_eq`, `gaussKuzminProb_eq_iff_charNumber_eq_of_perm`,
`hasNontrivialSymmetry_iff_charNumber`, `charNumber_triple`, `charNumber_triple_sub_swap`,
`charNumber_triple_ne_swap`, `not_hasNontrivialSymmetry_of_length_three`,
`not_hasNontrivialSymmetry_of_length_le_three`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- `\label{def:nontrivial-symmetries}`: `HasNontrivialSymmetry`,
  `not_hasNontrivialSymmetry_of_length_le_two`.
- `\label{def:char-number}`, `\label{eq:char-number-def}`: `charNumber`,
  `gaussKuzminProb_eq_abs_logb_charNumber`.
- `\label{lem:char-number}`: `gaussKuzminProb_eq_iff_charNumber_eq`,
  `gaussKuzminProb_eq_iff_charNumber_eq_of_perm`, `hasNontrivialSymmetry_iff_charNumber`.
- `\label{eq:char-number-formula0}`, `\label{lem:proof1.3-lem1}`: `charNumber_triple`,
  `charNumber_triple_sub_swap`, `charNumber_triple_ne_swap`.
- `\label{thm:nontrivial-symmetries}`(i): `not_hasNontrivialSymmetry_of_length_three`,
  `not_hasNontrivialSymmetry_of_length_le_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_01992

/-! ### 1. Nontrivial Symmetries and Characteristic Numbers -/

section CharacteristicNumber

/-- A finite digit string `a : List ℕ` has a nontrivial symmetry if some index permutation
`σ : Equiv.Perm (Fin a.length)` yields a string distinct from both `a` and `a.reverse` with the
same Gauss--Kuzmin probability `gaussKuzminProb`. -/
def HasNontrivialSymmetry (a : List ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin a.length),
    permuteString a σ ≠ a ∧ permuteString a σ ≠ a.reverse ∧
      gaussKuzminProb (permuteString a σ) = gaussKuzminProb a

theorem hasNontrivialSymmetry_def (a : List ℕ) :
    HasNontrivialSymmetry a ↔
      ∃ σ : Equiv.Perm (Fin a.length),
        permuteString a σ ≠ a ∧ permuteString a σ ≠ a.reverse ∧
          gaussKuzminProb (permuteString a σ) = gaussKuzminProb a := by
  rfl

@[simp, grind =]
theorem hasNontrivialSymmetry_iff (a : List ℕ) :
    HasNontrivialSymmetry a ↔
      ∃ σ : Equiv.Perm (Fin a.length),
        permuteString a σ ≠ a ∧ permuteString a σ ≠ a.reverse ∧
          gaussKuzminProb (permuteString a σ) = gaussKuzminProb a := by
  rfl

/-- Reformulation of `HasNontrivialSymmetry` over multiset permutations `b.Perm a`. -/
theorem hasNontrivialSymmetry_iff_exists_perm (a : List ℕ) :
    HasNontrivialSymmetry a ↔
      ∃ b : List ℕ, b.Perm a ∧ b ≠ a ∧ b ≠ a.reverse ∧ gaussKuzminProb b = gaussKuzminProb a := by
  constructor
  · rintro ⟨σ, hne, hrev, hprob⟩
    exact ⟨permuteString a σ, perm_permuteString a σ, hne, hrev, hprob⟩
  · rintro ⟨b, hperm, hne, hrev, hprob⟩
    obtain ⟨σ, rfl⟩ := perm_iff_exists_permuteString.mp hperm
    exact ⟨σ, hne, hrev, hprob⟩

/-- Reversal preserves `HasNontrivialSymmetry` on strings of positive integers. -/
theorem hasNontrivialSymmetry_reverse {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    HasNontrivialSymmetry a.reverse ↔ HasNontrivialSymmetry a := by
  rw [hasNontrivialSymmetry_iff_exists_perm, hasNontrivialSymmetry_iff_exists_perm]
  have hrev_prob := gaussKuzminProb_reverse ha
  refine ⟨fun ⟨b, hp, h1, h2, hprob⟩ ↦ ⟨b, hp.trans (List.reverse_perm a), ?_, h1,
      hprob.trans hrev_prob.symm⟩,
    fun ⟨b, hp, h1, h2, hprob⟩ ↦ ⟨b, hp.trans (List.reverse_perm a).symm, h2, ?_,
      hprob.trans hrev_prob⟩⟩
  · simpa using h2
  · simpa using h1

private lemma perm_pair_cases {u v x y : ℕ} (h : [u, v].Perm [x, y]) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hu : u = x ∨ u = y := by simpa using h.subset List.mem_cons_self
  rcases hu with rfl | rfl
  · exact Or.inl ⟨rfl, List.singleton_injective (List.perm_singleton.mp ((List.perm_cons u).mp h))⟩
  · exact Or.inr ⟨rfl, List.singleton_injective
      (List.perm_singleton.mp ((List.perm_cons u).mp (h.trans (List.Perm.swap u x []))))⟩

/-- No digit string of length at most `2` has a nontrivial symmetry. -/
theorem not_hasNontrivialSymmetry_of_length_le_two {a : List ℕ} (hlen : a.length ≤ 2) :
    ¬ HasNontrivialSymmetry a := by
  rw [hasNontrivialSymmetry_iff_exists_perm]
  rintro ⟨b, hperm, hne, hrev, _⟩
  rcases a with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · exact hne (List.perm_nil.mp hperm)
  · exact hne (List.perm_singleton.mp hperm)
  · have hlen_b : b.length = 2 := hperm.length_eq
    rcases b with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
    · simp at hlen_b
    · simp at hlen_b
    · rcases perm_pair_cases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact hrev rfl
    · simp at hlen_b
  · simp at hlen

/-- The characteristic number `\chi(a) = (p + q)(q' + q)` of a finite continued-fraction string `a`,
defined as the product of the second-column sum and second-row sum of `convergentMatrix a`. -/
def charNumber (a : List ℕ) : ℕ :=
  (convergentMatrix a 0 1 + convergentMatrix a 1 1) *
    (convergentMatrix a 1 0 + convergentMatrix a 1 1)

theorem charNumber_def (a : List ℕ) :
    charNumber a =
      (convergentMatrix a 0 1 + convergentMatrix a 1 1) *
        (convergentMatrix a 1 0 + convergentMatrix a 1 1) := by
  rfl

@[simp, grind =]
theorem charNumber_nil : charNumber [] = 1 := by
  simp [charNumber_def, convergentMatrix_nil]

@[simp, grind =]
theorem charNumber_reverse (a : List ℕ) : charNumber a.reverse = charNumber a := by
  rw [charNumber_def, charNumber_def, convergentMatrix_reverse_eq_of]
  simp only [Matrix.of_apply]
  ring

/-- For every string `a` of positive integers, `1 ≤ charNumber a`. -/
theorem one_le_charNumber {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) : 1 ≤ charNumber a := by
  have hq := one_le_convergentMatrix_one_one ha
  rw [charNumber_def]
  exact Nat.mul_pos (by omega) (by omega)

/-- For every nonempty string `a` of positive integers, `4 ≤ charNumber a`. -/
theorem four_le_charNumber {a : List ℕ} (ha_ne : a ≠ []) (ha : ∀ d ∈ a, 1 ≤ d) :
    4 ≤ charNumber a := by
  have hp := one_le_convergentMatrix_zero_one ha_ne ha
  have hq := one_le_convergentMatrix_one_one ha
  have har_ne : a.reverse ≠ [] := by simpa using ha_ne
  have har : ∀ d ∈ a.reverse, 1 ≤ d := by simpa using ha
  have hq' : 1 ≤ convergentMatrix a 1 0 := by
    have hr := one_le_convergentMatrix_zero_one har_ne har
    rwa [convergentMatrix_reverse_eq_of, Matrix.of_apply] at hr
  rw [charNumber_def]
  exact Nat.mul_le_mul (show 2 ≤ convergentMatrix a 0 1 + convergentMatrix a 1 1 by omega)
    (show 2 ≤ convergentMatrix a 1 0 + convergentMatrix a 1 1 by omega)

/-- Logarithmic Gauss--Kuzmin formula in terms of `charNumber`:
`gaussKuzminProb a = |Real.logb 2 (1 + (-1)^n / charNumber a)|`. -/
theorem gaussKuzminProb_eq_abs_logb_charNumber {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    gaussKuzminProb a = |Real.logb 2 (1 + (-1 : ℝ) ^ a.length / (charNumber a : ℝ))| := by
  rw [gaussKuzminProb_eq_abs_logb ha, charNumber_def]
  push_cast
  rfl

private lemma logb_two_injective_on_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.logb 2 x = Real.logb 2 y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Real.logb_lt_logb (by norm_num) hx hlt).ne h
  · exact (Real.logb_lt_logb (by norm_num) hy hgt).ne' h

/-- Two strings `a` and `b` of positive integers whose lengths have the same parity have equal
Gauss--Kuzmin probability `gaussKuzminProb` if and only if `charNumber a = charNumber b`. -/
theorem gaussKuzminProb_eq_iff_charNumber_eq {a b : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d)
    (hb : ∀ d ∈ b, 1 ≤ d) (hpar : a.length % 2 = b.length % 2) :
    gaussKuzminProb a = gaussKuzminProb b ↔ charNumber a = charNumber b := by
  refine ⟨fun hprob ↦ ?_, fun hchi ↦ ?_⟩
  · rw [gaussKuzminProb_eq_abs_logb_charNumber ha,
      gaussKuzminProb_eq_abs_logb_charNumber hb] at hprob
    rcases Nat.even_or_odd a.length with hea | hoa
    · have heb : Even b.length := Nat.even_iff.mpr ((Nat.even_iff.mp hea).symm ▸ hpar.symm)
      have hca : (1 : ℝ) ≤ charNumber a := Nat.one_le_cast.mpr (one_le_charNumber ha)
      have hcb : (1 : ℝ) ≤ charNumber b := Nat.one_le_cast.mpr (one_le_charNumber hb)
      rw [hea.neg_one_pow, heb.neg_one_pow,
        abs_of_pos (Real.logb_pos (by norm_num) (lt_add_of_pos_right 1 (by positivity))),
        abs_of_pos (Real.logb_pos (by norm_num) (lt_add_of_pos_right 1 (by positivity)))] at hprob
      have heq := logb_two_injective_on_pos (by positivity) (by positivity) hprob
      have hinv : (1 : ℝ) / charNumber a = 1 / charNumber b := by linarith
      have hcast : (charNumber a : ℝ) = charNumber b := by
        field_simp [(by linarith : (charNumber a : ℝ) ≠ 0),
          (by linarith : (charNumber b : ℝ) ≠ 0)] at hinv
        linarith
      exact_mod_cast hcast
    · have hob : Odd b.length := Nat.odd_iff.mpr ((Nat.odd_iff.mp hoa).symm ▸ hpar.symm)
      have ha_ne : a ≠ [] := by intro h; simp [h] at hoa
      have hb_ne : b ≠ [] := by intro h; simp [h] at hob
      have hca : (4 : ℝ) ≤ charNumber a := by exact_mod_cast four_le_charNumber ha_ne ha
      have hcb : (4 : ℝ) ≤ charNumber b := by exact_mod_cast four_le_charNumber hb_ne hb
      have hda_pos : (0 : ℝ) < 1 / charNumber a := by positivity
      have hdb_pos : (0 : ℝ) < 1 / charNumber b := by positivity
      have hda_lt : (1 : ℝ) / charNumber a < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hdb_lt : (1 : ℝ) / charNumber b < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      rw [hoa.neg_one_pow, hob.neg_one_pow,
        show (1 : ℝ) + (-1 : ℝ) / charNumber a = 1 - 1 / charNumber a by ring,
        show (1 : ℝ) + (-1 : ℝ) / charNumber b = 1 - 1 / charNumber b by ring,
        abs_of_neg (Real.logb_neg (by norm_num) (by linarith) (by linarith)),
        abs_of_neg (Real.logb_neg (by norm_num) (by linarith) (by linarith))] at hprob
      have heq := logb_two_injective_on_pos (by linarith) (by linarith) (neg_inj.mp hprob)
      have hinv : (1 : ℝ) / charNumber a = 1 / charNumber b := by linarith
      have hcast : (charNumber a : ℝ) = charNumber b := by
        field_simp [(by linarith : (charNumber a : ℝ) ≠ 0),
          (by linarith : (charNumber b : ℝ) ≠ 0)] at hinv
        linarith
      exact_mod_cast hcast
  · rw [gaussKuzminProb_eq_abs_logb_charNumber ha, gaussKuzminProb_eq_abs_logb_charNumber hb, hchi]
    have hpow : (-1 : ℝ) ^ a.length = (-1 : ℝ) ^ b.length := by
      rcases Nat.even_or_odd a.length with hea | hoa
      · have heb : Even b.length := Nat.even_iff.mpr ((Nat.even_iff.mp hea).symm ▸ hpar.symm)
        rw [hea.neg_one_pow, heb.neg_one_pow]
      · have hob : Odd b.length := Nat.odd_iff.mpr ((Nat.odd_iff.mp hoa).symm ▸ hpar.symm)
        rw [hoa.neg_one_pow, hob.neg_one_pow]
    rw [hpow]

/-- Two permutations of a positive-integer string have equal `gaussKuzminProb` iff they have equal
`charNumber`. -/
theorem gaussKuzminProb_eq_iff_charNumber_eq_of_perm {a b : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d)
    (hperm : b.Perm a) :
    gaussKuzminProb b = gaussKuzminProb a ↔ charNumber b = charNumber a :=
  gaussKuzminProb_eq_iff_charNumber_eq (fun d hd ↦ ha d (hperm.mem_iff.mp hd)) ha
    (by rw [hperm.length_eq])

/-- Characterization of `HasNontrivialSymmetry` via `charNumber` on positive-integer strings. -/
theorem hasNontrivialSymmetry_iff_charNumber {a : List ℕ} (ha : ∀ d ∈ a, 1 ≤ d) :
    HasNontrivialSymmetry a ↔
      ∃ σ : Equiv.Perm (Fin a.length),
        permuteString a σ ≠ a ∧ permuteString a σ ≠ a.reverse ∧
          charNumber (permuteString a σ) = charNumber a := by
  rw [hasNontrivialSymmetry_iff]
  exact exists_congr fun σ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    gaussKuzminProb_eq_iff_charNumber_eq_of_perm ha (perm_permuteString a σ)

end CharacteristicNumber

/-! ### 2. Absence of Nontrivial Symmetries for Length 3 -/

section LengthThree

/-- Explicit polynomial formula `\chi(a, b, c) = (a b c + b c + a + c + 1)(a b c + a b + a + c + 1)`
for the characteristic number of a 3-digit string. -/
theorem charNumber_triple (a b c : ℕ) :
    charNumber [a, b, c] =
      (a * b * c + b * c + a + c + 1) * (a * b * c + a * b + a + c + 1) := by
  rw [charNumber_def, convergentMatrix_cons, convergentMatrix_cons, convergentMatrix_singleton]
  simp only [Matrix.of_apply, cfDigitMatrix_zero_zero, cfDigitMatrix_zero_one,
    cfDigitMatrix_one_zero, cfDigitMatrix_one_one]
  ring

/-- Polynomial difference identity
`\chi(a, b, c) - \chi(b, a, c) = (b - a)((c - 2)(a b c + a + b + c + 1) + (a b - a - b)(c - 1))`
over `ℤ`. -/
theorem charNumber_triple_sub_swap (a b c : ℕ) :
    (charNumber [a, b, c] : ℤ) - (charNumber [b, a, c] : ℤ) =
      ((b : ℤ) - a) * (((c : ℤ) - 2) * ((a : ℤ) * b * c + a + b + c + 1) +
        ((a : ℤ) * b - a - b) * ((c : ℤ) - 1)) := by
  rw [charNumber_triple, charNumber_triple]
  push_cast
  ring

/-- Adjacent-transposition asymmetry: for positive integers `a, b, c` with `a ≠ b`,
`charNumber [a, b, c] ≠ charNumber [b, a, c]`. -/
theorem charNumber_triple_ne_swap {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hab : a ≠ b) : charNumber [a, b, c] ≠ charNumber [b, a, c] := by
  intro heq
  have hsub := charNumber_triple_sub_swap a b c
  rw [heq, sub_self] at hsub
  have hba : (b : ℤ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.symm)
  have hfac : ((c : ℤ) - 2) * ((a : ℤ) * b * c + a + b + c + 1) +
      ((a : ℤ) * b - a - b) * ((c : ℤ) - 1) = 0 :=
    (mul_eq_zero.mp hsub.symm).resolve_left hba
  let A : ℤ := (a : ℤ)
  let B : ℤ := (b : ℤ)
  let C : ℤ := (c : ℤ)
  have hA : 1 ≤ A := Nat.one_le_cast.mpr ha
  have hB : 1 ≤ B := Nat.one_le_cast.mpr hb
  have hC : 1 ≤ C := Nat.one_le_cast.mpr hc
  rcases lt_trichotomy C 2 with hc1 | hc2 | hc3
  · have hC_eq : C = 1 := by omega
    have hAB : 1 ≤ A * B := by nlinarith
    change (C - 2) * (A * B * C + A + B + C + 1) + (A * B - A - B) * (C - 1) = 0 at hfac
    rw [hC_eq] at hfac
    linarith
  · change (C - 2) * (A * B * C + A + B + C + 1) + (A * B - A - B) * (C - 1) = 0 at hfac
    rw [hc2] at hfac
    have hmul : (A - 1) * (B - 1) = 1 := by linarith
    have hA2 : A - 1 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h | h <;> omega
    have hB2 : B - 1 = 1 := by nlinarith
    have hAB_eq : (a : ℤ) = (b : ℤ) := by omega
    exact hab (Int.ofNat.inj hAB_eq)
  · have hC3 : 3 ≤ C := by omega
    have hAB : 1 ≤ A * B := by nlinarith
    have hABC : C ≤ A * B * C := by nlinarith
    have hS : 2 * C + 3 ≤ A * B * C + A + B + C + 1 := by linarith
    have hab_nn : 0 ≤ (A - 1) * (B - 1) := mul_nonneg (by omega) (by omega)
    have hprod_nn : 0 ≤ (A - 1) * (B - 1) * (C - 1) := mul_nonneg hab_nn (by omega)
    have hrew : (A * B - A - B) * (C - 1) = (A - 1) * (B - 1) * (C - 1) - (C - 1) := by ring
    rw [hrew] at hfac
    nlinarith

/-- No string of positive integers of length `3` has a nontrivial symmetry. -/
theorem not_hasNontrivialSymmetry_of_length_three {a : List ℕ} (hlen : a.length = 3)
    (ha : ∀ d ∈ a, 1 ≤ d) : ¬ HasNontrivialSymmetry a := by
  rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · rw [hasNontrivialSymmetry_iff_exists_perm]
    rintro ⟨b, hperm, hne, hrev, hprob⟩
    have hchi := (gaussKuzminProb_eq_iff_charNumber_eq_of_perm ha hperm).mp hprob
    have hx : 1 ≤ x := ha x (by simp)
    have hy : 1 ≤ y := ha y (by simp)
    have hz : 1 ≤ z := ha z (by simp)
    have hlen_b : b.length = 3 := hperm.length_eq
    rcases b with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | _⟩⟩⟩
    · simp at hlen_b
    · simp at hlen_b
    · simp at hlen_b
    · have hu : u = x ∨ u = y ∨ u = z := by simpa using hperm.subset List.mem_cons_self
      rcases hu with hu | hu | hu
      · rw [hu] at hperm hne hrev hchi
        rcases perm_pair_cases ((List.perm_cons x).mp hperm) with ⟨hv, hw⟩ | ⟨hv, hw⟩
        · rw [hv, hw] at hne
          exact hne rfl
        · rw [hv, hw, show [x, z, y] = [y, z, x].reverse from rfl, charNumber_reverse,
            ← charNumber_reverse [x, y, z]] at hchi
          have hyz : y = z := by_contra fun h ↦ charNumber_triple_ne_swap hy hz hx h hchi
          rw [hv, hw, hyz] at hne
          exact hne rfl
      · rw [hu] at hperm hne hrev hchi
        have hperm' : [y, v, w].Perm [y, x, z] := hperm.trans (List.Perm.swap y x [z])
        rcases perm_pair_cases ((List.perm_cons y).mp hperm') with ⟨hv, hw⟩ | ⟨hv, hw⟩
        · rw [hv, hw] at hchi hne
          have hxy : x = y := by_contra fun h ↦ charNumber_triple_ne_swap hx hy hz h hchi.symm
          rw [hxy] at hne
          exact hne rfl
        · rw [hv, hw, ← charNumber_reverse [x, y, z]] at hchi
          have hyz : y = z := by_contra fun h ↦ charNumber_triple_ne_swap hy hz hx h hchi
          rw [hv, hw, hyz] at hrev
          exact hrev rfl
      · rw [hu] at hperm hne hrev hchi
        have hperm' : [z, v, w].Perm [z, y, x] := hperm.trans (List.reverse_perm [x, y, z]).symm
        rcases perm_pair_cases ((List.perm_cons z).mp hperm') with ⟨hv, hw⟩ | ⟨hv, hw⟩
        · rw [hv, hw] at hrev
          exact hrev rfl
        · rw [hv, hw, show [z, x, y] = [y, x, z].reverse from rfl, charNumber_reverse] at hchi
          have hxy : x = y := by_contra fun h ↦ charNumber_triple_ne_swap hx hy hz h hchi.symm
          rw [hv, hw, hxy] at hrev
          exact hrev rfl
    · simp at hlen_b
  · simp at hlen

/-- No string of positive integers of length at most `3` has a nontrivial symmetry. -/
theorem not_hasNontrivialSymmetry_of_length_le_three {a : List ℕ} (hlen : a.length ≤ 3)
    (ha : ∀ d ∈ a, 1 ≤ d) : ¬ HasNontrivialSymmetry a := by
  rcases le_or_gt a.length 2 with hle2 | hgt2
  · exact not_hasNontrivialSymmetry_of_length_le_two hle2
  · exact not_hasNontrivialSymmetry_of_length_three (by omega) ha

end LengthThree

end Papers.arxiv_2511_01992
