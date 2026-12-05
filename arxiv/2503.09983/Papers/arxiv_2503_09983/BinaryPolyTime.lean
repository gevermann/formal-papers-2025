module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2503_09983.BinaryStream

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.NumberTheory.Bertrand

/-!
# Polynomial-Time Binary Arithmetic and Prime Generation

This module builds polynomial-time binary arithmetic, comparisons, and prime generation over
`Computability.encodeBinaryNat` under standard Lean axioms, using the bit-list decoding and
normalization primitives from `Papers.arxiv_2503_09983.BinaryStream`:

1. **Polynomial-time binary comparisons and extrema**: `computableInPolyTime_binEq`,
   `computableInPolyTime_binLt`, `computableInPolyTime_binLe`, `computableInPolyTime_binMax`, and
   `computableInPolyTime_binMin`.
2. **Polynomial-time binary arithmetic**: ripple-carry `computableInPolyTime_binAdd`,
   ripple-borrow `computableInPolyTime_binSub`, power-of-two `computableInPolyTime_binPow2`,
   shift-and-add `computableInPolyTime_binMul`, and MSB-to-LSB binary long division
   `computableInPolyTime_binMod` and `computableInPolyTime_binDiv`.
3. **Elementary quadratic prime bound and polynomial-time prime generation**: unconditional
   central-binomial factorization proof of `nth_prime_le_sixteen_mul_sq`
   ($\mathrm{nth}\,\mathrm{Prime}\,r \le 16(r + 2)^2$), unary trial division
   `computableInPolyTime_isPrime_unary`, and polynomial-time $r$-th prime generation
   `computableInPolyTime_nthPrime_unary` and `computableInPolyTime_nthPrime_bin`.

## Main declarations

- `Papers.arxiv_2503_09983.computableInPolyTime_binEq`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binLe`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binLt`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binMax`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binMin`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binAdd`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binSub`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binPow2`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binMul`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binMod`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binDiv`.
- `Papers.arxiv_2503_09983.nth_prime_le_sixteen_mul_sq`,
  `Papers.arxiv_2503_09983.computableInPolyTime_isPrime_unary`,
  `Papers.arxiv_2503_09983.computableInPolyTime_nthPrime_unary`,
  `Papers.arxiv_2503_09983.computableInPolyTime_nthPrime_bin`.

## Source correspondence

- Section 3, Lemmas 1--8 (polynomial-time binary arithmetic and prime-encoding reduction from
  $\mathbf{X3C}$ to $\mathbf{KP}(\mathcal{N}_{\times})$):
  `computableInPolyTime_binAdd`, `computableInPolyTime_binMul`,
  `nth_prime_le_sixteen_mul_sq`, `computableInPolyTime_nthPrime_bin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_09983

open Computability Turing

private lemma pfst' {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd' {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst' {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmod' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq' {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD' {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma hBinRaw' :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma hBinPairRaw₁' :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat)
      (id : List Bool → List Bool) (fun p ↦ encodeBinaryNat p.1) :=
  pfst'.comp hBinRaw'

private lemma hBinPairRaw₂' :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat)
      (id : List Bool → List Bool) (fun p ↦ encodeBinaryNat p.2) :=
  psnd'.comp hBinRaw'

private lemma reencodeOutBin {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (h : ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNat (f x))) :
    ComputableInPolyTime ea encodeBinaryNat f := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun x ↦ M.outputsFun x }⟩

private lemma b2u' {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ if f x then 1 else 0) :=
  ComputableInPolyTime.ite hf (pconst' 1) (pconst' 0)

/-! ### Polynomial-Time Binary Comparisons and Extrema -/

private lemma encodeBinaryNat_eq_iff_getD (a b : ℕ) :
    a = b ↔ (encodeBinaryNat a).length = (encodeBinaryNat b).length ∧
      ∀ j < (encodeBinaryNat a).length,
        (encodeBinaryNat a).getD j false = (encodeBinaryNat b).getD j false := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ _ ↦ rfl⟩, fun ⟨hlen, hbits⟩ ↦ ?_⟩
  apply encodeBinaryNat_injective
  refine List.ext_getElem hlen fun j h1 h2 ↦ ?_
  have hg := hbits j h1
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hg

/-- Binary equality `(a, b) ↦ decide (a = b)` is computable in polynomial time. -/
theorem computableInPolyTime_binEq :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 = p.2)) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  have hlen₁ : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.1).length) :=
    hBinPairRaw₁'.comp (computableInPolyTime_length id)
  have hlen₂ : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.2).length) :=
    hBinPairRaw₂'.comp (computableInPolyTime_length id)
  have hbitEq : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦
        (encodeBinaryNat q.1.1).getD q.2 false == (encodeBinaryNat q.1.2).getD q.2 false) :=
    (pgetD' (pfst'.comp hBinPairRaw₁') psnd').beq_bool (pgetD' (pfst'.comp hBinPairRaw₂') psnd')
  refine ((peq' hlen₁ hlen₂).and (hlen₁.forall_lt hbitEq)).of_eq fun ⟨a, b⟩ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  exact (encodeBinaryNat_eq_iff_getD a b).symm

private lemma geom_sum_two_lt (j : ℕ) : (∑ i ∈ Finset.range j, 2 ^ i) < 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, pow_succ']; omega

private lemma lt_of_msb_prefix_diff {a b j : ℕ}
    (heq : (encodeBinaryNat a).length = (encodeBinaryNat b).length)
    (hj_lt : j < (encodeBinaryNat a).length)
    (ha_f : (encodeBinaryNat a).getD j false = false)
    (hb_t : (encodeBinaryNat b).getD j false = true)
    (hj_top : ∀ k, j < k → k < (encodeBinaryNat a).length →
      (encodeBinaryNat a).getD k false = (encodeBinaryNat b).getD k false) : a < b := by
  let la := encodeBinaryNat a; let lb := encodeBinaryNat b
  have ha_eq : a = ∑ i ∈ Finset.range la.length, if la.getD i false then 2 ^ i else 0 := by
    have := decodeBits_eq_sum_pow la; rwa [decodeBits_encodeBinaryNat] at this
  have hb_eq : b = ∑ i ∈ Finset.range la.length, if lb.getD i false then 2 ^ i else 0 := by
    have := decodeBits_eq_sum_pow lb; rw [decodeBits_encodeBinaryNat, ← heq] at this; exact this
  have hsplit_a := Finset.sum_range_add (fun i ↦ if la.getD i false then 2 ^ i else 0)
    (j + 1) (la.length - (j + 1))
  have hsplit_b := Finset.sum_range_add (fun i ↦ if lb.getD i false then 2 ^ i else 0)
    (j + 1) (la.length - (j + 1))
  have hlen_split : j + 1 + (la.length - (j + 1)) = la.length := by
    change j + 1 + ((encodeBinaryNat a).length - (j + 1)) = (encodeBinaryNat a).length
    omega
  rw [hlen_split] at hsplit_a hsplit_b
  have htail_eq :
      (∑ x ∈ Finset.range (la.length - (j + 1)),
        if la.getD (j + 1 + x) false then 2 ^ (j + 1 + x) else 0) =
      (∑ x ∈ Finset.range (la.length - (j + 1)),
        if lb.getD (j + 1 + x) false then 2 ^ (j + 1 + x) else 0) :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hxl : x < (encodeBinaryNat a).length - (j + 1) := Finset.mem_range.mp hx
      change (if la.getD (j + 1 + x) false then 2 ^ (j + 1 + x) else 0) =
        (if lb.getD (j + 1 + x) false then 2 ^ (j + 1 + x) else 0)
      rw [hj_top (j + 1 + x) (by omega) (by omega)]
  have hlow_a : (∑ i ∈ Finset.range (j + 1), if la.getD i false then 2 ^ i else 0) < 2 ^ j := by
    rw [Finset.sum_range_succ, show la.getD j false = false from ha_f]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hle : (∑ i ∈ Finset.range j, if la.getD i false then 2 ^ i else 0) ≤
        ∑ i ∈ Finset.range j, 2 ^ i := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
    exact hle.trans_lt (geom_sum_two_lt j)
  have hlow_b : 2 ^ j ≤ ∑ i ∈ Finset.range (j + 1), if lb.getD i false then 2 ^ i else 0 := by
    rw [Finset.sum_range_succ, show lb.getD j false = true from hb_t]
    simp only [↓reduceIte]; omega
  rw [ha_eq, hb_eq, hsplit_a, hsplit_b, htail_eq]
  omega

private lemma lt_iff_msb_diff (a b : ℕ) :
    a < b ↔
      (encodeBinaryNat a).length < (encodeBinaryNat b).length ∨
        ((encodeBinaryNat a).length = (encodeBinaryNat b).length ∧
          ∃ j < (encodeBinaryNat a).length,
            (encodeBinaryNat a).getD j false = false ∧
            (encodeBinaryNat b).getD j false = true ∧
            ∀ k, j < k → k < (encodeBinaryNat a).length →
              (encodeBinaryNat a).getD k false = (encodeBinaryNat b).getD k false) := by
  let la := encodeBinaryNat a; let lb := encodeBinaryNat b
  have hlen_lt : ∀ {x y : ℕ}, (encodeBinaryNat x).length < (encodeBinaryNat y).length → x < y := by
    intro x y hxy
    have hy0 : y ≠ 0 := by intro rfl; simp at hxy
    have h1 := lt_two_pow_length_encodeBinaryNat x
    have h2 := two_pow_pred_le_of_encodeBinaryNat hy0
    have hpow : 2 ^ (encodeBinaryNat x).length ≤ 2 ^ ((encodeBinaryNat y).length - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨fun hab ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy la.length lb.length with hlt | heq | hgt
    · exact Or.inl hlt
    · right; refine ⟨heq, ?_⟩
      have hne : ∃ j < la.length, la.getD j false ≠ lb.getD j false := by
        by_contra hall; push Not at hall
        exact hab.ne ((encodeBinaryNat_eq_iff_getD a b).mpr ⟨heq, hall⟩)
      let S : Finset ℕ := (Finset.range la.length).filter fun j ↦ la.getD j false ≠ lb.getD j false
      have hS_ne : S.Nonempty := by
        rcases hne with ⟨j, hj1, hj2⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1, hj2⟩⟩
      let j := S.max' hS_ne
      have hj_mem : j ∈ S := Finset.max'_mem S hS_ne
      have hj_lt : j < la.length := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
      have hj_ne : la.getD j false ≠ lb.getD j false := (Finset.mem_filter.mp hj_mem).2
      have hj_top : ∀ k, j < k → k < la.length → la.getD k false = lb.getD k false := by
        intro k hjk hkl
        by_contra hkne
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkl, hkne⟩
        have := Finset.le_max' S k hkS
        omega
      refine ⟨j, hj_lt, ?_⟩
      rcases hbit : la.getD j false with _ | _
      · have hb_true : lb.getD j false = true := by cases h : lb.getD j false <;> simp_all
        exact ⟨rfl, hb_true, hj_top⟩
      · exfalso
        have hb_false : lb.getD j false = false := by cases h : lb.getD j false <;> simp_all
        have hj_lt_b : j < (encodeBinaryNat b).length := by
          have : (encodeBinaryNat a).length = (encodeBinaryNat b).length := heq
          have : j < (encodeBinaryNat a).length := hj_lt
          omega
        have hba : b < a := lt_of_msb_prefix_diff heq.symm hj_lt_b hb_false hbit
          (fun k hjk hkl ↦ by
            have hk_a : k < (encodeBinaryNat a).length := by
              have : (encodeBinaryNat a).length = (encodeBinaryNat b).length := heq
              omega
            exact (hj_top k hjk hk_a).symm)
        omega
    · exact absurd (hlen_lt hgt) (by omega)
  · rcases h with hlt | ⟨heq, j, hj_lt, ha_f, hb_t, hj_top⟩
    · exact hlen_lt hlt
    · exact lt_of_msb_prefix_diff heq hj_lt ha_f hb_t hj_top

/-- Binary strict inequality `(a, b) ↦ decide (a < b)` is computable in polynomial time. -/
theorem computableInPolyTime_binLt :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 < p.2)) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let enc1 := encodeProdList enc unaryUnit
  have hlen₁ : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.1).length) :=
    hBinPairRaw₁'.comp (computableInPolyTime_length id)
  have hlen₂ : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.2).length) :=
    hBinPairRaw₂'.comp (computableInPolyTime_length id)
  have htopEq : ComputableInPolyTime enc1 encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦
        (List.range (encodeBinaryNat q.1.1).length).all fun k ↦
          !(decide (q.2 < k)) ||
            ((encodeBinaryNat q.1.1).getD k false == (encodeBinaryNat q.1.2).getD k false)) :=
    (pfst'.comp hlen₁).forall_lt
      ((plt' (pfst'.comp psnd') (psnd' (ea := enc1) (eb := unaryUnit))).not.or
        ((pgetD' ((pfst'.comp pfst').comp hBinPairRaw₁') psnd').beq_bool
          (pgetD' ((pfst'.comp pfst').comp hBinPairRaw₂') psnd')))
  have hdiffAt : ComputableInPolyTime enc1 encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦
        !((encodeBinaryNat q.1.1).getD q.2 false) &&
          (encodeBinaryNat q.1.2).getD q.2 false &&
          (List.range (encodeBinaryNat q.1.1).length).all fun k ↦
            !(decide (q.2 < k)) ||
              ((encodeBinaryNat q.1.1).getD k false == (encodeBinaryNat q.1.2).getD k false)) :=
    (((pgetD' (pfst'.comp hBinPairRaw₁') psnd').not).and
      (pgetD' (pfst'.comp hBinPairRaw₂') psnd')).and htopEq
  refine ((plt' hlen₁ hlen₂).or ((peq' hlen₁ hlen₂).and (hlen₁.exists_lt hdiffAt))).of_eq
    fun ⟨a, b⟩ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
  rw [lt_iff_msb_diff a b]
  refine Iff.or Iff.rfl (Iff.and Iff.rfl ⟨fun ⟨j, hj, ⟨⟨haf, hbt⟩, htop⟩⟩ ↦
    ⟨j, hj, haf, hbt, fun k hjk hkl ↦ (htop k hkl).resolve_left (not_not.mpr hjk)⟩,
    fun ⟨j, hj, haf, hbt, htop⟩ ↦ ⟨j, hj, ⟨⟨haf, hbt⟩, fun k hkl ↦
      if hjk : j < k then Or.inr (htop k hjk hkl) else Or.inl hjk⟩⟩⟩)

/-- Binary less-or-equal `(a, b) ↦ decide (a ≤ b)` is computable in polynomial time. -/
theorem computableInPolyTime_binLe :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  (((psnd'.prodMk pfst').comp computableInPolyTime_binLt).not).of_eq fun ⟨a, b⟩ ↦ by
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega

/-- Binary maximum `(a, b) ↦ max a b` is computable in polynomial time. -/
theorem computableInPolyTime_binMax :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ max p.1 p.2) :=
  (ComputableInPolyTime.ite computableInPolyTime_binLe psnd' pfst').of_eq fun ⟨a, b⟩ ↦ by
    by_cases h : a ≤ b <;> simp [h, Nat.max_def]

/-- Binary minimum `(a, b) ↦ min a b` is computable in polynomial time. -/
theorem computableInPolyTime_binMin :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ min p.1 p.2) :=
  (ComputableInPolyTime.ite computableInPolyTime_binLe pfst' psnd').of_eq fun ⟨a, b⟩ ↦ by
    by_cases h : a ≤ b <;> simp [h, Nat.min_def]

/-! ### Ripple-Carry Binary Addition, Subtraction, and Shifts -/

private def addStepBits (la lb : List Bool) (j : ℕ) (st : List Bool) : List Bool :=
  let c := st.headD false
  let s := (if la.getD j false then 1 else 0) + (if lb.getD j false then 1 else 0) +
    (if c then 1 else 0)
  decide (2 ≤ s) :: decide (s % 2 = 1) :: st.tail

private lemma addStepBits_inv (la lb : List Bool) (k : ℕ) :
    ∃ (c : Bool) (outRev : List Bool),
      iterUnary (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦
          addStepBits q.1.1.1 q.1.1.2 q.1.2 q.2)
        (fun _ ↦ [false]) (la, lb) k = c :: outRev ∧
      outRev.length = k ∧
      decodeBits outRev.reverse + 2 ^ k * (if c then 1 else 0) =
        (∑ j ∈ Finset.range k, if la.getD j false then 2 ^ j else 0) +
        (∑ j ∈ Finset.range k, if lb.getD j false then 2 ^ j else 0) := by
  induction k with
  | zero => exact ⟨false, [], by simp [iterUnary_zero], rfl, by simp⟩
  | succ k ih =>
    rcases ih with ⟨c, outRev, hst, hlen, hval⟩
    let s := (if la.getD k false then 1 else 0) + (if lb.getD k false then 1 else 0) +
      (if c then 1 else 0)
    refine ⟨decide (2 ≤ s), decide (s % 2 = 1) :: outRev, ?_, by simp [hlen], ?_⟩
    · rw [iterUnary_succ, hst]; rfl
    · rw [List.reverse_cons, decodeBits_append, List.length_reverse, hlen, decodeBits_cons,
        decodeBits_nil, Nat.mul_zero, Nat.zero_add, Finset.sum_range_succ, Finset.sum_range_succ,
        pow_succ']
      have hs_eq : (if decide (s % 2 = 1) then 1 else 0) + 2 * (if decide (2 ≤ s) then 1 else 0) =
          s := by
        have hs_le : s ≤ 3 := by dsimp only [s]; split_ifs <;> omega
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with h | h | h | h <;> simp [h]
      have hlin : 2 ^ k * (if decide (s % 2 = 1) then 1 else 0) +
          2 ^ k * 2 * (if decide (2 ≤ s) then 1 else 0) = 2 ^ k * s := by
        calc 2 ^ k * (if decide (s % 2 = 1) then 1 else 0) +
              2 ^ k * 2 * (if decide (2 ≤ s) then 1 else 0)
            = 2 ^ k * ((if decide (s % 2 = 1) then 1 else 0) +
                2 * (if decide (2 ≤ s) then 1 else 0)) := by ring
          _ = 2 ^ k * s := by rw [hs_eq]
      have hab : (if la.getD k false then 2 ^ k else 0) +
          (if lb.getD k false then 2 ^ k else 0) + 2 ^ k * (if c then 1 else 0) = 2 ^ k * s := by
        dsimp only [s]; split_ifs <;> ring
      linarith

private lemma sum_extend_getD (bs : List Bool) (M : ℕ) (hM : bs.length ≤ M) :
    (∑ j ∈ Finset.range M, if bs.getD j false then 2 ^ j else 0) = decodeBits bs := by
  rw [decodeBits_eq_sum_pow, show M = bs.length + (M - bs.length) by omega, Finset.sum_range_add]
  have h0 : (∑ x ∈ Finset.range (M - bs.length),
      if bs.getD (bs.length + x) false then 2 ^ (bs.length + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  rw [h0, add_zero]

/-- Binary addition `(a, b) ↦ a + b` is computable in polynomial time. -/
theorem computableInPolyTime_binAdd :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 + p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let stepE : ((ℕ × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ addStepBits (encodeBinaryNat q.1.1.1) (encodeBinaryNat q.1.1.2) q.1.2 q.2
  have hiter_eq : ∀ a b k, iterUnary stepE (fun _ ↦ [false]) (a, b) k =
      iterUnary (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦
          addStepBits q.1.1.1 q.1.1.2 q.1.2 q.2)
        (fun _ ↦ [false]) (encodeBinaryNat a, encodeBinaryNat b) k := by
    intro a b k; induction k with
    | zero => simp [iterUnary_zero]
    | succ k ihk => rw [iterUnary_succ, iterUnary_succ, ihk]
  have hlen₁ : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.1).length) :=
    hBinPairRaw₁'.comp (computableInPolyTime_length id)
  have hlen₂ : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.2).length) :=
    hBinPairRaw₂'.comp (computableInPolyTime_length id)
  have hW : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (encodeBinaryNat p.1).length + (encodeBinaryNat p.2).length + 1) :=
    padd' (padd' hlen₁ hlen₂) (pconst' 1)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hbit₁ : ComputableInPolyTime encS encodeBool
      (fun q ↦ (encodeBinaryNat q.1.1.1).getD q.1.2 false) :=
    pgetD' ((pfst'.comp pfst').comp hBinPairRaw₁') (pfst'.comp psnd')
  have hbit₂ : ComputableInPolyTime encS encodeBool
      (fun q ↦ (encodeBinaryNat q.1.1.2).getD q.1.2 false) :=
    pgetD' ((pfst'.comp pfst').comp hBinPairRaw₂') (pfst'.comp psnd')
  have hc : ComputableInPolyTime encS encodeBool (fun q ↦ q.2.headD false) :=
    psnd'.comp computableInPolyTime_list_headD
  have hs_u : ComputableInPolyTime encS unaryUnit
      (fun q ↦ (if (encodeBinaryNat q.1.1.1).getD q.1.2 false then 1 else 0) +
        (if (encodeBinaryNat q.1.1.2).getD q.1.2 false then 1 else 0) +
        (if q.2.headD false then 1 else 0)) :=
    padd' (padd' (b2u' hbit₁) (b2u' hbit₂)) (b2u' hc)
  have hstepP : ComputableInPolyTime encS (id : List Bool → List Bool) stepE :=
    ((ple' (pconst' 2) hs_u).prodMk
      (((peq' (pmod' hs_u (pconst' 2)) (pconst' 1)).prodMk
        (psnd'.comp computableInPolyTime_list_tail)).comp computableInPolyTime_list_cons)).comp
      computableInPolyTime_list_cons
  have hiter := hW.iterate_unary (pconst' [false]) hstepP
    (Polynomial.X + Polynomial.C 2) fun ⟨a, b⟩ j hj ↦ by
      rcases addStepBits_inv (encodeBinaryNat a) (encodeBinaryNat b) j with
        ⟨c, outRev, hst, hlen, _⟩
      rw [hiter_eq a b j, hst, List.length_cons, hlen]
      simp only [enc, length_encodeProdList, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      change j + 1 ≤ (encodeBinaryNat a).length + (encodeBinaryNat b).length + 2
      change j ≤ (encodeBinaryNat a).length + (encodeBinaryNat b).length + 1 at hj
      omega
  have hrawSum : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ (iterUnary stepE (fun _ ↦ [false]) p
        ((encodeBinaryNat p.1).length + (encodeBinaryNat p.2).length + 1)).tail.reverse) :=
    (hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse
  refine reencodeOutBin ((hrawSum.comp computableInPolyTime_binNormalize).of_eq fun ⟨a, b⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  let W := (encodeBinaryNat a).length + (encodeBinaryNat b).length + 1
  rcases addStepBits_inv (encodeBinaryNat a) (encodeBinaryNat b) W with ⟨c, outRev, hst, _, hval⟩
  rw [hiter_eq a b W, hst, List.tail_cons]
  rw [sum_extend_getD (encodeBinaryNat a) W (by omega),
    sum_extend_getD (encodeBinaryNat b) W (by omega),
    decodeBits_encodeBinaryNat, decodeBits_encodeBinaryNat] at hval
  have hc_false : c = false := by
    cases c with
    | false => rfl
    | true =>
      exfalso
      have ha_lt := lt_two_pow_length_encodeBinaryNat a
      have hb_lt := lt_two_pow_length_encodeBinaryNat b
      have h2W : 2 * 2 ^ (encodeBinaryNat a).length ≤ 2 ^ W ∧
          2 * 2 ^ (encodeBinaryNat b).length ≤ 2 ^ W :=
        ⟨by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega),
         by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)⟩
      simp only [↓reduceIte, Nat.mul_one] at hval
      omega
  subst hc_false; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, add_zero] at hval
  rw [hval]

private def subStepBits (la lb : List Bool) (j : ℕ) (st : List Bool) : List Bool :=
  let brw := st.headD false
  let ai := if la.getD j false then 1 else 0
  let need := (if lb.getD j false then 1 else 0) + (if brw then 1 else 0)
  let brw' := decide (ai < need)
  let diff := ai + (if brw' then 2 else 0) - need
  brw' :: decide (diff = 1) :: st.tail

private lemma subStepBits_inv (la lb : List Bool) (k : ℕ) :
    ∃ (brw : Bool) (outRev : List Bool),
      iterUnary (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦
          subStepBits q.1.1.1 q.1.1.2 q.1.2 q.2)
        (fun _ ↦ [false]) (la, lb) k = brw :: outRev ∧
      outRev.length = k ∧
      decodeBits outRev.reverse +
          (∑ j ∈ Finset.range k, if lb.getD j false then 2 ^ j else 0) =
        (∑ j ∈ Finset.range k, if la.getD j false then 2 ^ j else 0) +
          2 ^ k * (if brw then 1 else 0) := by
  induction k with
  | zero => exact ⟨false, [], by simp [iterUnary_zero], rfl, by simp⟩
  | succ k ih =>
    rcases ih with ⟨brw, outRev, hst, hlen, hval⟩
    let ai := if la.getD k false then 1 else 0
    let bi := if lb.getD k false then 1 else 0
    let ci := if brw then 1 else 0
    let need := bi + ci
    let brw' := decide (ai < need)
    let diff := ai + (if brw' then 2 else 0) - need
    refine ⟨brw', decide (diff = 1) :: outRev, ?_, by simp [hlen], ?_⟩
    · rw [iterUnary_succ, hst]; rfl
    · rw [List.reverse_cons, decodeBits_append, List.length_reverse, hlen, decodeBits_cons,
        decodeBits_nil, Nat.mul_zero, Nat.zero_add, Finset.sum_range_succ, Finset.sum_range_succ,
        pow_succ']
      have hbool : ∀ x y z : Bool,
          (if decide ((if x then 1 else 0) +
              (if decide ((if x then 1 else 0) < (if y then 1 else 0) + (if z then 1 else 0)) then
                2 else 0) -
              ((if y then 1 else 0) + (if z then 1 else 0)) = 1) then 1 else 0) +
            (if y then 1 else 0) + (if z then 1 else 0) =
          (if x then 1 else 0) +
            2 * (if decide ((if x then 1 else 0) < (if y then 1 else 0) + (if z then 1 else 0)) then
              1 else 0) := by
        decide
      have hstep_eq := hbool (la.getD k false) (lb.getD k false) brw
      have hmul2k := congrArg (2 ^ k * ·) hstep_eq
      change 2 ^ k * ((if decide (diff = 1) then 1 else 0) + bi + ci) =
        2 ^ k * (ai + 2 * (if brw' then 1 else 0)) at hmul2k
      have ha_k : (if la.getD k false then 2 ^ k else 0) = 2 ^ k * ai := by
        dsimp only [ai]; split_ifs <;> simp
      have hb_k : (if lb.getD k false then 2 ^ k else 0) = 2 ^ k * bi := by
        dsimp only [bi]; split_ifs <;> simp
      have hc_k : 2 ^ k * (if brw then 1 else 0) = 2 ^ k * ci := rfl
      linarith

/-- Binary truncated subtraction `(a, b) ↦ a - b` is computable in polynomial time. -/
theorem computableInPolyTime_binSub :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 - p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let stepE : ((ℕ × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ subStepBits (encodeBinaryNat q.1.1.1) (encodeBinaryNat q.1.1.2) q.1.2 q.2
  have hiter_eq : ∀ a b k, iterUnary stepE (fun _ ↦ [false]) (a, b) k =
      iterUnary (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦
          subStepBits q.1.1.1 q.1.1.2 q.1.2 q.2)
        (fun _ ↦ [false]) (encodeBinaryNat a, encodeBinaryNat b) k := by
    intro a b k; induction k with
    | zero => simp [iterUnary_zero]
    | succ k ihk => rw [iterUnary_succ, iterUnary_succ, ihk]
  have hlen₁ : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.1).length) :=
    hBinPairRaw₁'.comp (computableInPolyTime_length id)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hai : ComputableInPolyTime encS unaryUnit
      (fun q ↦ if (encodeBinaryNat q.1.1.1).getD q.1.2 false then 1 else 0) :=
    b2u' (pgetD' ((pfst'.comp pfst').comp hBinPairRaw₁') (pfst'.comp psnd'))
  have hneed : ComputableInPolyTime encS unaryUnit
      (fun q ↦ (if (encodeBinaryNat q.1.1.2).getD q.1.2 false then 1 else 0) +
        (if q.2.headD false then 1 else 0)) :=
    padd' (b2u' (pgetD' ((pfst'.comp pfst').comp hBinPairRaw₂') (pfst'.comp psnd')))
      (b2u' (psnd'.comp computableInPolyTime_list_headD))
  have hbrw' : ComputableInPolyTime encS encodeBool _ := plt' hai hneed
  have hdiff : ComputableInPolyTime encS unaryUnit _ :=
    psub' (padd' hai (ComputableInPolyTime.ite hbrw' (pconst' 2) (pconst' 0))) hneed
  have hstepP : ComputableInPolyTime encS (id : List Bool → List Bool) stepE :=
    (hbrw'.prodMk
      (((peq' hdiff (pconst' 1)).prodMk (psnd'.comp computableInPolyTime_list_tail)).comp
        computableInPolyTime_list_cons)).comp
      computableInPolyTime_list_cons
  have hiter := hlen₁.iterate_unary (pconst' [false]) hstepP
    (Polynomial.X + Polynomial.C 1) fun ⟨a, b⟩ j hj ↦ by
      rcases subStepBits_inv (encodeBinaryNat a) (encodeBinaryNat b) j with
        ⟨brw, outRev, hst, hlen, _⟩
      rw [hiter_eq a b j, hst, List.length_cons, hlen]
      simp only [enc, length_encodeProdList, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      change j + 1 ≤ (encodeBinaryNat a).length + (encodeBinaryNat b).length + 1
      change j ≤ (encodeBinaryNat a).length at hj
      omega
  have hnormSub : ComputableInPolyTime enc encodeBinaryNat
      (fun p ↦ decodeBits ((iterUnary stepE (fun _ ↦ [false]) p
        (encodeBinaryNat p.1).length).tail.reverse)) :=
    reencodeOutBin
      (((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).comp
        computableInPolyTime_binNormalize)
  refine (ComputableInPolyTime.ite computableInPolyTime_binLe (pconst' 0) hnormSub).of_eq
    fun ⟨a, b⟩ ↦ ?_
  by_cases hab : a ≤ b
  · simp [hab, Nat.sub_eq_zero_of_le hab]
  · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hba : b < a := by omega
    let W := (encodeBinaryNat a).length
    have hlen_le : (encodeBinaryNat b).length ≤ W :=
      length_encodeBinaryNat_le_of_lt_two_pow (hba.trans (lt_two_pow_length_encodeBinaryNat a))
    rcases subStepBits_inv (encodeBinaryNat a) (encodeBinaryNat b) W
      with ⟨brw, outRev, hst, hlen_out, hval⟩
    rw [hiter_eq a b W, hst, List.tail_cons]
    rw [sum_extend_getD (encodeBinaryNat a) W le_rfl,
      sum_extend_getD (encodeBinaryNat b) W hlen_le,
      decodeBits_encodeBinaryNat, decodeBits_encodeBinaryNat] at hval
    have hbrw_false : brw = false := by
      cases brw with
      | false => rfl
      | true =>
        exfalso
        have hout_lt : decodeBits outRev.reverse < 2 ^ W := by
          simpa [List.length_reverse, hlen_out] using decodeBits_lt_two_pow outRev.reverse
        simp only [↓reduceIte, Nat.mul_one] at hval
        omega
    subst hbrw_false
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, add_zero] at hval
    omega

/-- Power-of-two encoding `s ↦ 2 ^ s` from unary `s` into `encodeBinaryNat` is computable in
polynomial time. -/
theorem computableInPolyTime_binPow2 :
    ComputableInPolyTime unaryUnit encodeBinaryNat (fun s ↦ 2 ^ s) := by
  have hraw : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun s ↦ List.replicate s false ++ [true]) :=
    ((((computableInPolyTime_id unaryUnit).prodMk (pconst' false)).comp
      computableInPolyTime_list_replicate).prodMk (pconst' [true])).comp
      computableInPolyTime_list_append
  refine reencodeOutBin ((hraw.comp computableInPolyTime_binNormalize).of_eq fun s ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [decodeBits_append, decodeBits_replicate_false, List.length_replicate, decodeBits_cons,
    decodeBits_nil]
  simp

/-! ### Shift-and-Add Binary Multiplication and MSB-to-LSB Binary Long Division -/

/-- Binary multiplication `(a, b) ↦ a * b` is computable in polynomial time. -/
theorem computableInPolyTime_binMul :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 * p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let a := q.1.1.1
    let b := q.1.1.2
    let j := q.1.2
    let acc := decodeBits q.2
    if (encodeBinaryNat b).getD j false then
      encodeBinaryNat (acc + 2 ^ j * a)
    else
      encodeBinaryNat acc
  have hinv : ∀ (a b k : ℕ),
      iterUnary step (fun _ ↦ []) (a, b) k =
        encodeBinaryNat
          ((∑ j ∈ Finset.range k, if (encodeBinaryNat b).getD j false then 2 ^ j else 0) * a) := by
    intro a b k; induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      rw [decodeBits_encodeBinaryNat, Finset.sum_range_succ, Nat.add_mul]
      cases (encodeBinaryNat b).getD k false <;> simp
  have hlen₂ : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.2).length) :=
    hBinPairRaw₂'.comp (computableInPolyTime_length id)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hacc : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ decodeBits q.2) :=
    reencodeOutBin (psnd'.comp computableInPolyTime_binNormalize)
  have hshiftA : ComputableInPolyTime encS encodeBinaryNat
      (fun q ↦ 2 ^ q.1.2 * q.1.1.1) := by
    have hrawShift : ComputableInPolyTime encS (id : List Bool → List Bool)
        (fun q ↦ List.replicate q.1.2 false ++ encodeBinaryNat q.1.1.1) :=
      ((((pfst'.comp psnd').prodMk (pconst' false)).comp computableInPolyTime_list_replicate).prodMk
        ((pfst'.comp pfst').comp hBinPairRaw₁')).comp computableInPolyTime_list_append
    refine reencodeOutBin ((hrawShift.comp computableInPolyTime_binNormalize).of_eq fun q ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [decodeBits_append, decodeBits_replicate_false, List.length_replicate,
      decodeBits_encodeBinaryNat, Nat.zero_add]
  have haddBranch : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNat (decodeBits q.2 + 2 ^ q.1.2 * q.1.1.1)) :=
    ((hacc.prodMk hshiftA).comp computableInPolyTime_binAdd).comp hBinRaw'
  have hkeepBranch : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNat (decodeBits q.2)) :=
    psnd'.comp computableInPolyTime_binNormalize
  have hcond : ComputableInPolyTime encS encodeBool
      (fun q ↦ (encodeBinaryNat q.1.1.2).getD q.1.2 false) :=
    pgetD' ((pfst'.comp pfst').comp hBinPairRaw₂') (pfst'.comp psnd')
  have hstepP : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite hcond haddBranch hkeepBranch
  have hiter := hlen₂.iterate_unary (pconst' []) hstepP Polynomial.X fun ⟨a, b⟩ j hj ↦ by
    rw [hinv a b j]; simp only [enc, length_encodeProdList, Polynomial.eval_X]
    have hpart_lt : (∑ i ∈ Finset.range j, if (encodeBinaryNat b).getD i false then 2 ^ i else 0) <
        2 ^ j := by
      have h1 : (∑ i ∈ Finset.range j, if (encodeBinaryNat b).getD i false then 2 ^ i else 0) ≤
          ∑ i ∈ Finset.range j, 2 ^ i := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
      exact h1.trans_lt (geom_sum_two_lt j)
    have ha_lt := lt_two_pow_length_encodeBinaryNat a
    have hprod_lt :
        (∑ i ∈ Finset.range j, if (encodeBinaryNat b).getD i false then 2 ^ i else 0) * a <
          2 ^ (j + (encodeBinaryNat a).length) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hpart_lt ha_lt
    have hle := length_encodeBinaryNat_le_of_lt_two_pow hprod_lt
    change j ≤ (encodeBinaryNat b).length at hj
    omega
  refine reencodeOutBin (hiter.of_eq fun ⟨a, b⟩ ↦ ?_)
  rw [hinv a b (encodeBinaryNat b).length, ← decodeBits_eq_sum_pow (encodeBinaryNat b),
    decodeBits_encodeBinaryNat, Nat.mul_comm]

private lemma decodeBits_drop_succ (bs : List Bool) (k : ℕ) (hk : k + 1 ≤ bs.length) :
    decodeBits (bs.drop (bs.length - (k + 1))) =
      2 * decodeBits (bs.drop (bs.length - k)) +
        if bs.getD (bs.length - 1 - k) false then 1 else 0 := by
  have hidx : bs.length - (k + 1) < bs.length := by omega
  have hdrop : bs.drop (bs.length - (k + 1)) =
      bs[bs.length - (k + 1)] :: bs.drop (bs.length - k) := by
    rw [show bs.length - k = (bs.length - (k + 1)) + 1 by omega]
    exact List.drop_eq_getElem_cons hidx
  rw [hdrop, decodeBits_cons]
  simp only [show bs.length - 1 - k = bs.length - (k + 1) by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]

/-- Binary long division remainder `(a, b) ↦ a % b` is computable in polynomial time. -/
theorem computableInPolyTime_binMod :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 % p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let a := q.1.1.1
    let b := q.1.1.2
    let k := q.1.2
    let la := encodeBinaryNat a
    let bit := la.getD (la.length - 1 - k) false
    let r2 := 2 * decodeBits q.2 + if bit then 1 else 0
    if b ≠ 0 ∧ b ≤ r2 then encodeBinaryNat (r2 - b) else encodeBinaryNat r2
  have hinv : ∀ (a b k : ℕ), k ≤ (encodeBinaryNat a).length →
      iterUnary step (fun _ ↦ []) (a, b) k =
        encodeBinaryNat (decodeBits ((encodeBinaryNat a).drop ((encodeBinaryNat a).length - k)) %
          b) := by
    intro a b k; induction k with
    | zero => intro _; simp [iterUnary_zero]
    | succ k ih =>
      intro hk
      rw [iterUnary_succ, ih (by omega)]; dsimp only [step]
      let la := encodeBinaryNat a
      let prev := decodeBits (la.drop (la.length - k))
      let bit := if la.getD (la.length - 1 - k) false then 1 else 0
      have hcur : decodeBits (la.drop (la.length - (k + 1))) = 2 * prev + bit :=
        decodeBits_drop_succ la k hk
      rw [decodeBits_encodeBinaryNat, hcur]
      rcases eq_or_ne b 0 with rfl | hb0
      · simp [bit, prev, la]
      · have hrem_lt : prev % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)
        have hbit_le : bit ≤ 1 := by dsimp only [bit]; split_ifs <;> omega
        let r2 := 2 * (prev % b) + bit
        have hr2_lt : r2 < 2 * b := by dsimp only [r2]; omega
        have hmod_eq : (2 * prev + bit) % b = r2 % b := by
          conv_lhs => rw [← Nat.div_add_mod prev b]
          rw [show 2 * (b * (prev / b) + prev % b) + bit =
            r2 + b * (2 * (prev / b)) by dsimp only [r2]; ring, Nat.add_mul_mod_self_left]
        rw [hmod_eq]
        change (if b ≠ 0 ∧ b ≤ r2 then encodeBinaryNat (r2 - b) else encodeBinaryNat r2) =
          encodeBinaryNat (r2 % b)
        by_cases hge : b ≤ r2
        · simp only [ne_eq, hb0, not_false_eq_true, hge, and_self, ↓reduceIte]
          congr 1; rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        · simp only [ne_eq, hb0, not_false_eq_true, hge, and_false, ↓reduceIte]
          congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
  have hlen₁ : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.1).length) :=
    hBinPairRaw₁'.comp (computableInPolyTime_length id)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hla : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNat q.1.1.1) := (pfst'.comp pfst').comp hBinPairRaw₁'
  have hidx : ComputableInPolyTime encS unaryUnit
      (fun q ↦ (encodeBinaryNat q.1.1.1).length - 1 - q.1.2) :=
    psub' (psub' (hla.comp (computableInPolyTime_length id)) (pconst' 1)) (pfst'.comp psnd')
  have hbit : ComputableInPolyTime encS encodeBool
      (fun q ↦ (encodeBinaryNat q.1.1.1).getD
        ((encodeBinaryNat q.1.1.1).length - 1 - q.1.2) false) :=
    pgetD' hla hidx
  have hr2 : ComputableInPolyTime encS encodeBinaryNat
      (fun q ↦ 2 * decodeBits q.2 +
        if (encodeBinaryNat q.1.1.1).getD
            ((encodeBinaryNat q.1.1.1).length - 1 - q.1.2) false then 1 else 0) :=
    reencodeOutBin ((((hbit.prodMk psnd').comp computableInPolyTime_list_cons).comp
      computableInPolyTime_binNormalize).of_eq fun q ↦ by
      simp only [Function.comp_apply, decodeBits_cons])
  have hb_bin : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ q.1.1.2) :=
    (pfst'.comp pfst').comp psnd'
  have hcond : ComputableInPolyTime encS encodeBool
      (fun q ↦ !(decide (q.1.1.2 = 0)) &&
        decide (q.1.1.2 ≤ 2 * decodeBits q.2 +
          if (encodeBinaryNat q.1.1.1).getD
              ((encodeBinaryNat q.1.1.1).length - 1 - q.1.2) false then 1 else 0)) :=
    (((hb_bin.prodMk (pconst' 0)).comp computableInPolyTime_binEq).not).and
      ((hb_bin.prodMk hr2).comp computableInPolyTime_binLe)
  have hsubB : ComputableInPolyTime encS (id : List Bool → List Bool) _ :=
    ((hr2.prodMk hb_bin).comp computableInPolyTime_binSub).comp hBinRaw'
  have hkeepB : ComputableInPolyTime encS (id : List Bool → List Bool) _ :=
    hr2.comp hBinRaw'
  have hstepP : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    (ComputableInPolyTime.ite hcond hsubB hkeepB).of_eq fun q ↦ by
      by_cases h1 : q.1.1.2 = 0
      · simp [step, h1]
      · simp [step, h1]
  have hiter := hlen₁.iterate_unary (pconst' []) hstepP Polynomial.X fun ⟨a, b⟩ j hj ↦ by
    change j ≤ (encodeBinaryNat a).length at hj
    rw [hinv a b j hj]; simp only [enc, length_encodeProdList, Polynomial.eval_X]
    have hdrop_lt : decodeBits ((encodeBinaryNat a).drop ((encodeBinaryNat a).length - j)) <
        2 ^ j := by
      have := decodeBits_lt_two_pow ((encodeBinaryNat a).drop ((encodeBinaryNat a).length - j))
      rw [List.length_drop, show (encodeBinaryNat a).length - ((encodeBinaryNat a).length - j) = j
        by omega] at this
      exact this
    have hmod_lt : decodeBits ((encodeBinaryNat a).drop ((encodeBinaryNat a).length - j)) % b <
        2 ^ j := (Nat.mod_le _ _).trans_lt hdrop_lt
    have hle := length_encodeBinaryNat_le_of_lt_two_pow hmod_lt
    omega
  refine reencodeOutBin (hiter.of_eq fun ⟨a, b⟩ ↦ ?_)
  rw [hinv a b (encodeBinaryNat a).length le_rfl, Nat.sub_self, List.drop_zero,
    decodeBits_encodeBinaryNat]

/-- Binary integer division `(a, b) ↦ a / b` (with Lean's totalized `a / 0 = 0`) is computable in
polynomial time. -/
theorem computableInPolyTime_binDiv :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 / p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let a := q.1.1.1
    let b := q.1.1.2
    let k := q.1.2
    let la := encodeBinaryNat a
    let W := la.length
    let qprev := q.2.take k
    let rem := decodeBits (q.2.drop k)
    let bit := la.getD (W - 1 - k) false
    let r2 := 2 * rem + if bit then 1 else 0
    let qbit := decide (b ≠ 0 ∧ b ≤ r2)
    let rem' := if qbit then r2 - b else r2
    (qbit :: qprev) ++ encodeBinaryNat rem'
  have hinv : ∀ (a b k : ℕ), k ≤ (encodeBinaryNat a).length →
      ∃ qbits : List Bool,
        qbits.length = k ∧
        decodeBits qbits =
          decodeBits ((encodeBinaryNat a).drop ((encodeBinaryNat a).length - k)) / b ∧
        iterUnary step (fun _ ↦ []) (a, b) k =
          qbits ++ encodeBinaryNat
            (decodeBits ((encodeBinaryNat a).drop ((encodeBinaryNat a).length - k)) % b) := by
    intro a b k; induction k with
    | zero => intro _; exact ⟨[], rfl, by simp, by simp [iterUnary_zero]⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨qbits, hqlen, hqval, hst⟩
      let la := encodeBinaryNat a
      let prev := decodeBits (la.drop (la.length - k))
      let bit := if la.getD (la.length - 1 - k) false then 1 else 0
      have hcur : decodeBits (la.drop (la.length - (k + 1))) = 2 * prev + bit :=
        decodeBits_drop_succ la k hk
      let r2 := 2 * (prev % b) + bit
      let qbit := decide (b ≠ 0 ∧ b ≤ r2)
      refine ⟨qbit :: qbits, by simp [hqlen], ?_, ?_⟩
      · rw [decodeBits_cons, hqval, hcur]
        rcases eq_or_ne b 0 with rfl | hb0
        · simp [qbit, prev, la]
        · have hrem_lt : prev % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)
          have hbit_le : bit ≤ 1 := by dsimp only [bit]; split_ifs <;> omega
          have hr2_lt : r2 < 2 * b := by dsimp only [r2]; omega
          have hdiv_eq : (2 * prev + bit) / b = 2 * (prev / b) + r2 / b := by
            conv_lhs => rw [← Nat.div_add_mod prev b]
            rw [show 2 * (b * (prev / b) + prev % b) + bit =
              r2 + b * (2 * (prev / b)) by dsimp only [r2]; ring,
              Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hb0), Nat.add_comm]
          rw [hdiv_eq]
          by_cases hge : b ≤ r2
          · have hq1 : r2 / b = 1 :=
              le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hb0)).mpr
                (by omega))) ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb0)).mpr (by omega))
            simp [qbit, hb0, hge, hq1, prev, la]
          · have hq0 : r2 / b = 0 := Nat.div_eq_of_lt (by omega)
            simp [qbit, hb0, hge, hq0, prev, la]
      · rw [iterUnary_succ, hst]; dsimp only [step]
        have htk : List.take k (qbits ++ encodeBinaryNat (prev % b)) = qbits := by
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hdrp : List.drop k (qbits ++ encodeBinaryNat (prev % b)) =
            encodeBinaryNat (prev % b) := by
          rw [List.drop_append, hqlen, Nat.sub_self, List.drop_eq_nil_of_le (by omega),
            List.nil_append, List.drop_zero]
        change (let r2s := 2 * decodeBits (List.drop k (qbits ++ encodeBinaryNat (prev % b))) +
            if la.getD (la.length - 1 - k) false then 1 else 0;
          let qbits_b := decide (b ≠ 0 ∧ b ≤ r2s);
          (qbits_b :: List.take k (qbits ++ encodeBinaryNat (prev % b))) ++
            encodeBinaryNat (if qbits_b then r2s - b else r2s)) =
          qbit :: qbits ++ encodeBinaryNat (decodeBits (la.drop (la.length - (k + 1))) % b)
        rw [htk, hdrp, decodeBits_encodeBinaryNat, hcur]
        rcases eq_or_ne b 0 with rfl | hb0
        · simp [qbit, r2, bit, prev, la]
        · have hrem_lt : prev % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)
          have hbit_le : bit ≤ 1 := by dsimp only [bit]; split_ifs <;> omega
          have hr2_lt : r2 < 2 * b := by dsimp only [r2]; omega
          have hmod_eq : (2 * prev + bit) % b = r2 % b := by
            conv_lhs => rw [← Nat.div_add_mod prev b]
            rw [show 2 * (b * (prev / b) + prev % b) + bit =
              r2 + b * (2 * (prev / b)) by dsimp only [r2]; ring, Nat.add_mul_mod_self_left]
          rw [hmod_eq]
          change (let qbits_b := decide (b ≠ 0 ∧ b ≤ r2);
              (qbits_b :: qbits) ++ encodeBinaryNat (if qbits_b then r2 - b else r2)) =
            qbit :: qbits ++ encodeBinaryNat (r2 % b)
          by_cases hge : b ≤ r2
          · have hqb : decide (b ≠ 0 ∧ b ≤ r2) = true := decide_eq_true ⟨hb0, hge⟩
            simp only [qbit, hqb, ↓reduceIte, List.cons_append]
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          · have hqb : decide (b ≠ 0 ∧ b ≤ r2) = false := decide_eq_false (fun h ↦ hge h.2)
            simp only [qbit, hqb, Bool.false_eq_true, ↓reduceIte, List.cons_append]
            rw [Nat.mod_eq_of_lt (by omega)]
  have hlen₁ : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.1).length) :=
    hBinPairRaw₁'.comp (computableInPolyTime_length id)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hk : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst'.comp psnd'
  have htake : ComputableInPolyTime encS (id : List Bool → List Bool) (fun q ↦ q.2.take q.1.2) := by
    have hminLen : ComputableInPolyTime encS unaryUnit (fun q ↦ min q.1.2 q.2.length) :=
      (ComputableInPolyTime.ite (ple' hk (psnd'.comp (computableInPolyTime_length id)))
        hk (psnd'.comp (computableInPolyTime_length id))).of_eq fun q ↦ by
        by_cases hc : q.1.2 ≤ q.2.length <;> simp [hc, Nat.min_def]
    refine (hminLen.build_bool_list (pgetD' (pfst'.comp psnd') psnd')).of_eq fun q ↦ ?_
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take,
      List.getD_eq_getElem?_getD, Function.comp_apply]
    rw [List.getElem?_eq_getElem (by omega : i < q.2.length), Option.getD_some]
  have hdrop : ComputableInPolyTime encS (id : List Bool → List Bool) (fun q ↦ q.2.drop q.1.2) := by
    have hremLen : ComputableInPolyTime encS unaryUnit (fun q ↦ q.2.length - q.1.2) :=
      psub' (psnd'.comp (computableInPolyTime_length id)) hk
    refine (hremLen.build_bool_list
      (pgetD' (pfst'.comp psnd') (padd' (pfst'.comp hk) psnd'))).of_eq fun q ↦ ?_
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop,
      List.getD_eq_getElem?_getD, Function.comp_apply]
    rw [List.getElem?_eq_getElem (by omega : q.1.2 + i < q.2.length), Option.getD_some]
  have hla : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNat q.1.1.1) := (pfst'.comp pfst').comp hBinPairRaw₁'
  have hbit : ComputableInPolyTime encS encodeBool
      (fun q ↦ (encodeBinaryNat q.1.1.1).getD
        ((encodeBinaryNat q.1.1.1).length - 1 - q.1.2) false) :=
    pgetD' hla (psub' (psub' (hla.comp (computableInPolyTime_length id)) (pconst' 1)) hk)
  have hr2 : ComputableInPolyTime encS encodeBinaryNat
      (fun q ↦ 2 * decodeBits (q.2.drop q.1.2) +
        if (encodeBinaryNat q.1.1.1).getD
            ((encodeBinaryNat q.1.1.1).length - 1 - q.1.2) false then 1 else 0) :=
    reencodeOutBin ((((hbit.prodMk hdrop).comp computableInPolyTime_list_cons).comp
      computableInPolyTime_binNormalize).of_eq fun q ↦ by
      simp only [Function.comp_apply, decodeBits_cons])
  have hb_bin : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ q.1.1.2) :=
    (pfst'.comp pfst').comp psnd'
  have hqbit : ComputableInPolyTime encS encodeBool
      (fun q ↦ decide (q.1.1.2 ≠ 0 ∧ q.1.1.2 ≤ 2 * decodeBits (q.2.drop q.1.2) +
        if (encodeBinaryNat q.1.1.1).getD
            ((encodeBinaryNat q.1.1.1).length - 1 - q.1.2) false then 1 else 0)) :=
    ((((hb_bin.prodMk (pconst' 0)).comp computableInPolyTime_binEq).not).and
      ((hb_bin.prodMk hr2).comp computableInPolyTime_binLe)).of_eq fun q ↦ by
      by_cases h0 : q.1.1.2 = 0 <;> simp [h0]
  have hrem' : ComputableInPolyTime encS (id : List Bool → List Bool) _ :=
    ComputableInPolyTime.ite hqbit
      (((hr2.prodMk hb_bin).comp computableInPolyTime_binSub).comp hBinRaw')
      (hr2.comp hBinRaw')
  have hstepP : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    (((((hqbit.prodMk htake).comp computableInPolyTime_list_cons).prodMk hrem').comp
      computableInPolyTime_list_append)).of_eq fun q ↦ by
      dsimp only [step, Function.comp_apply]
      split_ifs <;> rfl
  have hiter := hlen₁.iterate_unary (pconst' []) hstepP (Polynomial.C 2 * Polynomial.X)
    fun ⟨a, b⟩ j hj ↦ by
      change j ≤ (encodeBinaryNat a).length at hj
      rcases hinv a b j hj with ⟨qbits, hqlen, _, hst⟩
      rw [hst, List.length_append, hqlen]
      simp only [enc, length_encodeProdList, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      have hdrop_lt : decodeBits ((encodeBinaryNat a).drop ((encodeBinaryNat a).length - j)) <
          2 ^ j := by
        have := decodeBits_lt_two_pow ((encodeBinaryNat a).drop ((encodeBinaryNat a).length - j))
        rw [List.length_drop,
          show (encodeBinaryNat a).length - ((encodeBinaryNat a).length - j) = j by omega] at this
        exact this
      have hmod_le :
          (encodeBinaryNat (decodeBits ((encodeBinaryNat a).drop ((encodeBinaryNat a).length - j)) %
            b)).length ≤ j :=
        length_encodeBinaryNat_le_of_lt_two_pow ((Nat.mod_le _ _).trans_lt hdrop_lt)
      omega
  have htakeFinal : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ (iterUnary step (fun _ ↦ []) p
        (encodeBinaryNat p.1).length).take (encodeBinaryNat p.1).length) := by
    refine (hlen₁.build_bool_list (pgetD' (pfst'.comp hiter) psnd')).of_eq fun p ↦ ?_
    rcases hinv p.1 p.2 (encodeBinaryNat p.1).length le_rfl with ⟨qbits, hqlen, _, hst⟩
    refine List.ext_getElem (by simp [hst, hqlen]) fun i h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take,
      List.getD_eq_getElem?_getD, Function.comp_apply, hst]
    rw [List.getElem?_eq_getElem (by simp [hqlen]; omega : i < (qbits ++ _).length),
      Option.getD_some]
  refine reencodeOutBin ((htakeFinal.comp computableInPolyTime_binNormalize).of_eq fun ⟨a, b⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  rcases hinv a b (encodeBinaryNat a).length le_rfl with ⟨qbits, hqlen, hqval, hst⟩
  rw [hst, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), hqval,
    Nat.sub_self, List.drop_zero, decodeBits_encodeBinaryNat]

/-! ### Elementary Quadratic Prime Bound and Polynomial-Time Prime Generation -/

private lemma sixteen_mul_sq_lt_four_pow_eight_mul (m : ℕ) (hm : 1 ≤ m) :
    16 * m ^ 2 < 4 ^ (8 * m) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · decide
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have ihk := ih hk1
      have hstep : 16 * (k + 1) ^ 2 ≤ 4 * (16 * k ^ 2) := by nlinarith
      have hpow : 4 ^ (8 * (k + 1)) = 4 ^ 8 * 4 ^ (8 * k) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm]
      rw [hpow]
      calc 16 * (k + 1) ^ 2 ≤ 4 * (16 * k ^ 2) := hstep
        _ < 4 * 4 ^ (8 * k) := Nat.mul_lt_mul_of_pos_left ihk (by decide)
        _ ≤ 4 ^ 8 * 4 ^ (8 * k) := Nat.mul_le_mul_right _ (by decide)

/-- Unconditional elementary quadratic upper bound on the $r$-th prime (0-indexed):
$\mathrm{nth}\,\mathrm{Prime}\,r \le 16(r + 2)^2$ for every $r \in \mathbb{N}$. -/
theorem nth_prime_le_sixteen_mul_sq (r : ℕ) : Nat.nth Nat.Prime r ≤ 16 * (r + 2) ^ 2 := by
  by_contra hgt
  push Not at hgt
  let m := r + 2
  let n := 8 * m ^ 2
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have h2n_eq : 2 * n = 16 * m ^ 2 := by dsimp only [n]; ring
  have hprimes_sub : (Finset.range (2 * n + 1)).filter Nat.Prime ⊆
      Nat.primesBelow (Nat.nth Nat.Prime r) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    rw [Nat.mem_primesBelow]
    exact ⟨by dsimp only [m] at h2n_eq; omega, hp.2⟩
  have hcard_le : ((Finset.range (2 * n + 1)).filter Nat.Prime).card ≤ r := by
    calc ((Finset.range (2 * n + 1)).filter Nat.Prime).card
        ≤ (Nat.primesBelow (Nat.nth Nat.Prime r)).card := Finset.card_le_card hprimes_sub
      _ = Nat.primeCounting' (Nat.nth Nat.Prime r) := Nat.primesBelow_card_eq_primeCounting' _
      _ = r := Nat.primeCounting'_nth_eq r
  have hcb_le : n.centralBinom ≤ (2 * n) ^ r := by
    rw [← Nat.prod_pow_factorization_centralBinom n]
    have hfilt : (∏ p ∈ Finset.range (2 * n + 1), p ^ n.centralBinom.factorization p) =
        ∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime,
          p ^ n.centralBinom.factorization p := by
      symm
      refine Finset.prod_filter_of_ne fun p _ hp ↦ ?_
      contrapose hp
      rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp, pow_zero]
    rw [hfilt]
    calc (∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime,
            p ^ n.centralBinom.factorization p)
        ≤ ∏ _p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, (2 * n) :=
          Finset.prod_le_prod fun p _ ↦
            Nat.pow_factorization_choose_le (by dsimp only [n, m]; positivity)
      _ = (2 * n) ^ ((Finset.range (2 * n + 1)).filter Nat.Prime).card := Finset.prod_const _
      _ ≤ (2 * n) ^ r := Nat.pow_le_pow_right (by dsimp only [n, m]; positivity) hcard_le
  have hlower : 4 ^ n ≤ (2 * n + 1) * n.centralBinom :=
    Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  have h2n1 : 2 * n + 1 ≤ (2 * n) ^ 2 := by
    have : 16 ≤ 2 * n := by dsimp only [n, m]; nlinarith
    nlinarith
  have hcomb : 4 ^ n ≤ (2 * n) ^ m := by
    calc 4 ^ n ≤ (2 * n + 1) * n.centralBinom := hlower
      _ ≤ (2 * n) ^ 2 * (2 * n) ^ r := Nat.mul_le_mul h2n1 hcb_le
      _ = (2 * n) ^ (r + 2) := by rw [← pow_add, add_comm]
  have hlt_base : 2 * n < 4 ^ (8 * m) := by
    rw [h2n_eq]; exact sixteen_mul_sq_lt_four_pow_eight_mul m hm_pos
  have hlt_pow : (2 * n) ^ m < 4 ^ n := by
    calc (2 * n) ^ m < (4 ^ (8 * m)) ^ m :=
          Nat.pow_lt_pow_left hlt_base (by dsimp only [m]; omega)
      _ = 4 ^ (8 * m ^ 2) := by rw [← pow_mul, show 8 * m * m = 8 * m ^ 2 by ring]
      _ = 4 ^ n := rfl
  omega

/-- Trial-division primality test `p ↦ decide p.Prime` in unary is computable in polynomial time. -/
theorem computableInPolyTime_isPrime_unary :
    ComputableInPolyTime unaryUnit encodeBool (fun p ↦ decide p.Prime) := by
  have hge2 : ComputableInPolyTime unaryUnit encodeBool (fun p ↦ decide (2 ≤ p)) :=
    ple' (pconst' 2) (computableInPolyTime_id unaryUnit)
  have hnoDiv : ComputableInPolyTime unaryUnit encodeBool
      (fun p ↦ (List.range p).all fun d ↦
        !(decide (2 ≤ d)) || !(decide (p % d = 0))) :=
    (computableInPolyTime_id unaryUnit).forall_lt
      ((ple' (pconst' 2) psnd').not.or (peq' (pmod' pfst' psnd') (pconst' 0)).not)
  refine (hge2.and hnoDiv).of_eq fun p ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  rw [Nat.prime_def_lt']
  refine ⟨fun ⟨hp2, hall⟩ ↦ ⟨hp2, fun d hd2 hdp ↦ ?_⟩,
    fun ⟨hp2, hall⟩ ↦ ⟨hp2, fun d hdp ↦ if hd2 : 2 ≤ d then Or.inr (by
      have := hall d hd2 hdp; rwa [Nat.dvd_iff_mod_eq_zero] at this)
    else Or.inl hd2⟩⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  exact (hall d hdp).resolve_left (not_not.mpr hd2)

/-- Computing the $r$-th prime `Nat.nth Nat.Prime r` in unary is polynomial-time computable. -/
theorem computableInPolyTime_nthPrime_unary :
    ComputableInPolyTime unaryUnit unaryUnit (Nat.nth Nat.Prime) := by
  have hB : ComputableInPolyTime unaryUnit unaryUnit (fun r ↦ 16 * (r + 2) ^ 2 + 1) := by
    have hr2 := padd' (computableInPolyTime_id unaryUnit) (pconst' 2)
    exact (padd' (pmul' (pconst' 16) (pmul' hr2 hr2)) (pconst' 1)).of_eq fun r ↦ by
      dsimp only [id_eq]; ring
  let enc1 := encodeProdList unaryUnit unaryUnit
  have hpiSucc : ComputableInPolyTime enc1 unaryUnit
      (fun q : ℕ × ℕ ↦ ((List.range (q.2 + 1)).filter fun m ↦ decide m.Prime).length) :=
    (padd' psnd' (pconst' 1)).count_lt (psnd'.comp computableInPolyTime_isPrime_unary)
  refine (hB.count_lt (ple' hpiSucc pfst')).of_eq fun r ↦ ?_
  have hpi_eq : ∀ k, ((List.range (k + 1)).filter fun m ↦ decide m.Prime).length =
      Nat.primeCounting' (k + 1) := fun k ↦ by
    rw [← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow_eq_filter_range]
    induction k + 1 with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, Finset.range_add_one,
        Finset.filter_insert, ih]
      by_cases hp : n.Prime <;> simp [hp, Finset.card_insert_of_notMem]
  let pr := Nat.nth Nat.Prime r
  have hiff : ∀ k, decide (((List.range (k + 1)).filter fun m ↦ decide m.Prime).length ≤ r) =
      decide (k < pr) := fun k ↦ by
    rw [hpi_eq k]; simp only [decide_eq_decide]
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hge
      have hpr_le : pr + 1 ≤ k + 1 := by omega
      have hmono := Nat.monotone_primeCounting' hpr_le
      have hsucc : Nat.primeCounting' (pr + 1) = r + 1 := by
        rw [← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow_succ,
          ite_eq_left (Nat.prime_nth_prime r),
          Finset.card_insert_of_notMem (Nat.notMem_primesBelow pr),
          Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting'_nth_eq]
      omega
    · have hle_pr : k + 1 ≤ pr := by omega
      exact (Nat.monotone_primeCounting' hle_pr).trans_eq (Nat.primeCounting'_nth_eq r)
  simp only [hiff]
  have hcnt : ∀ M p, p ≤ M → ((List.range M).filter (fun k ↦ decide (k < p))).length = p := by
    intro M; induction M with
    | zero => intro p hp; simp [show p = 0 by omega]
    | succ M ih =>
      intro p hp
      by_cases hpm : p ≤ M
      · simp [List.range_succ, ih p hpm, show ¬ M < p by omega]
      · obtain rfl : p = M + 1 := by omega
        rw [List.filter_eq_self.mpr fun k hk ↦ by simp [List.mem_range.mp hk], List.length_range]
  exact hcnt (16 * (r + 2) ^ 2 + 1) pr (by have := nth_prime_le_sixteen_mul_sq r; omega)

/-- Computing the $r$-th prime `Nat.nth Nat.Prime r` from unary `r` into binary
(`Computability.encodeBinaryNat`) is polynomial-time computable. -/
theorem computableInPolyTime_nthPrime_bin :
    ComputableInPolyTime unaryUnit encodeBinaryNat (Nat.nth Nat.Prime) :=
  computableInPolyTime_nthPrime_unary.comp computableInPolyTime_encodeBinaryNat_of_unary

end Papers.arxiv_2503_09983
