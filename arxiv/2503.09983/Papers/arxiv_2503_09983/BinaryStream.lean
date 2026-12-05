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

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Bit-List Decoding, Unary/Binary Conversions, and Stream Runtime Transfer

This module develops least-significant-bit-first binary bit-list decoding, trailing-zero
normalization, unary-to-binary conversion, and a general delimited binary-to-unary `Turing.FinTM2`
stream machine yielding pseudo-polynomial runtime transfer on `Computability.encodeBinaryNat` and
`Computability.encodeBinaryNatList`.

## Main declarations

- `Papers.arxiv_2503_09983.decodeBits`, `Papers.arxiv_2503_09983.decodeBits_encodeBinaryNat`,
  `Papers.arxiv_2503_09983.computableInPolyTime_binNormalize`,
  `Papers.arxiv_2503_09983.computableInPolyTime_encodeBinaryNat_of_unary`.
- `Papers.arxiv_2503_09983.streamBinToUnary`, `Papers.arxiv_2503_09983.pairDecode`,
  `Papers.arxiv_2503_09983.encodeUnaryNatList`,
  `Papers.arxiv_2503_09983.exists_finTM2_outputsInPolyValue_of_streamBinToUnary`,
  `Papers.arxiv_2503_09983.exists_tm2_outputsInPolyValue_of_decodeBits`,
  `Papers.arxiv_2503_09983.exists_tm2_outputsInPolyValue_unary_of_encodeBinaryNat`,
  `Papers.arxiv_2503_09983.exists_tm2_outputsInPolyValue_unary_of_encodeBinaryNatList`.

## Source correspondence

- Section 2 (`size_2` and `size_1` instance encodings): `decodeBits`, `encodeUnaryNatList`,
  `length_encodeBinaryNat_le_self`, `length_encodeBinaryNatList_le_two_mul_sum_add_length`.
- Section 4, Lemmas 9--10 and Theorem 2 (pseudo-polynomial runtime in $\mathrm{size}_1(I)$ on
  binary-encoded instances): `streamBinToUnary`,
  `exists_finTM2_outputsInPolyValue_of_streamBinToUnary`,
  `exists_tm2_outputsInPolyValue_unary_of_encodeBinaryNatList`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_09983

open Computability Turing StateTransition

/-! ### Bit-List Decoding, Normalization, and Unary-to-Binary Conversion -/

/-- Decodes a least-significant-bit-first Boolean list `bs` into a natural number via
`bs.foldr (fun b acc ↦ 2 * acc + if b then 1 else 0) 0`. -/
def decodeBits (bs : List Bool) : ℕ :=
  bs.foldr (fun b acc ↦ 2 * acc + if b then 1 else 0) 0

lemma decodeBits_def (bs : List Bool) :
    decodeBits bs = bs.foldr (fun b acc ↦ 2 * acc + if b then 1 else 0) 0 := by rfl

@[simp, grind =]
lemma decodeBits_nil : decodeBits [] = 0 := by rfl

@[simp, grind =]
lemma decodeBits_cons (b : Bool) (bs : List Bool) :
    decodeBits (b :: bs) = 2 * decodeBits bs + if b then 1 else 0 := by rfl

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

/-- `decodeBits` is a left inverse of `Computability.encodeBinaryNat`. -/
@[simp, grind =]
theorem decodeBits_encodeBinaryNat (n : ℕ) : decodeBits (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [encodeBinaryNat_zero, decodeBits_nil]
    · rw [encodeBinaryNat_eq_cons n hn, decodeBits_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

/-- Appending LSB-first bit lists shifts the suffix value by `2 ^ bs₁.length`. -/
theorem decodeBits_append (bs₁ bs₂ : List Bool) :
    decodeBits (bs₁ ++ bs₂) = decodeBits bs₁ + 2 ^ bs₁.length * decodeBits bs₂ := by
  induction bs₁ with
  | nil => simp
  | cons b bs₁ ih =>
    rw [List.cons_append, decodeBits_cons, ih, List.length_cons, pow_succ', decodeBits_cons]
    ring

@[simp, grind =]
lemma decodeBits_replicate_false (k : ℕ) : decodeBits (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- Indexed power-of-two sum representation of `decodeBits`. -/
theorem decodeBits_eq_sum_pow (bs : List Bool) :
    decodeBits bs = ∑ j ∈ Finset.range bs.length, if bs.getD j false then 2 ^ j else 0 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [decodeBits_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ']
    have hmul : (∑ j ∈ Finset.range bs.length, if bs.getD j false then 2 * 2 ^ j else 0) =
        2 * ∑ j ∈ Finset.range bs.length, if bs.getD j false then 2 ^ j else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hmul]

/-- Any bit list `bs` decodes to a value strictly below `2 ^ bs.length`. -/
theorem decodeBits_lt_two_pow (bs : List Bool) : decodeBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [decodeBits_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- Every `n : ℕ` is strictly bounded by `2 ^ (encodeBinaryNat n).length`. -/
theorem lt_two_pow_length_encodeBinaryNat (n : ℕ) : n < 2 ^ (encodeBinaryNat n).length := by
  simpa only [decodeBits_encodeBinaryNat] using decodeBits_lt_two_pow (encodeBinaryNat n)

/-- Every nonzero `n : ℕ` satisfies `2 ^ ((encodeBinaryNat n).length - 1) ≤ n`. -/
theorem two_pow_pred_le_of_encodeBinaryNat {n : ℕ} (hn : n ≠ 0) :
    2 ^ ((encodeBinaryNat n).length - 1) ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; simp [encodeBinaryNat_def, Nat.one_bits]
    · have hd0 : n / 2 ≠ 0 := by omega
      have hrec := ih (n / 2) (Nat.div_lt_self (by omega) (by decide)) hd0
      rw [encodeBinaryNat_eq_cons n hn, List.length_cons, Nat.add_sub_cancel]
      have hlen_pos : 1 ≤ (encodeBinaryNat (n / 2)).length := by
        rcases h : encodeBinaryNat (n / 2) with _ | ⟨_, _⟩
        · exfalso; exact hd0 (encodeBinaryNat_injective (h.trans encodeBinaryNat_zero.symm))
        · simp
      have hpow : 2 ^ (encodeBinaryNat (n / 2)).length =
          2 * 2 ^ ((encodeBinaryNat (n / 2)).length - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hlen_pos, pow_succ']
      omega

/-- If `n < 2 ^ L`, then `(encodeBinaryNat n).length ≤ L`. -/
theorem length_encodeBinaryNat_le_of_lt_two_pow {n L : ℕ} (h : n < 2 ^ L) :
    (encodeBinaryNat n).length ≤ L := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · by_contra hgt
    have hle : L ≤ (encodeBinaryNat n).length - 1 := by omega
    have hpow := (Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans
      (two_pow_pred_le_of_encodeBinaryNat hn)
    omega

/-- The binary bit-length `(encodeBinaryNat n).length` never exceeds `n` itself. -/
theorem length_encodeBinaryNat_le_self (n : ℕ) : (encodeBinaryNat n).length ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 := length_encodeBinaryNat_le n
    have h2 : Nat.log 2 n < n := Nat.log_lt_of_lt_pow hn n.lt_two_pow_self
    omega

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private def hasTrueFrom (bs : List Bool) (k : ℕ) : Bool :=
  (List.range bs.length).any fun j ↦ decide (k ≤ j) && bs.getD j false

private def normLen (bs : List Bool) : ℕ :=
  ((List.range bs.length).filter (hasTrueFrom bs)).length

private lemma hasTrueFrom_cons_zero (b : Bool) (bs : List Bool) :
    hasTrueFrom (b :: bs) 0 = (b || hasTrueFrom bs 0) := by
  simp only [hasTrueFrom, List.length_cons, List.range_succ_eq_map, List.any_cons,
    Nat.zero_le, decide_true, Bool.true_and, List.getD_cons_zero, List.any_map]
  cases b <;> simp [Function.comp_def]

private lemma hasTrueFrom_cons_succ (b : Bool) (bs : List Bool) (k : ℕ) :
    hasTrueFrom (b :: bs) (k + 1) = hasTrueFrom bs k := by
  simp only [hasTrueFrom, List.length_cons, List.range_succ_eq_map, List.any_cons,
    show decide (k + 1 ≤ 0) = false by simp, Bool.false_and, Bool.false_or, List.any_map]
  rfl

private lemma decodeBits_eq_zero_iff_hasTrueFrom_zero (bs : List Bool) :
    decodeBits bs = 0 ↔ hasTrueFrom bs 0 = false := by
  induction bs with
  | nil => simp [hasTrueFrom]
  | cons b bs ih =>
    rw [decodeBits_cons, hasTrueFrom_cons_zero, Bool.or_eq_false_iff, ← ih]
    cases b <;> simp

private lemma normLen_spec (bs : List Bool) :
    (List.range (normLen bs)).map (fun k ↦ bs.getD k false) = encodeBinaryNat (decodeBits bs) := by
  induction bs with
  | nil => simp [normLen]
  | cons b bs ih =>
    by_cases hz : decodeBits (b :: bs) = 0
    · rw [hz, encodeBinaryNat_zero]
      have h0 : hasTrueFrom (b :: bs) 0 = false :=
        (decodeBits_eq_zero_iff_hasTrueFrom_zero (b :: bs)).mp hz
      have hall : ∀ k, hasTrueFrom (b :: bs) k = false := fun k ↦ by
        simp only [hasTrueFrom, Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq, not_exists, not_and] at h0 ⊢
        intro j hj _; exact h0 j hj (Nat.zero_le j)
      have hnl : normLen (b :: bs) = 0 := by
        simp [normLen, List.filter_eq_nil_iff, hall]
      simp [hnl]
    · have h0 : hasTrueFrom (b :: bs) 0 = true := by
        cases h : hasTrueFrom (b :: bs) 0
        · exact (hz ((decodeBits_eq_zero_iff_hasTrueFrom_zero (b :: bs)).mpr h)).elim
        · rfl
      have hnl : normLen (b :: bs) = normLen bs + 1 := by
        simp only [normLen, List.length_cons, List.range_succ_eq_map, List.filter_cons, h0,
          ↓reduceIte, List.length_cons, List.filter_map]
        have hfeq : (hasTrueFrom (b :: bs) ∘ Nat.succ) = hasTrueFrom bs :=
          funext (hasTrueFrom_cons_succ b bs)
        rw [hfeq, List.length_map]
      rw [hnl, List.range_succ_eq_map, List.map_cons, List.map_map, List.getD_cons_zero]
      have htl : List.map ((fun k ↦ (b :: bs).getD k false) ∘ Nat.succ) (List.range (normLen bs)) =
          (List.range (normLen bs)).map (fun k ↦ bs.getD k false) := by
        congr 1
      rw [htl, ih, encodeBinaryNat_eq_cons _ hz, decodeBits_cons]
      congr 1
      · cases b <;> simp
      · congr 1; cases b <;> simp; omega

/-- Stripping trailing `false` bits (`bs ↦ encodeBinaryNat (decodeBits bs)`) is computable in
polynomial time. -/
theorem computableInPolyTime_binNormalize :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs ↦ encodeBinaryNat (decodeBits bs)) := by
  let idB := (id : List Bool → List Bool)
  let enc1 := encodeProdList idB unaryUnit
  have hlen0 : ComputableInPolyTime idB unaryUnit List.length := computableInPolyTime_length idB
  have hhas : ComputableInPolyTime enc1 encodeBool (fun p : List Bool × ℕ ↦ hasTrueFrom p.1 p.2) :=
    (pfst.comp hlen0).exists_lt
      ((ple (pfst.comp psnd) (psnd (ea := enc1) (eb := unaryUnit))).and
        (pgetD (pfst.comp pfst) psnd))
  have hnorm : ComputableInPolyTime idB unaryUnit normLen := hlen0.count_lt hhas
  exact (hnorm.build_bool_list (pgetD pfst psnd)).of_eq fun bs ↦ normLen_spec bs

private lemma encodeBinaryNat_div_pow_spec (n j : ℕ) :
    (j < (encodeBinaryNat n).length ↔ 0 < n / 2 ^ j) ∧
      (j < (encodeBinaryNat n).length →
        (encodeBinaryNat n).getD j false = decide ((n / 2 ^ j) % 2 = 1)) := by
  induction j generalizing n with
  | zero =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons n hn]; simp [Nat.pos_of_ne_zero hn]
  | succ j ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons n hn, List.length_cons, List.getD_cons_succ, pow_succ',
        ← Nat.div_div_eq_div_mul]
      exact ⟨by simpa using (ih (n / 2)).1, fun hj ↦ (ih (n / 2)).2 (by omega)⟩

/-- Converting unary `n` (`Computability.unaryUnit`) to binary (`Computability.encodeBinaryNat`) is
computable in polynomial time. -/
theorem computableInPolyTime_encodeBinaryNat_of_unary :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let enc := encodeProdList unaryUnit unaryUnit
  let init : ℕ × ℕ → List Bool := fun p ↦ List.replicate p.1 true
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ List.replicate (q.2.length / 2) true
  have hinv : ∀ p k, iterUnary step init p k = List.replicate (p.1 / 2 ^ k) true :=
    fun ⟨n, _⟩ k ↦ by
      induction k with
      | zero => simp [init]
      | succ k ih =>
        rw [iterUnary_succ, ih]; simp [step, Nat.div_div_eq_div_mul, pow_succ]
  have hrepT : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun m ↦ List.replicate m true) :=
    ((computableInPolyTime_id unaryUnit).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id)
      (id : List Bool → List Bool) step :=
    (pdiv (psnd.comp (computableInPolyTime_length id)) (pconst 2)).comp hrepT
  have hiter := psnd.iterate_unary (ea := enc) (init := init) (step := step)
    (pfst.comp hrepT) hstep Polynomial.X fun ⟨n, _⟩ k _ ↦ by
      rw [hinv (n, _) k]; simp only [enc, List.length_replicate, Polynomial.eval_X,
        length_encodeProdList, length_unaryUnit]
      exact (Nat.div_le_self n (2 ^ k)).trans (by omega)
  have hdivPow : ComputableInPolyTime enc unaryUnit (fun p : ℕ × ℕ ↦ p.1 / 2 ^ p.2) :=
    (hiter.comp (computableInPolyTime_length id)).of_eq fun ⟨n, j⟩ ↦ by
      dsimp only [Function.comp_apply]; rw [hinv (n, j) j]; simp
  have hlen : ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ (encodeBinaryNat n).length) := by
    refine ((computableInPolyTime_id unaryUnit).count_lt
      (plt (pconst 0) hdivPow)).of_eq fun n ↦ ?_
    have hpred : (fun i ↦ decide (0 < n / 2 ^ i)) =
        (fun i ↦ decide (i < (encodeBinaryNat n).length)) := funext fun i ↦ by
      simp only [decide_eq_decide]; exact (encodeBinaryNat_div_pow_spec n i).1.symm
    dsimp only [id_eq]; rw [hpred]
    have hcnt : ∀ m k, k ≤ m → ((List.range m).filter (fun i ↦ decide (i < k))).length = k := by
      intro m; induction m with
      | zero => intro k hk; simp [show k = 0 by omega]
      | succ m ihm =>
        intro k hk
        by_cases hkm : k ≤ m
        · simp [List.range_succ, ihm k hkm, show ¬ m < k by omega]
        · obtain rfl : k = m + 1 := by omega
          rw [List.filter_eq_self.mpr fun i hi ↦ by simp [List.mem_range.mp hi], List.length_range]
    exact hcnt n (encodeBinaryNat n).length (length_encodeBinaryNat_le_self n)
  have hbits : ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeBinaryNat := by
    refine (hlen.build_bool_list (peq (pmod hdivPow (pconst 2)) (pconst 1))).of_eq fun n ↦ ?_
    refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    rw [← (encodeBinaryNat_div_pow_spec n j).2 h1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]
  rcases computableInPolyTime_iff.mp hbits with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun n ↦ M.outputsFun n }⟩

/-! ### Delimited Binary-to-Unary `FinTM2` and Pseudo-Polynomial Runtime Transfer -/

/-- Auxiliary right-to-left state `(acc, out)` for `streamBinToUnary`: accumulates LSB-first bits
`.inl b` into `acc` and flushes `List.replicate acc (.inl ())` at each delimiter `.inr d`. -/
def streamBinToUnaryAux {δ : Type} : List (Bool ⊕ δ) → ℕ × List (Unit ⊕ δ)
  | [] => (0, [])
  | .inl b :: xs =>
    let p := streamBinToUnaryAux xs
    (2 * p.1 + if b then 1 else 0, p.2)
  | .inr d :: xs =>
    let p := streamBinToUnaryAux xs
    (0, .inr d :: (List.replicate p.1 (.inl ()) ++ p.2))

lemma streamBinToUnaryAux_def {δ : Type} (L : List (Bool ⊕ δ)) :
    streamBinToUnaryAux L =
      match L with
      | [] => (0, [])
      | .inl b :: xs =>
        let p := streamBinToUnaryAux xs
        (2 * p.1 + if b then 1 else 0, p.2)
      | .inr d :: xs =>
        let p := streamBinToUnaryAux xs
        (0, .inr d :: (List.replicate p.1 (.inl ()) ++ p.2)) := by
  cases L with
  | nil => rfl
  | cons tok xs => cases tok <;> rfl

@[simp, grind =]
lemma streamBinToUnaryAux_nil {δ : Type} :
    streamBinToUnaryAux ([] : List (Bool ⊕ δ)) = (0, []) := by rfl

@[simp, grind =]
lemma streamBinToUnaryAux_cons_inl {δ : Type} (b : Bool) (xs : List (Bool ⊕ δ)) :
    streamBinToUnaryAux (.inl b :: xs) =
      (2 * (streamBinToUnaryAux xs).1 + if b then 1 else 0, (streamBinToUnaryAux xs).2) := by rfl

@[simp, grind =]
lemma streamBinToUnaryAux_cons_inr {δ : Type} (d : δ) (xs : List (Bool ⊕ δ)) :
    streamBinToUnaryAux (.inr d :: xs) =
      (0, .inr d :: (List.replicate (streamBinToUnaryAux xs).1 (.inl ()) ++
        (streamBinToUnaryAux xs).2)) := by rfl

/-- Converts a delimited binary token stream `List (Bool ⊕ δ)` into a delimited unary stream
`List (Unit ⊕ δ)`, replacing each maximal contiguous run of LSB-first bits `.inl b` by
`decodeBits` unary tokens `.inl ()` while preserving all delimiters `.inr d` in order. -/
def streamBinToUnary {δ : Type} (L : List (Bool ⊕ δ)) : List (Unit ⊕ δ) :=
  let p := streamBinToUnaryAux L
  List.replicate p.1 (.inl ()) ++ p.2

lemma streamBinToUnary_def {δ : Type} (L : List (Bool ⊕ δ)) :
    streamBinToUnary L =
      List.replicate (streamBinToUnaryAux L).1 (.inl ()) ++ (streamBinToUnaryAux L).2 := by rfl

@[simp, grind =]
lemma streamBinToUnary_nil {δ : Type} : streamBinToUnary ([] : List (Bool ⊕ δ)) = [] := by rfl

@[simp, grind =]
lemma streamBinToUnary_cons_inr {δ : Type} (d : δ) (xs : List (Bool ⊕ δ)) :
    streamBinToUnary (.inr d :: xs) = .inr d :: streamBinToUnary xs := by
  simp [streamBinToUnary_def]

/-- `streamBinToUnary` splits cleanly across any delimiter `.inr d`. -/
theorem streamBinToUnary_append_inr {δ : Type} (xs ys : List (Bool ⊕ δ)) (d : δ) :
    streamBinToUnary (xs ++ .inr d :: ys) =
      streamBinToUnary xs ++ .inr d :: streamBinToUnary ys := by
  have haux : streamBinToUnaryAux (xs ++ .inr d :: ys) =
      ((streamBinToUnaryAux xs).1,
        (streamBinToUnaryAux xs).2 ++ .inr d :: streamBinToUnary ys) := by
    induction xs with
    | nil => simp [streamBinToUnary_def]
    | cons tok xs ih =>
      rcases tok with b | d'
      · simp [ih]
      · simp [ih, List.append_assoc]
  simp [streamBinToUnary_def, haux, List.append_assoc]

@[simp, grind =]
theorem streamBinToUnary_map_inl {δ : Type} (bs : List Bool) :
    streamBinToUnary (bs.map Sum.inl : List (Bool ⊕ δ)) =
      (unaryUnit (decodeBits bs)).map Sum.inl := by
  have haux : streamBinToUnaryAux (bs.map Sum.inl : List (Bool ⊕ δ)) = (decodeBits bs, []) := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [ih]
  rw [streamBinToUnary_def, haux, List.append_nil, unaryUnit_def, List.map_replicate]

@[grind =]
theorem streamBinToUnary_encodeBinaryNat {δ : Type} (n : ℕ) :
    streamBinToUnary ((encodeBinaryNat n).map Sum.inl : List (Bool ⊕ δ)) =
      (unaryUnit n).map Sum.inl := by
  rw [streamBinToUnary_map_inl, decodeBits_encodeBinaryNat]

section LowLevelTM2

private lemma cfg_ext' {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iter_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iter_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

private lemma ex_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iter_some_step f s hstep, hev]⟩

private lemma ex_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

private noncomputable def mkOutputsInTime {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := cfg_ext' hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [(cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm]
  have hhalt : haltList tm L' = c₁ := cfg_ext' hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [(cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

private noncomputable def optWitness (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

private lemma optWitness_isSome {α : Type} (x : α) : (optWitness α).isSome := by
  classical simp [optWitness, show Nonempty α from ⟨x⟩]

private def liftStmt' {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (liftStmt' injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt' injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt' injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (liftStmt' injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (liftStmt' injK injΛ onHalt getσ setσ q₁) (liftStmt' injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

private def liftCfg' {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

private lemma iterate_liftStmt' {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = liftStmt' injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (liftCfg' injK injΛ onHalt mkσ mkStk c)) =
      some (liftCfg' injK injΛ onHalt mkσ mkStk c') := by
  have haux : ∀ (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))),
      TM2.stepAux (liftStmt' injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
        liftCfg' injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := fun s ↦ by
    induction s with
    | push k f q ih =>
      intro v S; simp only [liftStmt', TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
    | peek k f q ih =>
      intro v S; simp only [liftStmt', TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
    | pop k f q ih =>
      intro v S; simp only [liftStmt', TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
    | load a q ih =>
      intro v S; simp only [liftStmt', TM2.stepAux, hget, hset]; exact ih _ S
    | branch c q₁ q₂ ih₁ ih₂ =>
      intro v S; simp only [liftStmt', TM2.stepAux, hget]
      cases c v <;> [exact ih₂ v S; exact ih₁ v S]
    | goto l => intro v S; simp [liftStmt', TM2.stepAux, liftCfg', hget]
    | halt => intro _ _; cases onHalt <;> rfl
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [iter_none] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [iter_some_step _ t hstep₀] at ht
      have hstep : TM2.step M' (liftCfg' injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (liftCfg' injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, haux]
      rw [iter_some_step _ t hstep]; exact ih ht

private def xferStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

private lemma ex_xferStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = xferStmt kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [(subst hk2; simp [hk1]); simp [hk1, hk2]]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [xferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (cfg_ext' rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine ex_step ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [xferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfg_ext' rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
          Function.update_of_ne hk]; rfl

private noncomputable def spliceAux {αΓ βΓ γΓ : Type} [Fintype βΓ]
    (M₁ : TM2ComputableAux αΓ βΓ) (M₂ : TM2ComputableAux βΓ γΓ) :
    TM2ComputableAux αΓ γΓ := by
  let _ := M₁.tm.kDecidableEq; let _ := M₂.tm.kDecidableEq
  let _ := M₁.tm.kFin; let _ := M₂.tm.kFin
  let _ := M₁.tm.ΛFin; let _ := M₂.tm.ΛFin
  let _ := M₁.tm.σFin; let _ := M₂.tm.σFin
  let _ := M₁.tm.Γk₀Fin; let _ := M₂.tm.Γk₀Fin
  let K' := (M₁.tm.K ⊕ M₂.tm.K) ⊕ Unit
  let Γ' : K' → Type := fun
    | .inl (.inl k) => M₁.tm.Γ k | .inl (.inr k) => M₂.tm.Γ k | .inr () => βΓ
  let Λ' := (M₁.tm.Λ ⊕ M₂.tm.Λ) ⊕ Bool
  let σ' := M₁.tm.σ × M₂.tm.σ × Option βΓ × Option (M₂.tm.Γ M₂.tm.k₀)
  let v₀ : σ' := (M₁.tm.initialState, M₂.tm.initialState, none, none)
  let injK₁ : M₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : M₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : M₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : M₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl (.inl l) =>
      liftStmt' injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (M₁.tm.m l)
    | .inr false =>
      xferStmt (injK₁ M₁.tm.k₁) (.inr ()) M₁.outputAlphabet
        (fun s ↦ s.2.2.1) (fun o ↦ (M₁.tm.initialState, M₂.tm.initialState, o, none)) v₀
        (.inr false) (some (.inr true)) (optWitness βΓ)
    | .inr true =>
      xferStmt (.inr ()) (injK₂ M₂.tm.k₀) M₂.inputAlphabet.symm
        (fun s ↦ s.2.2.2) (fun o ↦ (M₁.tm.initialState, M₂.tm.initialState, none, o)) v₀
        (.inr true) (some (injΛ₂ M₂.tm.main)) (optWitness (M₂.tm.Γ M₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt' injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (M₂.tm.m l)
  let instΓk₀ : Fintype (Γ' (injK₁ M₁.tm.k₀)) := M₁.tm.Γk₀Fin
  exact
    { tm := { K := K', k₀ := injK₁ M₁.tm.k₀, k₁ := injK₂ M₂.tm.k₁, Γ := Γ',
              Λ := Λ', main := injΛ₁ M₁.tm.main, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := prog }
      inputAlphabet := M₁.inputAlphabet
      outputAlphabet := M₂.outputAlphabet }

private lemma spliceAux_outputsInTime {αΓ βΓ γΓ : Type} [Fintype βΓ]
    (M₁ : TM2ComputableAux αΓ βΓ) (M₂ : TM2ComputableAux βΓ γΓ)
    (w₁ : List αΓ) (w₂ : List βΓ) (w₃ : List γΓ) (t₁ t₂ : ℕ)
    (h₁ : TM2OutputsInTime M₁.tm (w₁.map M₁.inputAlphabet.invFun)
      (some (w₂.map M₁.outputAlphabet.invFun)) t₁)
    (h₂ : TM2OutputsInTime M₂.tm (w₂.map M₂.inputAlphabet.invFun)
      (some (w₃.map M₂.outputAlphabet.invFun)) t₂) :
    Nonempty (TM2OutputsInTime (spliceAux M₁ M₂).tm
      (w₁.map (spliceAux M₁ M₂).inputAlphabet.invFun)
      (some (w₃.map (spliceAux M₁ M₂).outputAlphabet.invFun))
      (t₁ + 2 * w₂.length + 2 + t₂)) := by
  let _ := M₁.tm.kDecidableEq; let _ := M₂.tm.kDecidableEq
  let _ := M₁.tm.kFin; let _ := M₂.tm.kFin
  let _ := M₁.tm.ΛFin; let _ := M₂.tm.ΛFin
  let _ := M₁.tm.σFin; let _ := M₂.tm.σFin
  let _ := M₁.tm.Γk₀Fin; let _ := M₂.tm.Γk₀Fin
  let M := spliceAux M₁ M₂
  let K' := (M₁.tm.K ⊕ M₂.tm.K) ⊕ Unit
  let Γ' : K' → Type := fun
    | .inl (.inl k) => M₁.tm.Γ k | .inl (.inr k) => M₂.tm.Γ k | .inr () => βΓ
  let Λ' := (M₁.tm.Λ ⊕ M₂.tm.Λ) ⊕ Bool
  let σ' := M₁.tm.σ × M₂.tm.σ × Option βΓ × Option (M₂.tm.Γ M₂.tm.k₀)
  let v₀ : σ' := (M₁.tm.initialState, M₂.tm.initialState, none, none)
  let injK₁ : M₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : M₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : M₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : M₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := M.tm.m
  let in₁ := w₁.map M₁.inputAlphabet.invFun
  let out₁ := w₂.map M₁.outputAlphabet.invFun
  let in₂ := w₂.map M₂.inputAlphabet.invFun
  let out₂ := w₃.map M₂.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (M₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mkStk₂ : (∀ k, List (M₂.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg (fun k ↦ Γ' (injK₁ k)) M₁.tm.Λ M₁.tm.σ := initList M₁.tm in₁
  let halt₁ : TM2.Cfg (fun k ↦ Γ' (injK₁ k)) M₁.tm.Λ M₁.tm.σ := haltList M₁.tm out₁
  let init₂ : TM2.Cfg (fun k ↦ Γ' (injK₂ k)) M₂.tm.Λ M₂.tm.σ := initList M₂.tm in₂
  let halt₂ : TM2.Cfg (fun k ↦ Γ' (injK₂ k)) M₂.tm.Λ M₂.tm.σ := haltList M₂.tm out₂
  have hp₁ : ∃ s ≤ t₁,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg' injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, M₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg' injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, M₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨h₁.steps, h₁.steps_le_m, iterate_liftStmt' injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, M₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | ⟨⟩)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
        · rfl
        · rfl)
      (M₁.tm.m : M₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) M₁.tm.Λ M₁.tm.σ) prog (fun _ ↦ rfl)
      h₁.steps (by exact h₁.evals_in_steps)⟩
  have hcfg₁_end : liftCfg' injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, M₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ M₁.tm.k₁) out₁) (.inr ()) []⟩ :=
    cfg_ext' rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg', mkStk₁, halt₁, haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
        by_cases hk : k = M₁.tm.k₁
        · subst hk; simp [injK₁]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ M₁.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) | .inr () => rfl
  rw [hcfg₁_end] at hp₁
  have hp_rev₁ := ex_xferStmt prog (injK₁ M₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
    M₁.outputAlphabet (fun s ↦ s.2.2.1) (fun o ↦ (M₁.tm.initialState, M₂.tm.initialState, o, none))
    v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (optWitness βΓ) optWitness_isSome rfl
    emptyStk (out₁ : List (Γ' (injK₁ M₁.tm.k₁))) ([] : List (Γ' (.inr ())))
  have hout₁_map : out₁.reverse.map M₁.outputAlphabet ++ [] = w₂.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hout₁_map] at hp_rev₁
  have hstk_mid :
      Function.update (Function.update emptyStk (injK₁ M₁.tm.k₁) []) (.inr ()) w₂.reverse =
      Function.update (Function.update emptyStk (.inr ()) w₂.reverse) (injK₂ M₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | u)
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₂ M₂.tm.k₀ ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
      by_cases hk : k = M₁.tm.k₁
      · subst hk; simp [emptyStk, injK₁]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ M₁.tm.k₁ ↦
          hk (Sum.inl.inj (Sum.inl.inj h)))]
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₁ M₁.tm.k₁ ↦ nomatch h)]
      by_cases hk : k = M₂.tm.k₀
      · subst hk; simp [emptyStk, injK₂]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ M₂.tm.k₀ ↦
          hk (Sum.inr.inj (Sum.inl.inj h)))]; rfl
    · cases u
      rw [Function.update_self,
        Function.update_of_ne (a := (Sum.inr () : K')) (a' := injK₂ M₂.tm.k₀)
          (fun h ↦ nomatch h),
        Function.update_self]
  rw [hstk_mid] at hp_rev₁
  have hp_rev₂ := ex_xferStmt prog (.inr ()) (injK₂ M₂.tm.k₀) (fun h ↦ nomatch h)
    M₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (M₁.tm.initialState, M₂.tm.initialState, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ M₂.tm.main)) (optWitness (M₂.tm.Γ M₂.tm.k₀))
    optWitness_isSome rfl emptyStk (w₂.reverse : List (Γ' (.inr ())))
    ([] : List (Γ' (injK₂ M₂.tm.k₀)))
  have hmid_map : w₂.reverse.reverse.map M₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hmid_map] at hp_rev₂
  have hcfg₂_start :
      (⟨some (injΛ₂ M₂.tm.main), v₀,
        Function.update (Function.update emptyStk (.inr ()) []) (injK₂ M₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg' injK₂ injΛ₂ none (fun v ↦ (M₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
    cfg_ext' rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg', mkStk₂, init₂, initList, emptyStk]
        by_cases hk : k = M₂.tm.k₀
        · subst hk; simp [injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ M₂.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
          simp [hk]
  rw [hcfg₂_start] at hp_rev₂
  have hp₂ : ∃ s ≤ t₂,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg' injK₂ injΛ₂ none
          (fun v ↦ (M₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (liftCfg' injK₂ injΛ₂ none
          (fun v ↦ (M₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨h₂.steps, h₂.steps_le_m, iterate_liftStmt' injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (M₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | ⟨⟩)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mkStk₂, hk]
        · rfl)
      (M₂.tm.m : M₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) M₂.tm.Λ M₂.tm.σ) prog (fun _ ↦ rfl)
      h₂.steps (by exact h₂.evals_in_steps)⟩
  rcases ex_trans (ex_trans (ex_trans hp₁ hp_rev₁) hp_rev₂) hp₂ with ⟨s, hs, hev⟩
  have hout₁_len : out₁.length = w₂.length := by simp [out₁]
  have hw₂_rev : w₂.reverse.length = w₂.length := List.length_reverse
  have hev' : ∃ s ≤ t₁ + 2 * w₂.length + 2 + t₂,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg' injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, M₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg' injK₂ injΛ₂ none
          (fun v ↦ (M₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨s, hs.trans (by omega), hev⟩
  let instΓk₀ : Fintype (Γ' (injK₁ M₁.tm.k₀)) := M₁.tm.Γk₀Fin
  refine ⟨@mkOutputsInTime K' _ _ (injK₁ M₁.tm.k₀) (injK₂ M₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ M₁.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ M₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ M₂.tm.k₁))) (t₁ + 2 * w₂.length + 2 + t₂)
    (liftCfg' injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, M₂.tm.initialState, none, none)) mkStk₁ init₁)
    (liftCfg' injK₂ injΛ₂ none
      (fun v ↦ (M₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [liftCfg', mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [liftCfg', mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev'⟩
  · rcases j with ((k | _) | ⟨⟩)
    · simp [liftCfg', mkStk₁, init₁, initList, show k ≠ M₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    · rfl
    · rfl
  · rcases j with ((_ | k) | ⟨⟩)
    · rfl
    · simp [liftCfg', mkStk₂, halt₂, haltList, show k ≠ M₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
    · rfl

/-! #### Explicit 5-stack `FinTM2` for `streamBinToUnary` -/

private abbrev streamΓ (δ : Type) : Fin 5 → Type
  | 0 | 1 => Bool ⊕ δ
  | 2 | 3 => Unit
  | 4 => Unit ⊕ δ

private def streamCfg (δ : Type) (l : Option (Fin 6)) (v : Option (Bool ⊕ δ) × Bool)
    (u₀ u₁ : List (Bool ⊕ δ)) (a₂ a₃ : ℕ) (out : List (Unit ⊕ δ)) :
    TM2.Cfg (streamΓ δ) (Fin 6) (Option (Bool ⊕ δ) × Bool) :=
  ⟨l, v, fun
    | 0 => u₀ | 1 => u₁ | 2 => List.replicate a₂ () | 3 => List.replicate a₃ () | 4 => out⟩

private def streamProg (δ : Type) :
    Fin 6 → TM2.Stmt (streamΓ δ) (Fin 6) (Option (Bool ⊕ δ) × Bool)
  | 0 => .pop 0 (fun _ o ↦ (o, o.isSome))
      (.branch Prod.snd
        (.push 1 (fun s ↦ s.1.getD (.inl false))
          (.load (fun _ ↦ (none, false)) (.goto fun _ ↦ 0)))
        (.load (fun _ ↦ (none, false)) (.goto fun _ ↦ 1)))
  | 1 => .pop 1 (fun _ o ↦ (o, o.isSome))
      (.branch Prod.snd
        (.branch (fun s ↦ match s.1 with | some (.inl _) => true | _ => false)
          (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ 2))
          (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ 4)))
        (.load (fun _ ↦ (none, false)) (.goto fun _ ↦ 5)))
  | 2 => .pop 2 (fun s o ↦ (s.1, o.isSome))
      (.branch Prod.snd
        (.push 3 (fun _ ↦ ()) (.push 3 (fun _ ↦ ())
          (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ 2))))
        (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ 3)))
  | 3 => .pop 3 (fun s o ↦ (s.1, o.isSome))
      (.branch Prod.snd
        (.push 2 (fun _ ↦ ()) (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ 3)))
        (.branch (fun s ↦ match s.1 with | some (.inl true) => true | _ => false)
          (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ (none, false)) (.goto fun _ ↦ 1)))
          (.load (fun _ ↦ (none, false)) (.goto fun _ ↦ 1))))
  | 4 => .pop 2 (fun s o ↦ (s.1, o.isSome))
      (.branch Prod.snd
        (.push 4 (fun _ ↦ .inl ()) (.load (fun s ↦ (s.1, false)) (.goto fun _ ↦ 4)))
        (.push 4 (fun s ↦ match s.1 with | some (.inr d) => .inr d | _ => .inl ())
          (.load (fun _ ↦ (none, false)) (.goto fun _ ↦ 1))))
  | 5 => .pop 2 (fun _ o ↦ (none, o.isSome))
      (.branch Prod.snd
        (.push 4 (fun _ ↦ .inl ()) (.load (fun _ ↦ (none, false)) (.goto fun _ ↦ 5)))
        (.load (fun _ ↦ (none, false)) .halt))

private def revStreamStep {δ : Type} (acc : ℕ) (out : List (Unit ⊕ δ)) :
    List (Bool ⊕ δ) → ℕ × List (Unit ⊕ δ)
  | [] => (acc, out)
  | .inl b :: u => revStreamStep (2 * acc + if b then 1 else 0) out u
  | .inr d :: u => revStreamStep 0 (.inr d :: (List.replicate acc (.inl ()) ++ out)) u

private lemma revStreamStep_append_singleton {δ : Type} (acc : ℕ) (out : List (Unit ⊕ δ))
    (u : List (Bool ⊕ δ)) (tok : Bool ⊕ δ) :
    revStreamStep acc out (u ++ [tok]) =
      let p := revStreamStep acc out u
      match tok with
      | .inl b => (2 * p.1 + if b then 1 else 0, p.2)
      | .inr d => (0, .inr d :: (List.replicate p.1 (.inl ()) ++ p.2)) := by
  induction u generalizing acc out with
  | nil => cases tok <;> rfl
  | cons x _ ih => cases x <;> exact ih _ _

private lemma revStreamStep_reverse {δ : Type} (L : List (Bool ⊕ δ)) :
    revStreamStep 0 [] L.reverse = streamBinToUnaryAux L := by
  induction L with
  | nil => rfl
  | cons tok _ ih =>
    rw [List.reverse_cons, revStreamStep_append_singleton, ih]
    cases tok <;> rfl

private lemma acc_add_len_le_revStreamStep {δ : Type} (acc : ℕ) (out : List (Unit ⊕ δ))
    (u : List (Bool ⊕ δ)) :
    acc + out.length ≤ (revStreamStep acc out u).1 + (revStreamStep acc out u).2.length := by
  induction u generalizing acc out with
  | nil => exact le_rfl
  | cons tok u ih =>
    rcases tok with b | d
    · exact (by omega : acc + out.length ≤ (2 * acc + if b then 1 else 0) + out.length).trans
        (ih _ _)
    · refine le_trans ?_ (ih 0 (.inr d :: (List.replicate acc (.inl ()) ++ out)))
      simp only [List.length_cons, List.length_append, List.length_replicate, Nat.zero_add]
      omega

private noncomputable def streamAux (δ : Type) [Fintype δ] :
    TM2ComputableAux (Bool ⊕ δ) (Unit ⊕ δ) where
  tm :=
    { K := Fin 5, k₀ := 0, k₁ := 4, Γ := streamΓ δ, Λ := Fin 6, main := 0,
      σ := Option (Bool ⊕ δ) × Bool, initialState := (none, false),
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ δ)), m := streamProg δ }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

private lemma streamAux_outputsInTime (δ : Type) [Fintype δ] (L : List (Bool ⊕ δ)) :
    Nonempty (TM2OutputsInTime (streamAux δ).tm L (some (streamBinToUnary L))
      (4 * (L.length + (streamBinToUnary L).length + 1) ^ 2)) := by
  let p := streamProg δ
  have hrev : ∀ (u acc : List (Bool ⊕ δ)), ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (streamCfg δ (some 0) (none, false) u acc 0 0 [])) =
        some (streamCfg δ (some 1) (none, false) [] (u.reverse ++ acc) 0 0 []) := fun u ↦ by
    induction u with
    | nil =>
      intro acc; refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      exact congrArg some (cfg_ext' rfl rfl fun i ↦ by fin_cases i <;> rfl)
    | cons x _ ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      refine ex_step ?_ (ih (x :: acc))
      exact congrArg some (cfg_ext' rfl rfl fun i ↦ by fin_cases i <;> rfl)
  have hdbl : ∀ (b : Bool) (u₁ : List (Bool ⊕ δ)) (a₂ a₃ : ℕ) (out : List (Unit ⊕ δ)),
      ∃ s ≤ a₂ + 1,
        (flip bind (TM2.step p))^[s]
          (some (streamCfg δ (some 2) (some (.inl b), false) [] u₁ a₂ a₃ out)) =
          some (streamCfg δ (some 3) (some (.inl b), false) [] u₁ 0 (2 * a₂ + a₃) out) :=
    fun b u₁ a₂ ↦ by
      induction a₂ with
      | zero =>
        intro a₃ out; rw [Nat.mul_zero, Nat.zero_add]
        refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext' rfl rfl fun i ↦ by
          fin_cases i <;> simp [p, streamProg, streamCfg, TM2.stepAux])
      | succ a₂ ih =>
        intro a₃ out
        rw [Nat.add_right_comm, show 2 * (a₂ + 1) + a₃ = 2 * a₂ + (a₃ + 2) by omega]
        refine ex_step ?_ (ih (a₃ + 2) out)
        exact congrArg some (cfg_ext' rfl rfl fun i ↦ by
          fin_cases i <;> simp [p, streamProg, streamCfg, TM2.stepAux, List.replicate_succ])
  have hback : ∀ (b : Bool) (u₁ : List (Bool ⊕ δ)) (a₂ a₃ : ℕ) (out : List (Unit ⊕ δ)),
      ∃ s ≤ a₃ + 1,
        (flip bind (TM2.step p))^[s]
          (some (streamCfg δ (some 3) (some (.inl b), false) [] u₁ a₂ a₃ out)) =
          some (streamCfg δ (some 1) (none, false) [] u₁
            (a₂ + a₃ + if b then 1 else 0) 0 out) := fun b u₁ a₂ a₃ ↦ by
    induction a₃ generalizing a₂ with
    | zero =>
      intro out; rw [Nat.add_zero]
      refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      cases b <;> exact congrArg some (cfg_ext' rfl rfl fun i ↦ by
        fin_cases i <;> simp [p, streamProg, streamCfg, TM2.stepAux, List.replicate_succ])
    | succ a₃ ih =>
      intro out
      rw [Nat.add_right_comm (m := 1), show a₂ + (a₃ + 1) = (a₂ + 1) + a₃ by omega]
      refine ex_step ?_ (ih (a₂ + 1) out)
      exact congrArg some (cfg_ext' rfl rfl fun i ↦ by
        fin_cases i <;> simp [p, streamProg, streamCfg, TM2.stepAux, List.replicate_succ])
  have hflush : ∀ (d : δ) (u₁ : List (Bool ⊕ δ)) (a₂ : ℕ) (out : List (Unit ⊕ δ)),
      ∃ s ≤ a₂ + 1,
        (flip bind (TM2.step p))^[s]
          (some (streamCfg δ (some 4) (some (.inr d), false) [] u₁ a₂ 0 out)) =
          some (streamCfg δ (some 1) (none, false) [] u₁ 0 0
            (.inr d :: (List.replicate a₂ (.inl ()) ++ out))) := fun d u₁ a₂ ↦ by
    induction a₂ with
    | zero =>
      intro out; refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      exact congrArg some (cfg_ext' rfl rfl fun i ↦ by fin_cases i <;> rfl)
    | succ a₂ ih =>
      intro out
      rw [Nat.add_right_comm, show List.replicate (a₂ + 1) (Sum.inl () : Unit ⊕ δ) ++ out =
          List.replicate a₂ (.inl ()) ++ (.inl () :: out) by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]]
      refine ex_step ?_ (ih (.inl () :: out))
      exact congrArg some (cfg_ext' rfl rfl fun i ↦ by
        fin_cases i <;> simp [p, streamProg, streamCfg, TM2.stepAux, List.replicate_succ])
  have hfin : ∀ (a₂ : ℕ) (out : List (Unit ⊕ δ)), ∃ s ≤ a₂ + 1,
      (flip bind (TM2.step p))^[s]
        (some (streamCfg δ (some 5) (none, false) [] [] a₂ 0 out)) =
        some (streamCfg δ none (none, false) [] [] 0 0
          (List.replicate a₂ (.inl ()) ++ out)) := fun a₂ ↦ by
    induction a₂ with
    | zero =>
      intro out; refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      exact congrArg some (cfg_ext' rfl rfl fun i ↦ by fin_cases i <;> rfl)
    | succ a₂ ih =>
      intro out
      rw [Nat.add_right_comm, show List.replicate (a₂ + 1) (Sum.inl () : Unit ⊕ δ) ++ out =
          List.replicate a₂ (.inl ()) ++ (.inl () :: out) by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]]
      refine ex_step ?_ (ih (.inl () :: out))
      exact congrArg some (cfg_ext' rfl rfl fun i ↦ by
        fin_cases i <;> simp [p, streamProg, streamCfg, TM2.stepAux, List.replicate_succ])
  let Mbound (acc : ℕ) (out : List (Unit ⊕ δ)) (u₁ : List (Bool ⊕ δ)) : ℕ :=
    (revStreamStep acc out u₁).1 + (revStreamStep acc out u₁).2.length
  have hloop : ∀ (u₁ : List (Bool ⊕ δ)) (acc : ℕ) (out : List (Unit ⊕ δ)),
      let res := revStreamStep acc out u₁
      ∃ s ≤ u₁.length * (3 * Mbound acc out u₁ + 3) + 1,
        (flip bind (TM2.step p))^[s]
          (some (streamCfg δ (some 1) (none, false) [] u₁ acc 0 out)) =
          some (streamCfg δ (some 5) (none, false) [] [] res.1 0 res.2) := fun u₁ ↦ by
    induction u₁ with
    | nil =>
      intro acc out; simp only [revStreamStep, List.length_nil, Nat.zero_mul, Nat.zero_add]
      refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      exact congrArg some (cfg_ext' rfl rfl fun i ↦ by fin_cases i <;> rfl)
    | cons tok u₁ ih =>
      intro acc out
      have hacc_le : acc ≤ Mbound acc out (tok :: u₁) := by
        have h := acc_add_len_le_revStreamStep acc out (tok :: u₁)
        dsimp only [Mbound]; omega
      rcases tok with b | d
      · have h1 : TM2.step p (streamCfg δ (some 1) (none, false) [] (.inl b :: u₁) acc 0 out) =
            some (streamCfg δ (some 2) (some (.inl b), false) [] u₁ acc 0 out) :=
          congrArg some (cfg_ext' rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h2 := hdbl b u₁ acc 0 out; rw [Nat.add_zero] at h2
        have h3 := hback b u₁ 0 (2 * acc) out; rw [Nat.zero_add] at h3
        have h4 := ih (2 * acc + if b then 1 else 0) out
        rcases ex_step h1 (ex_trans h2 (ex_trans h3 h4)) with ⟨s, hs, hev⟩
        have hM_eq : Mbound (2 * acc + if b then 1 else 0) out u₁ =
            Mbound acc out (.inl b :: u₁) := rfl
        rw [hM_eq] at hs
        refine ⟨s, hs.trans ?_, hev⟩
        simp only [List.length_cons]
        have h1m : 1 + (acc + 1 + (2 * acc + 1)) ≤ 3 * Mbound acc out (.inl b :: u₁) + 3 := by
          omega
        nlinarith
      · have h1 : TM2.step p (streamCfg δ (some 1) (none, false) [] (.inr d :: u₁) acc 0 out) =
            some (streamCfg δ (some 4) (some (.inr d), false) [] u₁ acc 0 out) :=
          congrArg some (cfg_ext' rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h2 := hflush d u₁ acc out
        have h3 := ih 0 (.inr d :: (List.replicate acc (.inl ()) ++ out))
        rcases ex_step h1 (ex_trans h2 h3) with ⟨s, hs, hev⟩
        have hM_eq : Mbound 0 (.inr d :: (List.replicate acc (.inl ()) ++ out)) u₁ =
            Mbound acc out (.inr d :: u₁) := rfl
        rw [hM_eq] at hs
        refine ⟨s, hs.trans ?_, hev⟩
        simp only [List.length_cons]
        nlinarith
  have hr0 := hrev L []; rw [List.append_nil] at hr0
  have hl0 := hloop L.reverse 0 []
  dsimp only at hl0
  rw [revStreamStep_reverse L, List.length_reverse] at hl0
  have hM0 : Mbound 0 [] L.reverse = (streamBinToUnary L).length := by
    simp [Mbound, revStreamStep_reverse, streamBinToUnary_def]
  rw [hM0] at hl0
  have hf0 := hfin (streamBinToUnaryAux L).1 (streamBinToUnaryAux L).2
  rw [← streamBinToUnary_def] at hf0
  have ha_le : (streamBinToUnaryAux L).1 ≤ (streamBinToUnary L).length := by
    simp [streamBinToUnary_def]
  rcases ex_trans (ex_trans hr0 hl0) hf0 with ⟨s, hs, hev⟩
  have htot : s ≤ 4 * (L.length + (streamBinToUnary L).length + 1) ^ 2 := by
    refine hs.trans ?_; nlinarith
  let instΓ0 : Fintype (streamΓ δ 0) := inferInstanceAs (Fintype (Bool ⊕ δ))
  exact ⟨@mkOutputsInTime (Fin 5) _ _ 0 4 (streamΓ δ) instΓ0 (Fin 6) _ 0
    (Option (Bool ⊕ δ) × Bool) _ (none, false) p L (streamBinToUnary L)
    (4 * (L.length + (streamBinToUnary L).length + 1) ^ 2)
    (streamCfg δ (some 0) (none, false) L [] 0 0 [])
    (streamCfg δ none (none, false) [] [] 0 0 (streamBinToUnary L))
    ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> first | exact (hi rfl).elim | rfl⟩
    ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> first | exact (hi rfl).elim | rfl⟩
    ⟨s, htot, hev⟩⟩

end LowLevelTM2

/-- General pseudo-polynomial runtime transfer: if `f : α → β` factors as
`f x = solve (mid x)` where `streamBinToUnary (parse x) = eu (mid x)`, `parse` is computable in
polynomial time on `ea`, and `solve` is computable in polynomial time on `eu`, then there exists a
single `Turing.FinTM2` (`M : Turing.TM2ComputableAux αΓ βΓ`) and a polynomial `P : Polynomial ℕ`
halting on every input `ea x` with output `eb (f x)` in at most
`P.eval ((ea x).length + (eu (mid x)).length)` steps. -/
theorem exists_finTM2_outputsInPolyValue_of_streamBinToUnary
    {α γ β αΓ βΓ δ : Type} [Finite δ] {ea : α → List αΓ} {eu : γ → List (Unit ⊕ δ)}
    {eb : β → List βΓ} {parse : α → List (Bool ⊕ δ)} {mid : α → γ} {solve : γ → β} {f : α → β}
    (hparse : ComputableInPolyTime ea (id : List (Bool ⊕ δ) → List (Bool ⊕ δ)) parse)
    (hsolve : ComputableInPolyTime eu eb solve)
    (hmid : ∀ x, streamBinToUnary (parse x) = eu (mid x))
    (hf : ∀ x, f x = solve (mid x)) :
    ∃ (M : TM2ComputableAux αΓ βΓ) (P : Polynomial ℕ),
      ∀ x : α, Nonempty (TM2OutputsInTime M.tm
        ((ea x).map M.inputAlphabet.invFun)
        (some ((eb (f x)).map M.outputAlphabet.invFun))
        (P.eval ((ea x).length + (eu (mid x)).length))) := by
  let _ := Fintype.ofFinite δ
  rcases computableInPolyTime_iff.mp hparse with ⟨M₁⟩
  rcases computableInPolyTime_iff.mp hsolve with ⟨M₂⟩
  let Mstream := streamAux δ
  let M₁₂ := spliceAux M₁.toTM2ComputableAux Mstream
  let M := spliceAux M₁₂ M₂.toTM2ComputableAux
  let B₁ := M₁.outputBoundPoly
  let Bstream : Polynomial ℕ :=
    Polynomial.C 4 * (B₁ + Polynomial.X + Polynomial.C 1) ^ 2
  let P : Polynomial ℕ :=
    M₁.time + Polynomial.C 2 * B₁ + Polynomial.C 2 + Bstream +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + M₂.time
  refine ⟨M, P, fun x ↦ ?_⟩
  let w₁ := parse x
  let w₂ := eu (mid x)
  let N := (ea x).length + w₂.length
  have hw₁_le : w₁.length ≤ B₁.eval (ea x).length := M₁.length_output_le x
  have hB₁_mono : B₁.eval (ea x).length ≤ B₁.eval N := B₁.monotone_eval_nat (by omega)
  have hout₁ : TM2OutputsInTime M₁.tm ((ea x).map M₁.inputAlphabet.invFun)
      (some (w₁.map M₁.outputAlphabet.invFun)) (M₁.time.eval (ea x).length) := M₁.outputsFun x
  rcases streamAux_outputsInTime δ w₁ with ⟨houtS⟩
  have houtS' : TM2OutputsInTime Mstream.tm (w₁.map Mstream.inputAlphabet.invFun)
      (some (w₂.map Mstream.outputAlphabet.invFun))
      (4 * (w₁.length + w₂.length + 1) ^ 2) := by
    simpa [Mstream, streamAux, w₁, w₂, hmid x] using houtS
  rcases spliceAux_outputsInTime M₁.toTM2ComputableAux Mstream (ea x) w₁ w₂
    (M₁.time.eval (ea x).length) (4 * (w₁.length + w₂.length + 1) ^ 2) hout₁ houtS' with ⟨hout₁₂⟩
  have hout₂ : TM2OutputsInTime M₂.tm (w₂.map M₂.inputAlphabet.invFun)
      (some ((eb (f x)).map M₂.outputAlphabet.invFun)) (M₂.time.eval w₂.length) := by
    rw [hf x]; exact M₂.outputsFun (mid x)
  rcases spliceAux_outputsInTime M₁₂ M₂.toTM2ComputableAux (ea x) w₂ (eb (f x)) _
    (M₂.time.eval w₂.length) hout₁₂ hout₂ with ⟨houtAll⟩
  refine ⟨houtAll.mono ?_⟩
  have ht₁ : M₁.time.eval (ea x).length ≤ M₁.time.eval N := M₁.time.monotone_eval_nat (by omega)
  have ht₂ : M₂.time.eval w₂.length ≤ M₂.time.eval N := M₂.time.monotone_eval_nat (by omega)
  have hw₁_N : w₁.length ≤ B₁.eval N := hw₁_le.trans hB₁_mono
  have hsq : (w₁.length + w₂.length + 1) ^ 2 ≤ (B₁.eval N + N + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hbnd : M₁.time.eval (ea x).length + 2 * w₁.length + 2 +
      4 * (w₁.length + w₂.length + 1) ^ 2 + 2 * w₂.length + 2 + M₂.time.eval w₂.length ≤
      P.eval N := by
    simp only [P, Bstream, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    have h4 : 4 * (w₁.length + w₂.length + 1) ^ 2 ≤ 4 * (B₁.eval N + N + 1) ^ 2 :=
      Nat.mul_le_mul_left 4 hsq
    have h2 : 2 * w₁.length ≤ 2 * B₁.eval N := Nat.mul_le_mul_left 2 hw₁_N
    have hw2 : w₂.length ≤ N := by omega
    omega
  exact hbnd

/-- Any unary polynomial-time function `g : ℕ → β` can be computed on raw bit lists `bs : List Bool`
(`g (decodeBits bs)`) by a `Turing.FinTM2` in `≤ P.eval (decodeBits bs + bs.length)` steps. -/
theorem exists_tm2_outputsInPolyValue_of_decodeBits
    {β βΓ : Type} {eb : β → List βΓ} {g : ℕ → β}
    (hg : ComputableInPolyTime unaryUnit eb g) :
    ∃ (M : TM2ComputableAux Bool βΓ) (P : Polynomial ℕ),
      ∀ bs : List Bool, Nonempty (TM2OutputsInTime M.tm
        (bs.map M.inputAlphabet.invFun)
        (some ((eb (g (decodeBits bs))).map M.outputAlphabet.invFun))
        (P.eval (decodeBits bs + bs.length))) := by
  let eu : ℕ → List (Unit ⊕ Empty) := fun n ↦ (unaryUnit n).map Sum.inl
  have hparse : ComputableInPolyTime (id : List Bool → List Bool)
      (id : List (Bool ⊕ Empty) → List (Bool ⊕ Empty)) (List.map Sum.inl) :=
    computableInPolyTime_map Sum.inl
  have hlenU : ComputableInPolyTime eu unaryUnit id :=
    (computableInPolyTime_length eu).of_eq fun n ↦ by simp [eu]
  rcases exists_finTM2_outputsInPolyValue_of_streamBinToUnary hparse (hlenU.comp hg)
    (mid := decodeBits) (f := fun bs ↦ g (decodeBits bs))
    (fun bs ↦ streamBinToUnary_map_inl bs) (fun _ ↦ rfl) with ⟨M, P, hM⟩
  refine ⟨M, P, fun bs ↦ ?_⟩
  rcases hM bs with ⟨hout⟩
  exact ⟨hout.mono (P.monotone_eval_nat (by simp [eu]; omega))⟩

/-- Any unary polynomial-time function `g : ℕ → β` can be computed on `encodeBinaryNat n` by a
single `Turing.FinTM2` in time polynomial in `n` (`≤ P.eval n`). -/
theorem exists_tm2_outputsInPolyValue_unary_of_encodeBinaryNat
    {β βΓ : Type} {eb : β → List βΓ} {g : ℕ → β}
    (hg : ComputableInPolyTime unaryUnit eb g) :
    ∃ (M : TM2ComputableAux Bool βΓ) (P : Polynomial ℕ),
      ∀ n : ℕ, Nonempty (TM2OutputsInTime M.tm
        ((encodeBinaryNat n).map M.inputAlphabet.invFun)
        (some ((eb (g n)).map M.outputAlphabet.invFun))
        (P.eval n)) := by
  rcases exists_tm2_outputsInPolyValue_of_decodeBits hg with ⟨M, P, hM⟩
  refine ⟨M, P.comp (Polynomial.C 2 * Polynomial.X), fun n ↦ ?_⟩
  rcases hM (encodeBinaryNat n) with ⟨hout⟩
  rw [decodeBits_encodeBinaryNat] at hout
  refine ⟨hout.mono ?_⟩
  rw [Polynomial.eval_comp]
  exact P.monotone_eval_nat (by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have := length_encodeBinaryNat_le_self n; omega)

/-- Decodes pairs of consecutive Booleans in `List Bool` into `List (Bool ⊕ Bool)`:
`(true, b) ↦ .inl b` (bit token) and `(false, b) ↦ .inr b` (delimiter token). -/
def pairDecode : List Bool → List (Bool ⊕ Bool)
  | b₁ :: b₂ :: rest => (if b₁ then .inl b₂ else .inr b₂) :: pairDecode rest
  | _ => []

lemma pairDecode_def (L : List Bool) :
    pairDecode L =
      match L with
      | b₁ :: b₂ :: rest => (if b₁ then .inl b₂ else .inr b₂) :: pairDecode rest
      | _ => [] := by
  cases L with
  | nil => rfl
  | cons _ xs => cases xs <;> rfl

@[simp, grind =]
lemma pairDecode_nil : pairDecode [] = [] := by rfl

@[simp, grind =]
lemma pairDecode_singleton (b : Bool) : pairDecode [b] = [] := by rfl

@[simp, grind =]
lemma pairDecode_cons_cons (b₁ b₂ : Bool) (rest : List Bool) :
    pairDecode (b₁ :: b₂ :: rest) = (if b₁ then .inl b₂ else .inr b₂) :: pairDecode rest := by rfl

private abbrev pairDecΓ : Fin 3 → Type | 0 => Bool | 1 | 2 => Bool ⊕ Bool

private def pairDecProg : Fin 3 → TM2.Stmt pairDecΓ (Fin 3) (Option Bool × Option (Bool ⊕ Bool))
  | 0 => .pop 0 (fun _ o ↦ (o, none))
      (.branch (fun s ↦ s.1.isSome)
        (.pop 0 (fun s o₂ ↦
            match s.1, o₂ with
            | some b₁, some b₂ => (none, some (if b₁ then .inl b₂ else .inr b₂))
            | _, _ => (none, none))
          (.branch (fun s ↦ s.2.isSome)
            (.push 1 (fun s ↦ s.2.getD (.inl false))
              (.load (fun _ ↦ (none, none)) (.goto fun _ ↦ 0)))
            (.load (fun _ ↦ (none, none)) (.goto fun _ ↦ 1))))
        (.load (fun _ ↦ (none, none)) (.goto fun _ ↦ 1)))
  | 1 => .pop 1 (fun _ o ↦ (none, o))
      (.branch (fun s ↦ s.2.isSome)
        (.push 2 (fun s ↦ s.2.getD (.inl false))
          (.load (fun _ ↦ (none, none)) (.goto fun _ ↦ 1)))
        (.load (fun _ ↦ (none, none)) .halt))
  | 2 => .halt

/-- `pairDecode` is computable in polynomial (linear) time. -/
theorem computableInPolyTime_pairDecode :
    ComputableInPolyTime (id : List Bool → List Bool)
      (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool)) pairDecode := by
  refine computableInPolyTime_iff.mpr ⟨{
    tm := { K := Fin 3, k₀ := 0, k₁ := 2, Γ := pairDecΓ, Λ := Fin 3, main := 0,
            σ := Option Bool × Option (Bool ⊕ Bool), initialState := (none, none),
            m := pairDecProg }
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl (Bool ⊕ Bool)
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun L ↦ ?_ }⟩
  let cfg (l : Option (Fin 3)) (u₀ : List Bool) (u₁ u₂ : List (Bool ⊕ Bool)) :
      TM2.Cfg pairDecΓ (Fin 3) (Option Bool × Option (Bool ⊕ Bool)) :=
    ⟨l, (none, none), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩
  have hp0 : ∀ n (u : List Bool) (acc : List (Bool ⊕ Bool)), u.length ≤ n →
      ∃ s ≤ u.length + 1,
        (flip bind (TM2.step pairDecProg))^[s] (some (cfg (some 0) u acc [])) =
          some (cfg (some 1) [] ((pairDecode u).reverse ++ acc) []) := by
    intro n; induction n with
    | zero =>
      intro u acc hu
      obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      exact congrArg some (cfg_ext' rfl rfl fun i ↦ by fin_cases i <;> rfl)
    | succ n ih =>
      intro u acc hu
      rcases u with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
      · refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext' rfl rfl fun i ↦ by fin_cases i <;> rfl)
      · refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext' rfl rfl fun i ↦ by fin_cases i <;> rfl)
      · have hrec := ih rest ((if b₁ then .inl b₂ else .inr b₂) :: acc)
          (by simp at hu; omega)
        have hstep : TM2.step pairDecProg (cfg (some 0) (b₁ :: b₂ :: rest) acc []) =
            some (cfg (some 0) rest ((if b₁ then .inl b₂ else .inr b₂) :: acc) []) := by
          change some (TM2.stepAux (pairDecProg 0) (none, none) _) = _
          exact congrArg some (cfg_ext' rfl rfl fun i ↦ by
            fin_cases i <;> simp [pairDecProg, cfg, TM2.stepAux])
        rcases ex_step hstep hrec with ⟨s, hs, hev⟩
        simp only [pairDecode_cons_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        exact ⟨s, hs.trans (by simp), hev⟩
  have hp1 : ∀ (u acc : List (Bool ⊕ Bool)), ∃ s ≤ u.length + 1,
      (flip bind (TM2.step pairDecProg))^[s] (some (cfg (some 1) [] u acc)) =
        some (cfg none [] [] (u.reverse ++ acc)) := fun u ↦ by
    induction u with
    | nil =>
      intro acc; refine ex_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      exact congrArg some (cfg_ext' rfl rfl fun i ↦ by fin_cases i <;> rfl)
    | cons x xs ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      have hstep : TM2.step pairDecProg (cfg (some 1) [] (x :: xs) acc) =
          some (cfg (some 1) [] xs (x :: acc)) := by
        change some (TM2.stepAux (pairDecProg 1) (none, none) _) = _
        exact congrArg some (cfg_ext' rfl rfl fun i ↦ by
          fin_cases i <;> simp [pairDecProg, cfg, TM2.stepAux])
      exact ex_step hstep (ih (x :: acc))
  have hlen_pd : ∀ u : List Bool, (pairDecode u).length ≤ u.length := fun u ↦ by
    have haux : ∀ m (v : List Bool), v.length ≤ m → (pairDecode v).length ≤ v.length := by
      intro m; induction m with
      | zero =>
        intro v hv
        obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv)
        exact le_rfl
      | succ _ ih =>
        intro v hv; rcases v with _ | ⟨_, _ | ⟨_, r⟩⟩ <;> [simp; simp; skip]
        simp only [pairDecode_cons_cons, List.length_cons]
        have := ih r (by simp at hv; omega); omega
    exact haux u.length u le_rfl
  have ha := hp0 L.length L [] le_rfl; rw [List.append_nil] at ha
  have hb := hp1 (pairDecode L).reverse []; rw [List.reverse_reverse, List.append_nil,
    List.length_reverse] at hb
  have hex := ex_trans ha hb
  have hmi : List.map (Equiv.refl Bool).invFun L = L := List.map_id L
  have hmo : List.map (Equiv.refl (Bool ⊕ Bool)).invFun (pairDecode L) = pairDecode L :=
    List.map_id _
  dsimp only [id_eq]; rw [hmi, hmo]
  refine TM2OutputsInTime.mono
    (@mkOutputsInTime (Fin 3) _ _ 0 2 pairDecΓ inferInstance (Fin 3) _ 0
      (Option Bool × Option (Bool ⊕ Bool)) _ (none, none) pairDecProg
      (L : List (pairDecΓ 0)) (pairDecode L : List (pairDecΓ 2))
      (2 * L.length + 3) (cfg (some 0) L [] []) (cfg none [] [] (pairDecode L))
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> first | exact (hi rfl).elim | rfl⟩
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> first | exact (hi rfl).elim | rfl⟩
      ⟨hex.choose, hex.choose_spec.1.trans (by have := hlen_pd L; omega), hex.choose_spec.2⟩)
    (by simp)

/-- Canonical unary list encoding of `List ℕ` into `List Bool`, representing each `d ∈ ds` as
`List.replicate d true ++ [false]`. -/
def encodeUnaryNatList (ds : List ℕ) : List Bool :=
  ds.flatMap fun d ↦ List.replicate d true ++ [false]

lemma encodeUnaryNatList_def (ds : List ℕ) :
    encodeUnaryNatList ds = ds.flatMap fun d ↦ List.replicate d true ++ [false] := by rfl

@[simp, grind =]
lemma encodeUnaryNatList_nil : encodeUnaryNatList [] = [] := by rfl

@[simp, grind =]
lemma encodeUnaryNatList_cons (d : ℕ) (ds : List ℕ) :
    encodeUnaryNatList (d :: ds) = List.replicate d true ++ [false] ++ encodeUnaryNatList ds := by
  simp [encodeUnaryNatList_def, List.append_assoc]

@[simp, grind =]
lemma length_encodeUnaryNatList (ds : List ℕ) :
    (encodeUnaryNatList ds).length = ds.sum + ds.length := by
  induction ds with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

/-- `encodeUnaryNatList` is injective. -/
theorem encodeUnaryNatList_injective : Function.Injective encodeUnaryNatList := by
  have hhead : ∀ {a b : ℕ} {r₁ r₂ : List Bool},
      List.replicate a true ++ [false] ++ r₁ = List.replicate b true ++ [false] ++ r₂ →
        a = b ∧ r₁ = r₂ := by
    intro a; induction a with
    | zero =>
      intro b _ _ h; cases b with
      | zero => simpa using h
      | succ _ => simp [List.replicate_succ] at h
    | succ a ih =>
      intro b _ _ h; cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
        obtain ⟨hab, hr⟩ := ih h; exact ⟨congrArg Nat.succ hab, hr⟩
  intro ds₁ ds₂ h
  induction ds₁ generalizing ds₂ with
  | nil =>
    cases ds₂ with
    | nil => rfl
    | cons _ _ => have := congrArg List.length h; simp at this
  | cons d₁ ds₁ ih =>
    cases ds₂ with
    | nil => have := congrArg List.length h; simp at this
    | cons d₂ ds₂ =>
      rw [encodeUnaryNatList_cons, encodeUnaryNatList_cons] at h
      obtain ⟨hd, hr⟩ := hhead h; rw [hd, ih hr]

/-- The binary list encoding length `(encodeBinaryNatList ds).length` is at most
`2 * (ds.sum + ds.length)`. -/
theorem length_encodeBinaryNatList_le_two_mul_sum_add_length (ds : List ℕ) :
    (encodeBinaryNatList ds).length ≤ 2 * (ds.sum + ds.length) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  induction ds with
  | nil => simp
  | cons d _ ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    have hd := length_encodeBinaryNat_le_self d
    simp only [List.length_cons, List.length_nil, List.sum_cons] at *
    omega

private lemma pairDecode_encodeBinaryNatList (ds : List ℕ) :
    streamBinToUnary (pairDecode (encodeBinaryNatList ds)) =
      ds.flatMap fun d ↦ (unaryUnit d).map Sum.inl ++ [.inr false] := by
  have hchunk : ∀ (bs r : List Bool),
      pairDecode (bs.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r) =
        bs.map Sum.inl ++ .inr false :: pairDecode r := fun bs r ↦ by
    induction bs with
    | nil => simp
    | cons _ _ ih => simpa [List.append_assoc] using ih
  induction ds with
  | nil => simp
  | cons d _ ih =>
    rw [encodeBinaryNatList_cons, hchunk, streamBinToUnary_append_inr,
      streamBinToUnary_encodeBinaryNat, ih]
    simp [List.append_assoc]

/-- Any function `g : List ℕ → β` computable in polynomial time on `encodeUnaryNatList` can be
computed on `encodeBinaryNatList ds` by a single `Turing.FinTM2` in `≤ P.eval (ds.sum + ds.length)`
steps (pseudo-polynomial time in $\mathrm{size}_1$). -/
theorem exists_tm2_outputsInPolyValue_unary_of_encodeBinaryNatList
    {β βΓ : Type} {eb : β → List βΓ} {g : List ℕ → β}
    (hg : ComputableInPolyTime encodeUnaryNatList eb g) :
    ∃ (M : TM2ComputableAux Bool βΓ) (P : Polynomial ℕ),
      ∀ ds : List ℕ, Nonempty (TM2OutputsInTime M.tm
        ((encodeBinaryNatList ds).map M.inputAlphabet.invFun)
        (some ((eb (g ds)).map M.outputAlphabet.invFun))
        (P.eval (ds.sum + ds.length))) := by
  let eu : List ℕ → List (Unit ⊕ Bool) :=
    fun ds ↦ ds.flatMap fun d ↦ (unaryUnit d).map Sum.inl ++ [.inr false]
  have hparse : ComputableInPolyTime encodeBinaryNatList
      (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))
      (fun ds ↦ pairDecode (encodeBinaryNatList ds)) :=
    ((computableInPolyTime_id (id : List Bool → List Bool)).reencode
      (ea := encodeBinaryNatList) (f := encodeBinaryNatList) (fun _ ↦ rfl)).comp
      computableInPolyTime_pairDecode
  have htoBool : ComputableInPolyTime eu encodeUnaryNatList id := by
    refine (computableInPolyTime_map (fun | .inl () => true | .inr _ => false)).reencode fun ds ↦ ?_
    dsimp only [id_eq, eu]
    induction ds with
    | nil => rfl
    | cons d _ ih =>
      simp [encodeUnaryNatList_cons, unaryUnit_def, List.map_append, List.append_assoc, ih]
  rcases exists_finTM2_outputsInPolyValue_of_streamBinToUnary hparse (htoBool.comp hg)
    (mid := id) (f := g) pairDecode_encodeBinaryNatList (fun _ ↦ rfl) with ⟨M, P, hM⟩
  refine ⟨M, P.comp (Polynomial.C 3 * Polynomial.X), fun ds ↦ ?_⟩
  rcases hM ds with ⟨hout⟩
  refine ⟨hout.mono ?_⟩
  rw [Polynomial.eval_comp]
  refine P.monotone_eval_nat ?_
  have heu_len : (eu ds).length = ds.sum + ds.length := by
    have hlen_fn : ∀ l : List ℕ, (eu l).length = l.sum + l.length := by
      intro l; induction l with
      | nil => simp [eu]
      | cons _ tl ih =>
        change (List.map Sum.inl (unaryUnit _) ++ [Sum.inr false] ++ eu tl).length = _
        rw [List.length_append, List.length_append, ih]
        simp; omega
    exact hlen_fn ds
  have hbin_len := length_encodeBinaryNatList_le_two_mul_sum_add_length ds
  simp only [id_eq, heu_len, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

end Papers.arxiv_2503_09983
