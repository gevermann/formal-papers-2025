module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brani Vidakovic, "Adjusted Kolmogorov
   Complexity of Binary Words with Empirical Entropy Normalization", arXiv:2512.21193 (v1),
   (https://arxiv.org/abs/2512.21193v1). Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import PaperLib.InformationTheory.Entropy.BinomialTypes
public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Adjusted Kolmogorov Complexity: Core Definitions and Basic API

Core definitions and foundational API for Vidakovic (*Adjusted Kolmogorov Complexity of Binary
Words with Empirical Entropy Normalization*, `arXiv:2512.21193v1`), proved under standard Lean
axioms:

- **Word–integer bijection**: `wordToNat`, `natToWord`, and `wordToNatEquiv : List Bool ≃ ℕ`
  identifying finite binary words with nonnegative integers.
- **Weights and empirical distributions**: word weight `wordWeight`, empirical proportion
  `empProp`, complement `empCompProp`, empirical distribution `empDist : PMF Bool`, empirical
  coordinate random variable `empRV`, base-2 empirical entropy `empEntropy` (defined via
  `InformationTheory.shannonEntropyRVReal` and `PMF.uniformFintype` and proved equal to
  `InformationTheory.binEntropyBase2 (empProp x)`), and prefix wrappers `prefixWeight`,
  `prefixProp`, `prefixEntropy`.
- **Shells, adjusted complexity, and deficiencies**: fixed-weight shells `shellFinset`, adjusted
  complexities `adjustedComplexity`, `adjustedComplexityPlain`, normalized ratios
  `normalizedRatio`, `normalizedRatioPlain`, shell and entropy deficiencies `shellDeficiency`,
  `shellDeficiencyPlain`, `entropyDeficiency`, atypical shells `atypicalShell`,
  `atypicalShellPlain`, and the Cantor-space deficiency event `deficiencyEvent` with its finite
  word-cylinder decomposition and measurability.
-/

public section

namespace Papers.arxiv_2512_21193

open Computability InformationTheory MeasureTheory
open PaperLib PaperLib.InformationTheory
open scoped BigOperators ENNReal

section WordNatBijection

/-- Standard length-lexicographic bijection mapping a binary word `x` to
$2^{\ell(x)} - 1 + \sum_{i=0}^{\ell(x)-1} x_i 2^{\ell(x)-1-i}$. -/
def wordToNat (x : List Bool) : ℕ :=
  2 ^ x.length - 1 + ∑ i : Fin x.length, if x[i] then 2 ^ (x.length - 1 - i.1) else 0

/-- Definitional characterization of `wordToNat`. -/
lemma wordToNat_def (x : List Bool) :
    wordToNat x =
      2 ^ x.length - 1 + ∑ i : Fin x.length, if x[i] then 2 ^ (x.length - 1 - i.1) else 0 := by
  rfl

/-- `wordToNat` maps the empty word `[]` to `0`. -/
@[simp]
lemma wordToNat_nil : wordToNat [] = 0 := by simp [wordToNat_def]

/-- Appending one bit `b` to `x` satisfies `wordToNat (x ++ [b]) = 2 * wordToNat x + b + 1`. -/
@[simp]
theorem wordToNat_append_singleton (x : List Bool) (b : Bool) :
    wordToNat (x ++ [b]) = 2 * wordToNat x + (if b then 1 else 0) + 1 := by
  rw [wordToNat_def, wordToNat_def]
  have hlen : (x ++ [b]).length = x.length + 1 := by simp
  have hsum_cast :
      (∑ i : Fin (x ++ [b]).length,
        if (x ++ [b])[i] then 2 ^ ((x ++ [b]).length - 1 - i.1) else 0) =
      ∑ i : Fin (x.length + 1),
        if (x ++ [b])[i.1]'(lt_of_lt_of_eq i.isLt hlen.symm) then
          2 ^ (x.length - i.1) else 0 := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
    simp [hlen]
  rw [hsum_cast, Fin.sum_univ_castSucc]
  have hsum :
      (∑ i : Fin x.length,
        if (x ++ [b])[i.castSucc.1]'(lt_of_lt_of_eq i.castSucc.isLt hlen.symm) then
          2 ^ (x.length - i.castSucc.1) else 0) =
      2 * ∑ i : Fin x.length, if x[i] then 2 ^ (x.length - 1 - i.1) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < x.length := i.isLt
    have hget : (x ++ [b])[i.1]'(lt_of_lt_of_eq i.castSucc.isLt hlen.symm) = x[i] :=
      List.getElem_append_left hi
    change (if (x ++ [b])[i.1]'(lt_of_lt_of_eq i.castSucc.isLt hlen.symm) then
        2 ^ (x.length - i.1) else 0) =
      2 * if x[i] then 2 ^ (x.length - 1 - i.1) else 0
    rw [hget]
    cases x[i]
    · simp
    · have hexp : x.length - i.1 = (x.length - 1 - i.1) + 1 := by omega
      simp [hexp, pow_succ']
  have hlast :
      (if (x ++ [b])[(Fin.last x.length).1]'(lt_of_lt_of_eq (Fin.last x.length).isLt hlen.symm)
        then 2 ^ (x.length - (Fin.last x.length).1) else 0) = if b then 1 else 0 := by
    have hget : (x ++ [b])[x.length]'(by simp) = b := by simp
    simp only [Fin.val_last, Nat.sub_self, pow_zero]
    rw [hget]
  have hpow : 2 ^ (x ++ [b]).length - 1 = 2 * (2 ^ x.length - 1) + 1 := by
    have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
    rw [hlen, pow_succ']
    omega
  rw [hsum, hlast, hpow]
  omega

/-- Inverse of `wordToNat`, recursively decoding `0 ↦ []` and
`n + 1 ↦ natToWord (n / 2) ++ [decide (n % 2 = 1)]`. -/
def natToWord : ℕ → List Bool
  | 0 => []
  | n + 1 => natToWord (n / 2) ++ [decide (n % 2 = 1)]
termination_by n => n

/-- `natToWord 0` is the empty word `[]`. -/
@[simp]
lemma natToWord_zero : natToWord 0 = [] := by simp [natToWord]

/-- Recursive step for `natToWord (n + 1)`. -/
lemma natToWord_succ (n : ℕ) :
    natToWord (n + 1) = natToWord (n / 2) ++ [decide (n % 2 = 1)] := by
  rw [natToWord]

/-- `wordToNat` is a left inverse to `natToWord`. -/
@[simp]
theorem wordToNat_natToWord (n : ℕ) : wordToNat (natToWord n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [natToWord_succ, wordToNat_append_singleton, ih (m / 2) (by omega)]
      by_cases hm : m % 2 = 1 <;> simp [hm] <;> omega

/-- `natToWord` is a left inverse to `wordToNat`. -/
@[simp]
theorem natToWord_wordToNat (x : List Bool) : natToWord (wordToNat x) = x := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x b ih =>
    rw [wordToNat_append_singleton, natToWord_succ]
    have hdiv : (2 * wordToNat x + (if b then 1 else 0)) / 2 = wordToNat x := by
      cases b
      · simp
      · simp; omega
    have hmod : decide ((2 * wordToNat x + (if b then 1 else 0)) % 2 = 1) = b := by
      cases b <;> simp
    rw [hdiv, hmod, ih]

/-- Equivalence between finite binary words `List Bool` and natural numbers `ℕ`. -/
def wordToNatEquiv : List Bool ≃ ℕ where
  toFun := wordToNat
  invFun := natToWord
  left_inv := natToWord_wordToNat
  right_inv := wordToNat_natToWord

/-- Forward application of `wordToNatEquiv` is `wordToNat`. -/
@[simp]
lemma wordToNatEquiv_apply (x : List Bool) : wordToNatEquiv x = wordToNat x := by rfl

/-- Inverse application of `wordToNatEquiv` is `natToWord`. -/
@[simp]
lemma wordToNatEquiv_symm_apply (n : ℕ) : wordToNatEquiv.symm n = natToWord n := by rfl

end WordNatBijection

section WeightsAndEmpiricalEntropy

/-- Hamming weight `w(x)` of a finite binary word `x`, i.e., its number of `true` bits. -/
def wordWeight (x : List Bool) : ℕ := x.count true

/-- Definitional characterization of `wordWeight`. -/
lemma wordWeight_def (x : List Bool) : wordWeight x = x.count true := by rfl

/-- The weight of the empty word is `0`. -/
@[simp]
lemma wordWeight_nil : wordWeight [] = 0 := by simp [wordWeight_def]

/-- Weight of a cons word `b :: x`. -/
@[simp]
lemma wordWeight_cons (b : Bool) (x : List Bool) :
    wordWeight (b :: x) = wordWeight x + (if b then 1 else 0) := by
  rw [wordWeight_def, wordWeight_def, List.count_cons]
  cases b <;> simp

/-- Weight is additive under list concatenation. -/
@[simp]
lemma wordWeight_append (x y : List Bool) :
    wordWeight (x ++ y) = wordWeight x + wordWeight y := by
  simp [wordWeight_def, List.count_append]

/-- The weight of a binary word never exceeds its length. -/
lemma wordWeight_le_length (x : List Bool) : wordWeight x ≤ x.length := by
  rw [wordWeight_def]
  exact List.count_le_length

/-- The number of `false` bits in `x` equals `x.length - wordWeight x`. -/
lemma wordWeight_complement (x : List Bool) : x.count false = x.length - wordWeight x := by
  induction x with
  | nil => simp
  | cons b xs ih =>
    have hle := wordWeight_le_length xs
    cases b
    · simp [ih]; omega
    · simp [ih]

/-- `wordWeight` is primitive recursive on `List Bool`. -/
theorem primrec_wordWeight : Primrec wordWeight := by
  have hstep :
      Primrec₂ (fun (_ : List Bool) (p : Bool × List Bool × ℕ) ↦
        p.2.2 + if p.1 then 1 else 0) :=
    Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0))
  have hrec : Primrec (fun x : List Bool ↦
      @List.rec Bool (fun _ ↦ ℕ) 0 (fun b _ n ↦ n + if b then 1 else 0) x) :=
    Primrec.list_rec Primrec.id (Primrec.const 0) hstep
  refine hrec.of_eq fun x ↦ ?_
  induction x with
  | nil => simp
  | cons b xs ih => simp [ih]

/-- `wordWeight` is computable on `List Bool`. -/
theorem computable_wordWeight : Computable wordWeight := primrec_wordWeight.to_comp

/-- Empirical proportion `p(x) = w(x) / ℓ(x)` of `true` bits in `x` (totalized to `0` at `[]`). -/
noncomputable def empProp (x : List Bool) : ℝ := (wordWeight x : ℝ) / x.length

/-- Definitional characterization of `empProp`. -/
lemma empProp_def (x : List Bool) : empProp x = (wordWeight x : ℝ) / x.length := by rfl

/-- Empirical proportion at the empty word is `0`. -/
@[simp]
lemma empProp_nil : empProp [] = 0 := by simp [empProp_def]

/-- Empirical proportion is nonnegative. -/
lemma empProp_nonneg (x : List Bool) : 0 ≤ empProp x := by
  rw [empProp_def]
  positivity

/-- Empirical proportion is at most `1`. -/
lemma empProp_le_one (x : List Bool) : empProp x ≤ 1 := by
  rw [empProp_def]
  by_cases hx : x.length = 0
  · simp [hx]
  · have hpos : (0 : ℝ) < x.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
    exact (div_le_one hpos).mpr (Nat.cast_le.mpr (wordWeight_le_length x))

/-- `0 < empProp x` holds if and only if `0 < wordWeight x`. -/
lemma empProp_pos_iff (x : List Bool) : 0 < empProp x ↔ 0 < wordWeight x := by
  rw [empProp_def]
  by_cases hx : x.length = 0
  · have hw : wordWeight x = 0 := Nat.eq_zero_of_le_zero (hx ▸ wordWeight_le_length x)
    simp [hx, hw]
  · have hpos : (0 : ℝ) < x.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
    rw [div_pos_iff_of_pos_right hpos, Nat.cast_pos]

/-- For a nonempty word `x`, `empProp x < 1` holds iff `wordWeight x < x.length`. -/
lemma empProp_lt_one_iff {x : List Bool} (hx : x ≠ []) :
    empProp x < 1 ↔ wordWeight x < x.length := by
  rw [empProp_def]
  have hpos : (0 : ℝ) < x.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hx)
  rw [div_lt_one hpos, Nat.cast_lt]

/-- `0 < empProp x ∧ empProp x < 1` holds iff `0 < wordWeight x ∧ wordWeight x < x.length`. -/
lemma empProp_pos_and_lt_one_iff (x : List Bool) :
    (0 < empProp x ∧ empProp x < 1) ↔ 0 < wordWeight x ∧ wordWeight x < x.length := by
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have hw : 0 < wordWeight x := (empProp_pos_iff x).mp h0
    have hx : x ≠ [] := List.ne_nil_of_length_pos (lt_of_lt_of_le hw (wordWeight_le_length x))
    exact ⟨hw, (empProp_lt_one_iff hx).mp h1⟩
  · have hx : x ≠ [] := List.ne_nil_of_length_pos (lt_of_lt_of_le h0 (wordWeight_le_length x))
    exact ⟨(empProp_pos_iff x).mpr h0, (empProp_lt_one_iff hx).mpr h1⟩

/-- Empirical complement proportion `q(x) = 1 - p(x)`. -/
noncomputable def empCompProp (x : List Bool) : ℝ := 1 - empProp x

/-- Definitional characterization of `empCompProp`. -/
lemma empCompProp_def (x : List Bool) : empCompProp x = 1 - empProp x := by rfl

/-- Complement proportion at the empty word is `1`. -/
@[simp]
lemma empCompProp_nil : empCompProp [] = 1 := by simp [empCompProp_def]

/-- Complement proportion is nonnegative. -/
lemma empCompProp_nonneg (x : List Bool) : 0 ≤ empCompProp x :=
  sub_nonneg.mpr (empProp_le_one x)

/-- Complement proportion is at most `1`. -/
lemma empCompProp_le_one (x : List Bool) : empCompProp x ≤ 1 :=
  sub_le_self 1 (empProp_nonneg x)

/-- `empProp x + empCompProp x = 1`. -/
lemma empProp_add_empCompProp (x : List Bool) : empProp x + empCompProp x = 1 := by
  rw [empCompProp_def]; ring

/-- For a nonempty word `x`, `empCompProp x = (x.count false : ℝ) / x.length`. -/
lemma empCompProp_eq_count_false_div {x : List Bool} (hx : x ≠ []) :
    empCompProp x = (x.count false : ℝ) / x.length := by
  have hne : (x.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hx).ne'
  rw [empCompProp_def, empProp_def, wordWeight_complement,
    Nat.cast_sub (wordWeight_le_length x), sub_div, div_self hne]

/-- Empirical distribution `ν_{ℓ(x)} = (p(x), 1 - p(x))` on `Bool` (`PMF.pure false` at `[]`). -/
noncomputable def empDist (x : List Bool) : PMF Bool :=
  if x = [] then PMF.pure false
  else
    PMF.ofFintype
      (fun b : Bool ↦ if b then ENNReal.ofReal (empProp x) else ENNReal.ofReal (empCompProp x))
      (by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (empProp_nonneg x) (empCompProp_nonneg x),
          empProp_add_empCompProp, ENNReal.ofReal_one])

/-- Definitional characterization of `empDist` for nonempty words `x`. -/
lemma empDist_of_ne_nil {x : List Bool} (hx : x ≠ []) :
    empDist x =
      PMF.ofFintype
        (fun b : Bool ↦ if b then ENNReal.ofReal (empProp x) else ENNReal.ofReal (empCompProp x))
        (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add (empProp_nonneg x) (empCompProp_nonneg x),
            empProp_add_empCompProp, ENNReal.ofReal_one]) := by
  rw [empDist]
  simp [hx]

/-- `empDist` at the empty word is `PMF.pure false`. -/
@[simp]
lemma empDist_nil : empDist [] = PMF.pure false := by
  rw [empDist]
  simp

/-- Probability assigned to `true` by `empDist x`. -/
@[simp]
lemma empDist_apply_true (x : List Bool) : empDist x true = ENNReal.ofReal (empProp x) := by
  by_cases hx : x = []
  · subst hx; simp
  · rw [empDist_of_ne_nil hx]; simp

/-- Probability assigned to `false` by `empDist x`. -/
@[simp]
lemma empDist_apply_false (x : List Bool) :
    empDist x false = ENNReal.ofReal (empCompProp x) := by
  by_cases hx : x = []
  · subst hx; simp
  · rw [empDist_of_ne_nil hx]; simp

/-- Empirical coordinate random variable on `Fin x.length` returning bit `x[i]`. -/
def empRV (x : List Bool) (i : Fin x.length) : Bool := x[i]

/-- Definitional characterization of `empRV`. -/
lemma empRV_def (x : List Bool) (i : Fin x.length) : empRV x i = x[i] := by rfl

/-- Evaluation of `empRV x` at index `i`. -/
@[simp]
lemma empRV_apply (x : List Bool) (i : Fin x.length) : empRV x i = x[i] := by rfl

private lemma card_filter_getElem_eq (x : List Bool) (b : Bool) :
    (Finset.univ.filter fun i : Fin x.length ↦ x[i] = b).card = x.count b := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    have hsplit :
        (Finset.univ.filter fun i : Fin (a :: xs).length ↦ (a :: xs)[i] = b).card =
          (if a = b then 1 else 0) +
            (Finset.univ.filter fun i : Fin xs.length ↦ xs[i] = b).card := by
      rw [Finset.card_filter, Finset.card_filter]
      change (∑ i : Fin (xs.length + 1), if (a :: xs)[i] = b then 1 else 0) =
        (if a = b then 1 else 0) + ∑ i : Fin xs.length, if xs[i] = b then 1 else 0
      rw [Fin.sum_univ_succ]
      by_cases hab : a = b <;> simp [hab]
    rw [hsplit, ih, List.count_cons]
    by_cases hab : a = b <;> simp [hab, Nat.add_comm]

private lemma map_empRV_uniformFintype_real (x : List Bool) [Nonempty (Fin x.length)] (b : Bool) :
    ((PMF.uniformFintype (Fin x.length)).toMeasure.map (empRV x)).real {b} =
      (x.count b : ℝ) / x.length := by
  have hmeas : Measurable (empRV x) := Measurable.of_discrete
  rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton b),
    (PMF.uniformFintype (Fin x.length)).toMeasure_apply
      ((measurableSet_singleton b).preimage hmeas),
    tsum_fintype]
  have hsum : (∑ i : Fin x.length,
      (empRV x ⁻¹' ({b} : Set Bool)).indicator (PMF.uniformFintype (Fin x.length)) i) =
      ((x.count b : ℝ≥0∞) * (Fintype.card (Fin x.length) : ℝ≥0∞)⁻¹) := by
    have hind : ∀ i : Fin x.length,
        (empRV x ⁻¹' ({b} : Set Bool)).indicator (PMF.uniformFintype (Fin x.length)) i =
          if x[i] = b then (Fintype.card (Fin x.length) : ℝ≥0∞)⁻¹ else 0 := fun i ↦ by
      by_cases hi : x[i] = b <;> simp [Set.indicator, hi]
    simp_rw [hind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_getElem_eq]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_fin, div_eq_mul_inv]

/-- Base-2 empirical entropy `H(ν_{ℓ(x)})` of a binary word `x`, defined via
`InformationTheory.shannonEntropyRVReal` on `PMF.uniformFintype (Fin x.length)` (and `0` at
`[]`). -/
noncomputable def empEntropy (x : List Bool) : ℝ :=
  if h : x.length = 0 then 0
  else
    have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
    shannonEntropyRVReal (empRV x) (PMF.uniformFintype (Fin x.length)).toMeasure / Real.log 2

/-- Definitional characterization of `empEntropy`. -/
lemma empEntropy_def (x : List Bool) :
    empEntropy x =
      if h : x.length = 0 then 0
      else
        have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
        shannonEntropyRVReal (empRV x)
          (PMF.uniformFintype (Fin x.length)).toMeasure / Real.log 2 := by
  rfl

/-- Empirical entropy at the empty word is `0`. -/
@[simp]
lemma empEntropy_nil : empEntropy [] = 0 := by simp [empEntropy_def]

/-- On any nonempty word, `empEntropy x` equals
`shannonEntropyRVReal (empRV x) (PMF.uniformFintype (Fin x.length)).toMeasure / Real.log 2`. -/
lemma empEntropy_of_nonempty (x : List Bool) [h : Nonempty (Fin x.length)] :
    empEntropy x =
      shannonEntropyRVReal (empRV x)
        (PMF.uniformFintype (Fin x.length)).toMeasure / Real.log 2 := by
  have hne : x.length ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos h.some)
  rw [empEntropy_def]
  split_ifs with h0
  · exact absurd h0 hne
  · rfl

/-- For every binary word `x`, `empEntropy x = InformationTheory.binEntropyBase2 (empProp x)`. -/
theorem empEntropy_eq_binEntropyBase2 (x : List Bool) :
    empEntropy x = InformationTheory.binEntropyBase2 (empProp x) := by
  by_cases hx : x = []
  · subst hx; simp
  · have hpos : 0 < x.length := List.length_pos_of_ne_nil hx
    have _ : Nonempty (Fin x.length) := Fin.pos_iff_nonempty.mp hpos
    rw [empEntropy_of_nonempty, shannonEntropyRVReal_def, shannonEntropyReal_def,
      Fintype.sum_bool, map_empRV_uniformFintype_real x true,
      map_empRV_uniformFintype_real x false, ← wordWeight_def, ← empProp_def,
      ← empCompProp_eq_count_false_div hx, empCompProp_def,
      ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, binEntropyBase2_def]

/-- Empirical entropy is nonnegative for every binary word. -/
lemma empEntropy_nonneg (x : List Bool) : 0 ≤ empEntropy x := by
  rw [empEntropy_eq_binEntropyBase2]
  exact binEntropyBase2_nonneg (empProp_nonneg x) (empProp_le_one x)

/-- Empirical entropy is at most `1` bit per symbol for every binary word. -/
lemma empEntropy_le_one (x : List Bool) : empEntropy x ≤ 1 := by
  rw [empEntropy_eq_binEntropyBase2]
  exact binEntropyBase2_le_one (empProp x)

/-- Empirical entropy is strictly positive iff `x` contains both `true` and `false` bits. -/
theorem empEntropy_pos_iff (x : List Bool) :
    0 < empEntropy x ↔ 0 < wordWeight x ∧ wordWeight x < x.length := by
  rw [empEntropy_eq_binEntropyBase2, ← empProp_pos_and_lt_one_iff]
  refine ⟨fun hpos ↦ ?_, fun ⟨h0, h1⟩ ↦ binEntropyBase2_pos h0 h1⟩
  have hne : binEntropyBase2 (empProp x) ≠ 0 := hpos.ne'
  rw [binEntropyBase2_def, div_ne_zero_iff] at hne
  have hbin : Real.binEntropy (empProp x) ≠ 0 := hne.1
  rw [ne_eq, Real.binEntropy_eq_zero, not_or] at hbin
  exact ⟨lt_of_le_of_ne (empProp_nonneg x) (Ne.symm hbin.1),
    lt_of_le_of_ne (empProp_le_one x) hbin.2⟩

/-- Empirical entropy vanishes iff `x` is constant
(`wordWeight x = 0 ∨ wordWeight x = x.length`). -/
theorem empEntropy_eq_zero_iff (x : List Bool) :
    empEntropy x = 0 ↔ wordWeight x = 0 ∨ wordWeight x = x.length := by
  have hnn : 0 ≤ empEntropy x := empEntropy_nonneg x
  have hle : wordWeight x ≤ x.length := wordWeight_le_length x
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < wordWeight x ∧ wordWeight x < x.length := by omega
    exact ((empEntropy_pos_iff x).mpr hpos).ne' h
  · intro h
    have hnot : ¬(0 < wordWeight x ∧ wordWeight x < x.length) := by omega
    have hle0 : empEntropy x ≤ 0 := not_lt.mp ((empEntropy_pos_iff x).not.mpr hnot)
    exact le_antisymm hle0 hnn

/-- Base-2 logarithmic expansion of `empEntropy`. -/
theorem empEntropy_eq_logb (x : List Bool) :
    empEntropy x =
      -empProp x * Real.logb 2 (empProp x) - empCompProp x * Real.logb 2 (empCompProp x) := by
  rw [empEntropy_eq_binEntropyBase2, binEntropyBase2_eq_logb, empCompProp_def]

/-- `empEntropy x` matches `pmfShannonEntropyReal (empDist x) / Real.log 2`. -/
theorem empEntropy_eq_pmfShannonEntropyReal (x : List Bool) :
    empEntropy x = pmfShannonEntropyReal (empDist x) / Real.log 2 := by
  rw [empEntropy_eq_binEntropyBase2, binEntropyBase2_def, pmfShannonEntropyReal_def,
    Fintype.sum_bool, empDist_apply_true, empDist_apply_false,
    ENNReal.toReal_ofReal (empProp_nonneg x), ENNReal.toReal_ofReal (empCompProp_nonneg x),
    empCompProp_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Weight `w(ω^m)` of the length-`m` prefix of an infinite sequence `ω`. -/
def prefixWeight (ω : ℕ → Bool) (m : ℕ) : ℕ := wordWeight (prefixWord ω m)

/-- Definitional characterization of `prefixWeight`. -/
lemma prefixWeight_def : prefixWeight = fun ω m ↦ wordWeight (prefixWord ω m) := by rfl

/-- Evaluation of `prefixWeight`. -/
@[simp]
lemma prefixWeight_apply (ω : ℕ → Bool) (m : ℕ) :
    prefixWeight ω m = wordWeight (prefixWord ω m) := by rfl

/-- Prefix weight at length `0` is `0`. -/
lemma prefixWeight_zero (ω : ℕ → Bool) : prefixWeight ω 0 = 0 := by simp

/-- Prefix weight at `m + 1` adds `1` iff `ω m = true`. -/
lemma prefixWeight_succ (ω : ℕ → Bool) (m : ℕ) :
    prefixWeight ω (m + 1) = prefixWeight ω m + (if ω m then 1 else 0) := by
  rw [prefixWeight_apply, prefixWeight_apply, prefixWord_succ, wordWeight_append,
    wordWeight_cons, wordWeight_nil, Nat.zero_add]

/-- Prefix weight at length `m` is at most `m`. -/
lemma prefixWeight_le (ω : ℕ → Bool) (m : ℕ) : prefixWeight ω m ≤ m := by
  simpa using wordWeight_le_length (prefixWord ω m)

/-- Empirical proportion `p_m(ω) = w(ω^m) / m` of the length-`m` prefix of `ω`. -/
noncomputable def prefixProp (ω : ℕ → Bool) (m : ℕ) : ℝ := empProp (prefixWord ω m)

/-- Definitional characterization of `prefixProp`. -/
lemma prefixProp_def : prefixProp = fun ω m ↦ empProp (prefixWord ω m) := by rfl

/-- Evaluation of `prefixProp`. -/
@[simp] lemma prefixProp_apply (ω : ℕ → Bool) (m : ℕ) :
    prefixProp ω m = empProp (prefixWord ω m) := by rfl

/-- Prefix empirical proportion at length `0` is `0`. -/
lemma prefixProp_zero (ω : ℕ → Bool) : prefixProp ω 0 = 0 := by simp

/-- Empirical entropy `H(ν_m(ω))` of the length-`m` prefix of `ω`. -/
noncomputable def prefixEntropy (ω : ℕ → Bool) (m : ℕ) : ℝ := empEntropy (prefixWord ω m)

/-- Definitional characterization of `prefixEntropy`. -/
lemma prefixEntropy_def : prefixEntropy = fun ω m ↦ empEntropy (prefixWord ω m) := by rfl

/-- Evaluation of `prefixEntropy`. -/
@[simp] lemma prefixEntropy_apply (ω : ℕ → Bool) (m : ℕ) :
    prefixEntropy ω m = empEntropy (prefixWord ω m) := by rfl

/-- Prefix empirical entropy at length `0` is `0`. -/
lemma prefixEntropy_zero (ω : ℕ → Bool) : prefixEntropy ω 0 = 0 := by simp

/-- Prefix empirical entropy equals `InformationTheory.binEntropyBase2 (prefixProp ω m)`. -/
lemma prefixEntropy_eq_binEntropyBase2 (ω : ℕ → Bool) (m : ℕ) :
    prefixEntropy ω m = InformationTheory.binEntropyBase2 (prefixProp ω m) :=
  empEntropy_eq_binEntropyBase2 (prefixWord ω m)

end WeightsAndEmpiricalEntropy

section ShellsAdjustedComplexityAndDeficiency

/-- Empirical shell (type class) `S(m, k) = {x ∈ {0, 1}^m : w(x) = k}`. -/
def shellFinset (m k : ℕ) : Finset (List Bool) :=
  (stringsOfLength m).filter (fun x ↦ wordWeight x = k)

/-- Definitional characterization of `shellFinset`. -/
lemma shellFinset_def (m k : ℕ) :
    shellFinset m k = (stringsOfLength m).filter (fun x ↦ wordWeight x = k) := by rfl

/-- Membership in `shellFinset m k` iff `x.length = m` and `wordWeight x = k`. -/
@[simp] lemma mem_shellFinset_iff {m k : ℕ} {x : List Bool} :
    x ∈ shellFinset m k ↔ x.length = m ∧ wordWeight x = k := by
  simp [shellFinset_def, mem_stringsOfLength]

/-- `shellFinset m k` is empty when `m < k`. -/
lemma shellFinset_eq_empty_of_lt {m k : ℕ} (h : m < k) : shellFinset m k = ∅ := by
  ext x
  simp only [mem_shellFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hlen
  have hw := wordWeight_le_length x
  omega

/-- Distinct weights produce disjoint shells of the same length. -/
lemma disjoint_shellFinset {m k₁ k₂ : ℕ} (h : k₁ ≠ k₂) :
    Disjoint (shellFinset m k₁) (shellFinset m k₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_shellFinset_iff] at hx₁ hx₂
  exact h (hx₁.2.symm.trans hx₂.2)

/-- Shells `shellFinset m k` for `k ≤ m` partition `Computability.stringsOfLength m`. -/
theorem biUnion_shellFinset_eq_stringsOfLength (m : ℕ) :
    (Finset.range (m + 1)).biUnion (shellFinset m) = stringsOfLength m := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_shellFinset_iff, mem_stringsOfLength]
  refine ⟨fun ⟨_, _, hlen, _⟩ ↦ hlen, fun hlen ↦ ?_⟩
  have hw : wordWeight x < m + 1 := Nat.lt_succ_of_le (hlen ▸ wordWeight_le_length x)
  exact ⟨wordWeight x, hw, hlen, rfl⟩

/-- Summation over `stringsOfLength m` splits as a sum over `shellFinset m k` for `k ≤ m`. -/
theorem sum_shellFinset_eq_stringsOfLength {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : List Bool → M) :
    (∑ k ∈ Finset.range (m + 1), ∑ x ∈ shellFinset m k, f x) =
      ∑ x ∈ stringsOfLength m, f x := by
  rw [← biUnion_shellFinset_eq_stringsOfLength m, Finset.sum_biUnion]
  intro k₁ _ k₂ _ hne
  exact disjoint_shellFinset hne

/-- The cardinality of the shell `shellFinset m k` is `m.choose k`. -/
theorem card_shellFinset (m k : ℕ) : (shellFinset m k).card = m.choose k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero =>
      have heq : shellFinset 0 0 = {[]} := by
        ext x
        simp only [mem_shellFinset_iff, Finset.mem_singleton, List.length_eq_zero_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
      simp [heq]
    | succ k' =>
      rw [shellFinset_eq_empty_of_lt (Nat.zero_lt_succ k'), Finset.card_empty,
        Nat.choose_zero_succ]
  | succ m ih =>
    have hsplit :
        shellFinset (m + 1) k =
          ((stringsOfLength m).map ⟨List.cons false, List.cons_injective⟩).filter
              (fun x ↦ wordWeight x = k) ∪
            ((stringsOfLength m).map ⟨List.cons true, List.cons_injective⟩).filter
              (fun x ↦ wordWeight x = k) := by
      rw [shellFinset_def, stringsOfLength_succ, Finset.filter_union]
    have hdisj :
        Disjoint
          (((stringsOfLength m).map ⟨List.cons false, List.cons_injective⟩).filter
            (fun x ↦ wordWeight x = k))
          (((stringsOfLength m).map ⟨List.cons true, List.cons_injective⟩).filter
            (fun x ↦ wordWeight x = k)) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
      rcases hx₁.1 with ⟨y₁, _, rfl⟩
      rcases hx₂.1 with ⟨y₂, _, h⟩
      exact Bool.noConfusion (List.cons.inj h).1
    have hfalse :
        (((stringsOfLength m).map ⟨List.cons false, List.cons_injective⟩).filter
            (fun x ↦ wordWeight x = k)) =
          (shellFinset m k).map ⟨List.cons false, List.cons_injective⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
        mem_shellFinset_iff, mem_stringsOfLength]
      refine ⟨fun ⟨⟨y, hy, hxy⟩, hw⟩ ↦ ?_, fun ⟨y, ⟨hy, hw⟩, hxy⟩ ↦ ?_⟩
      · subst hxy; exact ⟨y, ⟨hy, by simpa using hw⟩, rfl⟩
      · subst hxy; exact ⟨⟨y, hy, rfl⟩, by simpa using hw⟩
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hfalse, Finset.card_map, ih k]
    cases k with
    | zero =>
      have htrue :
          (((stringsOfLength m).map ⟨List.cons true, List.cons_injective⟩).filter
              (fun x ↦ wordWeight x = 0)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨y, _, rfl⟩
        simp
      rw [htrue, Finset.card_empty, Nat.add_zero, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ k' =>
      have htrue :
          (((stringsOfLength m).map ⟨List.cons true, List.cons_injective⟩).filter
              (fun x ↦ wordWeight x = k' + 1)) =
            (shellFinset m k').map ⟨List.cons true, List.cons_injective⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
          mem_shellFinset_iff, mem_stringsOfLength]
        refine ⟨fun ⟨⟨y, hy, hxy⟩, hw⟩ ↦ ?_, fun ⟨y, ⟨hy, hw⟩, hxy⟩ ↦ ?_⟩
        · subst hxy
          simp only [wordWeight_cons, ↓reduceIte, Nat.add_right_cancel_iff] at hw
          exact ⟨y, ⟨hy, hw⟩, rfl⟩
        · subst hxy
          exact ⟨⟨y, hy, rfl⟩, by simp [hw]⟩
      rw [htrue, Finset.card_map, ih k', Nat.choose_succ_succ', Nat.add_comm]

/-- Adjusted (prefix-free) Kolmogorov complexity `KA(x) = K(x) / H(ν_{ℓ(x)})` (totalized to `0`
when `empEntropy x = 0`). -/
noncomputable def adjustedComplexity (x : List Bool) : ℝ :=
  (prefixComplexity x : ℝ) / empEntropy x

/-- Definitional characterization of `adjustedComplexity`. -/
lemma adjustedComplexity_def (x : List Bool) :
    adjustedComplexity x = (prefixComplexity x : ℝ) / empEntropy x := by rfl

/-- Adjusted complexity is nonnegative. -/
lemma adjustedComplexity_nonneg (x : List Bool) : 0 ≤ adjustedComplexity x := by
  rw [adjustedComplexity_def]
  exact div_nonneg (Nat.cast_nonneg _) (empEntropy_nonneg x)

/-- Normalized (prefix-free) complexity ratio `R(x) = K(x) / (ℓ(x) * H(ν_{ℓ(x)}))` (totalized to
`0` when the denominator vanishes). -/
noncomputable def normalizedRatio (x : List Bool) : ℝ :=
  (prefixComplexity x : ℝ) / ((x.length : ℝ) * empEntropy x)

/-- Definitional characterization of `normalizedRatio`. -/
lemma normalizedRatio_def (x : List Bool) :
    normalizedRatio x = (prefixComplexity x : ℝ) / ((x.length : ℝ) * empEntropy x) := by rfl

/-- Normalized complexity ratio is nonnegative. -/
lemma normalizedRatio_nonneg (x : List Bool) : 0 ≤ normalizedRatio x := by
  rw [normalizedRatio_def]
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (empEntropy_nonneg x))

/-- Exact scaling relation `KA(x) = ℓ(x) * R(x)` (holding for all `x`, including constant/empty
words under Lean totalization). -/
theorem adjustedComplexity_eq_length_mul_normalizedRatio (x : List Bool) :
    adjustedComplexity x = (x.length : ℝ) * normalizedRatio x := by
  rw [adjustedComplexity_def, normalizedRatio_def]
  by_cases hlen : (x.length : ℝ) = 0
  · have hx0 : x.length = 0 := Nat.cast_eq_zero.mp hlen
    have hxnil : x = [] := List.eq_nil_of_length_eq_zero hx0
    subst hxnil
    simp
  · by_cases hent : empEntropy x = 0
    · simp [hent]
    · field_simp [hlen, hent]

/-- `R(x) = KA(x) / ℓ(x)` for all binary words `x`. -/
theorem normalizedRatio_eq_adjustedComplexity_div_length (x : List Bool) :
    normalizedRatio x = adjustedComplexity x / x.length := by
  rw [normalizedRatio_def, adjustedComplexity_def, div_div, mul_comm (empEntropy x)]

/-- Plain Kolmogorov counterpart `CA(x) = C(x) / H(ν_{ℓ(x)})`. -/
noncomputable def adjustedComplexityPlain (x : List Bool) : ℝ :=
  (plainComplexity x : ℝ) / empEntropy x

/-- Definitional characterization of `adjustedComplexityPlain`. -/
lemma adjustedComplexityPlain_def (x : List Bool) :
    adjustedComplexityPlain x = (plainComplexity x : ℝ) / empEntropy x := by rfl

/-- Plain adjusted complexity is nonnegative. -/
lemma adjustedComplexityPlain_nonneg (x : List Bool) : 0 ≤ adjustedComplexityPlain x := by
  rw [adjustedComplexityPlain_def]
  exact div_nonneg (Nat.cast_nonneg _) (empEntropy_nonneg x)

/-- Plain Kolmogorov counterpart `R_C(x) = C(x) / (ℓ(x) * H(ν_{ℓ(x)}))`. -/
noncomputable def normalizedRatioPlain (x : List Bool) : ℝ :=
  (plainComplexity x : ℝ) / ((x.length : ℝ) * empEntropy x)

/-- Definitional characterization of `normalizedRatioPlain`. -/
lemma normalizedRatioPlain_def (x : List Bool) :
    normalizedRatioPlain x = (plainComplexity x : ℝ) / ((x.length : ℝ) * empEntropy x) := by
  rfl

/-- Plain normalized ratio is nonnegative. -/
lemma normalizedRatioPlain_nonneg (x : List Bool) : 0 ≤ normalizedRatioPlain x := by
  rw [normalizedRatioPlain_def]
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (empEntropy_nonneg x))

/-- Exact scaling relation `CA(x) = ℓ(x) * R_C(x)` for all `x`. -/
theorem adjustedComplexityPlain_eq_length_mul_normalizedRatioPlain (x : List Bool) :
    adjustedComplexityPlain x = (x.length : ℝ) * normalizedRatioPlain x := by
  rw [adjustedComplexityPlain_def, normalizedRatioPlain_def]
  by_cases hlen : (x.length : ℝ) = 0
  · have hx0 : x.length = 0 := Nat.cast_eq_zero.mp hlen
    have hxnil : x = [] := List.eq_nil_of_length_eq_zero hx0
    subst hxnil
    simp
  · by_cases hent : empEntropy x = 0
    · simp [hent]
    · field_simp [hlen, hent]

/-- `R_C(x) = CA(x) / ℓ(x)` for all binary words `x`. -/
theorem normalizedRatioPlain_eq_adjustedComplexityPlain_div_length (x : List Bool) :
    normalizedRatioPlain x = adjustedComplexityPlain x / x.length := by
  rw [normalizedRatioPlain_def, adjustedComplexityPlain_def, div_div, mul_comm (empEntropy x)]

/-- Shell deficiency `d(m, k; x) = log₂ C(m, k) - K(x)`. -/
noncomputable def shellDeficiency (m k : ℕ) (x : List Bool) : ℝ :=
  Real.logb 2 (m.choose k : ℝ) - (prefixComplexity x : ℝ)

/-- Definitional characterization of `shellDeficiency`. -/
lemma shellDeficiency_def (m k : ℕ) (x : List Bool) :
    shellDeficiency m k x = Real.logb 2 (m.choose k : ℝ) - (prefixComplexity x : ℝ) := by rfl

/-- Plain shell deficiency `log₂ C(m, k) - C(x)`. -/
noncomputable def shellDeficiencyPlain (m k : ℕ) (x : List Bool) : ℝ :=
  Real.logb 2 (m.choose k : ℝ) - (plainComplexity x : ℝ)

/-- Definitional characterization of `shellDeficiencyPlain`. -/
lemma shellDeficiencyPlain_def (m k : ℕ) (x : List Bool) :
    shellDeficiencyPlain m k x = Real.logb 2 (m.choose k : ℝ) - (plainComplexity x : ℝ) := by
  rfl

/-- Entropy deficiency `d_A(x) = ℓ(x) * H(ν_{ℓ(x)}) - K(x)`. -/
noncomputable def entropyDeficiency (x : List Bool) : ℝ :=
  (x.length : ℝ) * empEntropy x - (prefixComplexity x : ℝ)

/-- Definitional characterization of `entropyDeficiency`. -/
lemma entropyDeficiency_def (x : List Bool) :
    entropyDeficiency x = (x.length : ℝ) * empEntropy x - (prefixComplexity x : ℝ) := by rfl

/-- Atypical shell `A_{m,k}(t) = {x ∈ S(m, k) : d(m, k; x) ≥ t}`. -/
noncomputable def atypicalShell (m k : ℕ) (t : ℝ) : Finset (List Bool) :=
  @Finset.filter (List Bool) (fun x ↦ t ≤ shellDeficiency m k x)
    (Classical.decPred _) (shellFinset m k)

/-- Definitional characterization of `atypicalShell`. -/
lemma atypicalShell_def (m k : ℕ) (t : ℝ) :
    atypicalShell m k t =
      @Finset.filter (List Bool) (fun x ↦ t ≤ shellDeficiency m k x)
        (Classical.decPred _) (shellFinset m k) := by
  rfl

/-- Membership in `atypicalShell m k t` iff `x ∈ shellFinset m k` and
`t ≤ shellDeficiency m k x`. -/
@[simp] lemma mem_atypicalShell_iff {m k : ℕ} {t : ℝ} {x : List Bool} :
    x ∈ atypicalShell m k t ↔ x ∈ shellFinset m k ∧ t ≤ shellDeficiency m k x := by
  classical
  rw [atypicalShell_def, Finset.mem_filter]

/-- Every atypical shell `atypicalShell m k t` is a subset of `shellFinset m k`. -/
lemma atypicalShell_subset_shellFinset (m k : ℕ) (t : ℝ) :
    atypicalShell m k t ⊆ shellFinset m k := fun _ hx ↦ (mem_atypicalShell_iff.mp hx).1

/-- Plain atypical shell `{x ∈ S(m, k) : shellDeficiencyPlain m k x ≥ t}`. -/
noncomputable def atypicalShellPlain (m k : ℕ) (t : ℝ) : Finset (List Bool) :=
  @Finset.filter (List Bool) (fun x ↦ t ≤ shellDeficiencyPlain m k x)
    (Classical.decPred _) (shellFinset m k)

/-- Definitional characterization of `atypicalShellPlain`. -/
lemma atypicalShellPlain_def (m k : ℕ) (t : ℝ) :
    atypicalShellPlain m k t =
      @Finset.filter (List Bool) (fun x ↦ t ≤ shellDeficiencyPlain m k x)
        (Classical.decPred _) (shellFinset m k) := by
  rfl

/-- Membership in `atypicalShellPlain m k t`. -/
@[simp] lemma mem_atypicalShellPlain_iff {m k : ℕ} {t : ℝ} {x : List Bool} :
    x ∈ atypicalShellPlain m k t ↔
      x ∈ shellFinset m k ∧ t ≤ shellDeficiencyPlain m k x := by
  classical
  rw [atypicalShellPlain_def, Finset.mem_filter]

/-- Cantor-space deficiency event `B_m(t) = {ω : ℕ → Bool | t ≤ d(m, w(ω^m); ω^m)}`. -/
def deficiencyEvent (m : ℕ) (t : ℝ) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | t ≤ shellDeficiency m (prefixWeight ω m) (prefixWord ω m)}

/-- Definitional characterization of `deficiencyEvent`. -/
lemma deficiencyEvent_def (m : ℕ) (t : ℝ) :
    deficiencyEvent m t =
      {ω : ℕ → Bool | t ≤ shellDeficiency m (prefixWeight ω m) (prefixWord ω m)} := by
  rfl

/-- Membership characterization for `deficiencyEvent m t`. -/
@[simp]
lemma mem_deficiencyEvent_iff {m : ℕ} {t : ℝ} {ω : ℕ → Bool} :
    ω ∈ deficiencyEvent m t ↔
      t ≤ shellDeficiency m (prefixWeight ω m) (prefixWord ω m) := by
  rfl

/-- Decomposition of `deficiencyEvent m t` as a finite disjoint union of word cylinders over
`atypicalShell m k t` for `k ≤ m`. -/
theorem deficiencyEvent_eq_biUnion_wordCylinder (m : ℕ) (t : ℝ) :
    deficiencyEvent m t =
      ⋃ k ∈ Finset.range (m + 1), ⋃ x ∈ atypicalShell m k t, PiNat.wordCylinder x := by
  ext ω
  simp only [mem_deficiencyEvent_iff, Set.mem_iUnion, Finset.mem_range,
    mem_atypicalShell_iff, mem_shellFinset_iff, exists_prop]
  refine ⟨fun h ↦ ?_, fun ⟨k, _, x, ⟨⟨hlen, hw⟩, hdef⟩, hmem⟩ ↦ ?_⟩
  · refine ⟨prefixWeight ω m, Nat.lt_succ_of_le (prefixWeight_le ω m), prefixWord ω m,
      ⟨⟨length_prefixWord ω m, rfl⟩, h⟩, prefixWord_self_mem_wordCylinder ω m⟩
  · have hpref : prefixWord ω m = x := by
      have h' := mem_wordCylinder_iff_prefixWord.mp hmem
      rwa [hlen] at h'
    have hwt : prefixWeight ω m = k := by
      rw [prefixWeight_apply, hpref, hw]
    rwa [hpref, hwt]

/-- Every deficiency event `deficiencyEvent m t` is measurable in Cantor space `ℕ → Bool`. -/
theorem measurableSet_deficiencyEvent (m : ℕ) (t : ℝ) :
    MeasurableSet (deficiencyEvent m t) := by
  rw [deficiencyEvent_eq_biUnion_wordCylinder]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
  exact Finset.measurableSet_biUnion _ fun x _ ↦ PiNat.measurableSet_wordCylinder x

end ShellsAdjustedComplexityAndDeficiency

end Papers.arxiv_2512_21193

end
