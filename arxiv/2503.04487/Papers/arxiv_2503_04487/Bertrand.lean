module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savinien Kreczman, Sébastien Labbé, Manon
   Stipulanti, "Positionality of Dumont--Thomas numeration systems for integers",
   arXiv:2503.04487, https://arxiv.org/abs/2503.04487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_04487/README.md.
-/
public import Papers.arxiv_2503_04487.NumerationSystems
public import Papers.arxiv_2503_04487.RenyiParry

/-!
# Greedy Positional and Bertrand Numeration Systems

This module formalizes greedy positional numeration systems over `ℕ`, Bertrand weight sequences,
canonical, non-canonical, and trivial Bertrand numeration systems, positionality and prefix/zero
extension properties of Bertrand systems, and the weak lexicographic Parry property of
`quasiGreedyBetaOne` and `oneZeroSeq`, proved under standard Lean axioms following Kreczman,
Labbé, and Stipulanti (`arXiv:2503.04487`).

## Main declarations

* **Greedy positional numeration systems over `ℕ`**: `IsWeightSeq`, `exists_lt_weight_succ`,
  `greedyDigits`, `greedyRep`, `evalPosNat_greedyRep`, `greedyRep_injective`, `eq_greedyRep_iff`,
  `evalPosNat_le_iff_not_lex`, `length_greedyRep_pred`, `not_lex_greedyRep_pred_drop`,
  `eq_greedyRep_pred_of_lex_max`.
* **Bertrand numeration systems**: `bertrandWeights`, `isWeightSeq_bertrandWeights`,
  `bertrandWeights_oneZeroSeq`, `canonicalBertrandRep`, `nonCanonicalBertrandRep`,
  `trivialBertrandRep`, `trivialBertrandRep_eq`, `IsParryBertrandSystem`, `IsBertrandSystem`,
  `IsParryBertrandSystem.isBertrandSystem`.
* **Weak-Parry properties and structural lemmas**: `satisfiesWeakParry_oneZeroSeq`,
  `satisfiesWeakParry_quasiGreedyBetaOne`, `evalPosNat_map_range_bertrandWeights`,
  `evalPosNat_map_range_shiftSeq_bertrandWeights_le`, `isPositionalNat_bertrandSystem`,
  `bertrandSystem_mem_range_append_zero_iff`, `bertrandSystem_lexGreatest_prefix`.

## Source correspondence

Corresponds to `paper-long.tex` (Section 3.3, lines 1578–1610):
* Greedy positional numeration systems over `ℕ` and Bertrand numeration systems (lines 1585–1603):
  `IsWeightSeq`, `greedyRep`, `bertrandWeights`, `canonicalBertrandRep`, `nonCanonicalBertrandRep`,
  `trivialBertrandRep`, `IsParryBertrandSystem`, `IsBertrandSystem`,
  `isPositionalNat_bertrandSystem`, `\label{property: extending with 0}`
  (`bertrandSystem_mem_range_append_zero_iff`), and `\label{property: lex greatest rep}`
  (`bertrandSystem_lexGreatest_prefix`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_04487

/-! ### 1. Greedy Positional Numeration Systems over `ℕ` -/

section GreedyPositional

/-- A sequence `U : ℕ → ℕ` is a weight sequence for a greedy positional numeration system over `ℕ`
if `U 0 = 1` and `U` is strictly increasing. -/
def IsWeightSeq (U : ℕ → ℕ) : Prop := U 0 = 1 ∧ StrictMono U

/-- Definitional unfolding of `IsWeightSeq`. -/
theorem isWeightSeq_def (U : ℕ → ℕ) : IsWeightSeq U = (U 0 = 1 ∧ StrictMono U) := rfl

/-- Equivalence characterizing `IsWeightSeq`. -/
@[simp, grind =] theorem isWeightSeq_iff {U : ℕ → ℕ} :
    IsWeightSeq U ↔ U 0 = 1 ∧ StrictMono U := Iff.rfl

/-- Every weight in a weight sequence is positive. -/
theorem IsWeightSeq.pos {U : ℕ → ℕ} (hU : IsWeightSeq U) (i : ℕ) : 0 < U i := by
  have h0 := hU.1
  rcases eq_or_ne i 0 with rfl | hi
  · omega
  · exact (by omega : 0 < U 0).trans (hU.2 (Nat.pos_of_ne_zero hi))

/-- Every weight sequence satisfies `i + 1 ≤ U i` for all `i : ℕ`. -/
theorem IsWeightSeq.add_one_le {U : ℕ → ℕ} (hU : IsWeightSeq U) (i : ℕ) : i + 1 ≤ U i := by
  induction i with
  | zero => have := hU.1; omega
  | succ i ih => have := hU.2 (show i < i + 1 by omega); omega

/-- For any weight sequence `U` and `n : ℕ`, some weight `U (k + 1)` strictly exceeds `n`. -/
theorem exists_lt_weight_succ {U : ℕ → ℕ} (hU : IsWeightSeq U) (n : ℕ) :
    ∃ k : ℕ, n < U (k + 1) :=
  ⟨n, by have := hU.add_one_le (n + 1); omega⟩

private lemma find_weight_bounds {U : ℕ → ℕ} (hU : IsWeightSeq U) {n : ℕ} (hn : 1 ≤ n) :
    let k := Nat.find (exists_lt_weight_succ hU n)
    U k ≤ n ∧ n < U (k + 1) := by
  let hex := exists_lt_weight_succ hU n
  refine ⟨?_, Nat.find_spec hex⟩
  by_cases hk : Nat.find hex = 0
  · rw [hk, hU.1]; exact hn
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] at hmin; omega

private lemma find_weight_unique {U : ℕ → ℕ} (hU : IsWeightSeq U) {n k : ℕ}
    (hle : U k ≤ n) (hlt : n < U (k + 1)) :
    Nat.find (exists_lt_weight_succ hU n) = k := by
  refine (Nat.find_eq_iff _).2 ⟨hlt, fun j hj ↦ ?_⟩
  have := hU.2.monotone (show j + 1 ≤ k by omega); omega

/-- Fixed-width `(k + 1)`-digit greedy extraction `[w_k, ..., w_0]` of `n` with respect to `U` by
Euclidean division from index `k` down to `0`. -/
def greedyDigits (U : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, n => [n / U 0]
  | k + 1, n => (n / U (k + 1)) :: greedyDigits U k (n % U (k + 1))

/-- Base step `k = 0` of `greedyDigits`. -/
@[simp, grind =] theorem greedyDigits_zero (U : ℕ → ℕ) (n : ℕ) :
    greedyDigits U 0 n = [n / U 0] := rfl

/-- Recursive step `k + 1` of `greedyDigits`. -/
@[simp, grind =] theorem greedyDigits_succ (U : ℕ → ℕ) (k n : ℕ) :
    greedyDigits U (k + 1) n = (n / U (k + 1)) :: greedyDigits U k (n % U (k + 1)) := rfl

/-- Step formula of `greedyDigits` for positive `k ≥ 1` using `k - 1`. -/
theorem greedyDigits_of_one_le (U : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    greedyDigits U k n = (n / U k) :: greedyDigits U (k - 1) (n % U k) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rfl

/-- `greedyDigits U k n` always has length `k + 1`. -/
@[simp, grind =] theorem length_greedyDigits (U : ℕ → ℕ) (k n : ℕ) :
    (greedyDigits U k n).length = k + 1 := by
  induction k generalizing n with | zero => simp | succ k ih => simp [ih]

/-- Positional evaluation of `greedyDigits U k n` recovers `n` whenever `U 0 = 1`. -/
theorem evalPosNat_greedyDigits {U : ℕ → ℕ} (hU : IsWeightSeq U) (k n : ℕ) :
    evalPosNat U (greedyDigits U k n) = n := by
  induction k generalizing n with
  | zero => simp [hU.1]
  | succ k ih =>
    simp only [greedyDigits_succ, evalPosNat_cons, length_greedyDigits, ih (n % U (k + 1))]
    exact Nat.div_add_mod' n (U (k + 1))

private lemma greedyDigits_ne_zero_cons {U : ℕ → ℕ} (hU : IsWeightSeq U) {k n : ℕ}
    (hle : U k ≤ n) (tail : List ℕ) : greedyDigits U k n ≠ 0 :: tail := by
  have hpos : 0 < n / U k := Nat.div_pos hle (hU.pos k)
  cases k <;> simp [Nat.ne_of_gt hpos]

private lemma evalPosNat_drop_greedyDigits_lt {U : ℕ → ℕ} (hU : IsWeightSeq U) {k n : ℕ}
    (hlt : n < U (k + 1)) :
    ∀ i : ℕ, i < k + 1 → evalPosNat U ((greedyDigits U k n).drop i) < U (k + 1 - i) := by
  induction k generalizing n with
  | zero =>
    intro i hi; obtain rfl : i = 0 := by omega
    rw [List.drop_zero, Nat.sub_zero, evalPosNat_greedyDigits hU 0 n]; exact hlt
  | succ k ih =>
    intro i hi
    cases i with
    | zero => rw [List.drop_zero, Nat.sub_zero, evalPosNat_greedyDigits hU (k + 1) n]; exact hlt
    | succ j =>
      have hmod : n % U (k + 1) < U (k + 1) := Nat.mod_lt n (hU.pos (k + 1))
      simpa [greedyDigits_succ, Nat.succ_sub_succ_eq_sub] using ih hmod j (by omega)

private lemma eq_greedyDigits_of_bounds {U : ℕ → ℕ} (hU : IsWeightSeq U) {k n : ℕ} {w : List ℕ}
    (hlen : w.length = k + 1) (heval : evalPosNat U w = n)
    (hdrop : ∀ i : ℕ, i < k + 1 → evalPosNat U (w.drop i) < U (k + 1 - i)) :
    w = greedyDigits U k n := by
  induction k generalizing n w with
  | zero =>
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hlen
    simp only [evalPosNat_cons, List.length_nil, hU.1, mul_one, evalPosNat_nil, add_zero] at heval
    subst heval; simp [hU.1]
  | succ k ih =>
    cases w with
    | nil => simp at hlen
    | cons c w' =>
      have hlen' : w'.length = k + 1 := by simpa using hlen
      have hr_lt : evalPosNat U w' < U (k + 1) := by simpa using hdrop 1 (by omega)
      simp only [evalPosNat_cons, hlen'] at heval
      have hdiv : n / U (k + 1) = c := by
        rw [← heval, add_comm, Nat.add_mul_div_right _ _ (hU.pos (k + 1)),
          Nat.div_eq_zero_iff.2 (.inr hr_lt), zero_add]
      have hmod : n % U (k + 1) = evalPosNat U w' := by
        rw [← heval, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      rw [greedyDigits_succ, hdiv, hmod]
      congr 1; refine ih hlen' rfl fun j hj ↦ ?_
      simpa [Nat.succ_sub_succ_eq_sub] using hdrop (j + 1) (by omega)

/-- Greedy representation `ℕ → List ℕ` associated with a weight sequence `(U, hU)`:
`0 ↦ []`, and for `n ≥ 1`, `n ↦ greedyDigits U k n` where `k` is the unique index satisfying
`U k ≤ n < U (k + 1)`. -/
noncomputable def greedyRep (U : ℕ → ℕ) (hU : IsWeightSeq U) (n : ℕ) : List ℕ :=
  if n = 0 then [] else greedyDigits U (Nat.find (exists_lt_weight_succ hU n)) n

/-- Definitional unfolding of `greedyRep`. -/
theorem greedyRep_def (U : ℕ → ℕ) (hU : IsWeightSeq U) (n : ℕ) :
    greedyRep U hU n =
      if n = 0 then [] else greedyDigits U (Nat.find (exists_lt_weight_succ hU n)) n := rfl

/-- Two equal weight sequences induce the same `greedyRep`. -/
theorem greedyRep_congr {U₁ U₂ : ℕ → ℕ} (hU₁ : IsWeightSeq U₁) (hU₂ : IsWeightSeq U₂)
    (h : U₁ = U₂) : greedyRep U₁ hU₁ = greedyRep U₂ hU₂ := by subst h; rfl

/-- In any greedy positional numeration system, `0` is represented by `[]`. -/
@[simp, grind =] theorem greedyRep_zero (U : ℕ → ℕ) (hU : IsWeightSeq U) :
    greedyRep U hU 0 = [] := by simp [greedyRep]

/-- When `U k ≤ n` and `n < U (k + 1)`, `greedyRep U hU n` equals `greedyDigits U k n`. -/
theorem greedyRep_eq_greedyDigits {U : ℕ → ℕ} (hU : IsWeightSeq U) {k n : ℕ}
    (hle : U k ≤ n) (hlt : n < U (k + 1)) :
    greedyRep U hU n = greedyDigits U k n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (hU.pos k) hle)
  rw [greedyRep, ite_eq_right hn0, find_weight_unique hU hle hlt]

/-- Positional evaluation is a left inverse to `greedyRep`. -/
@[simp] theorem evalPosNat_greedyRep (U : ℕ → ℕ) (hU : IsWeightSeq U) (n : ℕ) :
    evalPosNat U (greedyRep U hU n) = n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [greedyRep, ite_eq_right hn]; exact evalPosNat_greedyDigits hU _ n

/-- The greedy representation map `greedyRep U hU` is injective. -/
theorem greedyRep_injective (U : ℕ → ℕ) (hU : IsWeightSeq U) :
    Function.Injective (greedyRep U hU) :=
  fun _ _ h ↦ by simpa [evalPosNat_greedyRep] using congrArg (evalPosNat U) h

/-- Complete characterization of `greedyRep U hU n`: a digit word `w` equals `greedyRep U hU n` if
and only if it evaluates to `n`, has no leading `0`, and every suffix `w.drop i` evaluates strictly
below `U (w.length - i)`. -/
theorem eq_greedyRep_iff {U : ℕ → ℕ} (hU : IsWeightSeq U) {w : List ℕ} {n : ℕ} :
    w = greedyRep U hU n ↔
      evalPosNat U w = n ∧ (∀ tail, w ≠ 0 :: tail) ∧
        ∀ i : ℕ, i < w.length → evalPosNat U (w.drop i) < U (w.length - i) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    by_cases hn : n = 0
    · subst hn; simp
    · obtain ⟨hle, hlt⟩ := find_weight_bounds hU (Nat.one_le_iff_ne_zero.2 hn)
      rw [greedyRep, ite_eq_right hn]
      refine ⟨evalPosNat_greedyDigits hU _ n, greedyDigits_ne_zero_cons hU hle, ?_⟩
      simpa [length_greedyDigits] using evalPosNat_drop_greedyDigits_lt hU hlt
  · rintro ⟨heval, hlead, hdrop⟩
    cases w with
    | nil => simp only [evalPosNat_nil] at heval; subst heval; simp
    | cons c w' =>
      have hc : 1 ≤ c := Nat.one_le_iff_ne_zero.2 fun h0 ↦ hlead w' (by rw [h0])
      let k := w'.length
      have hle : U k ≤ n := by
        rw [← heval, evalPosNat_cons]
        calc U k = 1 * U k := (one_mul _).symm
          _ ≤ c * U k := Nat.mul_le_mul_right _ hc
          _ ≤ c * U k + evalPosNat U w' := Nat.le_add_right _ _
      have hlt : n < U (k + 1) := by rw [← heval]; simpa [k] using hdrop 0 (by simp)
      rw [greedyRep_eq_greedyDigits hU hle hlt]
      exact eq_greedyDigits_of_bounds hU (by simp [k]) heval (by simpa [k] using hdrop)

private lemma evalPosNat_lt_of_lex {U : ℕ → ℕ} (hU : IsWeightSeq U) {m : ℕ} {w₁ w₂ : List ℕ}
    (hlen₁ : w₁.length = m) (hlen₂ : w₂.length = m)
    (hw₁ : ∀ i : ℕ, 1 ≤ i → i < m → evalPosNat U (w₁.drop i) < U (m - i))
    (hlex : List.Lex (· < ·) w₁ w₂) :
    evalPosNat U w₁ < evalPosNat U w₂ := by
  induction w₁ generalizing w₂ m with
  | nil =>
    obtain rfl : m = 0 := hlen₁.symm
    rw [List.length_eq_zero_iff.1 hlen₂] at hlex; cases hlex
  | cons a₁ u₁ ih =>
    cases w₂ with
    | nil => obtain rfl : m = 0 := hlen₂.symm; simp at hlen₁
    | cons a₂ u₂ =>
      let k := u₁.length
      have hm_eq : m = k + 1 := by simpa [k] using hlen₁.symm
      subst hm_eq
      have hu₂_len : u₂.length = k := by simpa [k] using hlen₂
      have hu₁_lt : evalPosNat U u₁ < U k := by
        rcases eq_or_ne k 0 with hk0 | hk_ne
        · rw [List.length_eq_zero_iff.1 hk0, hk0, evalPosNat_nil]; exact hU.pos 0
        · simpa using hw₁ 1 le_rfl (by omega)
      cases hlex with
      | rel hab =>
        simp only [evalPosNat_cons, hu₂_len]
        calc a₁ * U k + evalPosNat U u₁
            < a₁ * U k + U k := Nat.add_lt_add_left hu₁_lt _
          _ = (a₁ + 1) * U k := by ring
          _ ≤ a₂ * U k := Nat.mul_le_mul_right _ hab
          _ ≤ a₂ * U k + evalPosNat U u₂ := Nat.le_add_right _ _
      | cons hlex_tail =>
        simp only [evalPosNat_cons, hu₂_len]
        have htail := ih rfl hu₂_len
          (fun j hj1 hjk ↦ by
            simpa [Nat.succ_sub_succ_eq_sub] using hw₁ (j + 1) (by omega) (by omega))
          hlex_tail
        have hmul : a₁ * U u₁.length = a₁ * U k := rfl
        omega

/-- Fixed-length `0`-padded greedy comparison: for words `w₁, w₂` of common length `m` satisfying
the greedy suffix bound with respect to `U`, positional evaluation order agrees with lexicographic
order. -/
theorem evalPosNat_le_iff_not_lex {U : ℕ → ℕ} (hU : IsWeightSeq U) {m : ℕ} {w₁ w₂ : List ℕ}
    (hlen₁ : w₁.length = m) (hlen₂ : w₂.length = m)
    (hw₁ : ∀ i : ℕ, i < m → evalPosNat U (w₁.drop i) < U (m - i))
    (hw₂ : ∀ i : ℕ, i < m → evalPosNat U (w₂.drop i) < U (m - i)) :
    evalPosNat U w₁ ≤ evalPosNat U w₂ ↔ ¬ List.Lex (· < ·) w₂ w₁ := by
  refine ⟨fun hle hlex ↦ ?_, fun hnot ↦ ?_⟩
  · exact absurd (evalPosNat_lt_of_lex hU hlen₂ hlen₁ (fun i _ hi ↦ hw₂ i hi) hlex) (by omega)
  · by_cases h12 : List.Lex (· < ·) w₁ w₂
    · exact (evalPosNat_lt_of_lex hU hlen₁ hlen₂ (fun i _ hi ↦ hw₁ i hi) h12).le
    · rw [Std.Trichotomous.trichotomous w₁ w₂ h12 hnot]

/-- For `1 ≤ m`, `greedyRep U hU (U m - 1)` has length `m`. -/
theorem length_greedyRep_pred {U : ℕ → ℕ} (hU : IsWeightSeq U) {m : ℕ} (hm : 1 ≤ m) :
    (greedyRep U hU (U m - 1)).length = m := by
  have hlt_w : U (m - 1) < U m := hU.2 (by omega)
  have hpos : 0 < U (m - 1) := hU.pos (m - 1)
  rw [greedyRep_eq_greedyDigits hU (k := m - 1) (n := U m - 1) (by omega)
    (by rw [Nat.sub_add_cancel hm]; omega), length_greedyDigits, Nat.sub_add_cancel hm]

/-- Suffix-maximality of `greedyRep U hU (U m - 1)`: for `1 ≤ m`, no length-`m` suffix of any greedy
representation `greedyRep U hU N` is strictly lexicographically greater than
`greedyRep U hU (U m - 1)`. -/
theorem not_lex_greedyRep_pred_drop {U : ℕ → ℕ} (hU : IsWeightSeq U) {m : ℕ} (hm : 1 ≤ m)
    (N i : ℕ) (hi : i < (greedyRep U hU N).length)
    (hlen : (greedyRep U hU N).length - i = m) :
    ¬ List.Lex (· < ·) (greedyRep U hU (U m - 1)) ((greedyRep U hU N).drop i) := by
  have hg_props := (eq_greedyRep_iff hU).1 (rfl : greedyRep U hU (U m - 1) = _)
  have hw_props := (eq_greedyRep_iff hU).1 (rfl : greedyRep U hU N = _)
  have hg_len : (greedyRep U hU (U m - 1)).length = m := length_greedyRep_pred hU hm
  have hdrop_len : ((greedyRep U hU N).drop i).length = m := by rw [List.length_drop, hlen]
  have hdrop_bound : ∀ j : ℕ, j < m →
      evalPosNat U (((greedyRep U hU N).drop i).drop j) < U (m - j) := by
    intro j hj
    rw [List.drop_drop]
    have hij : i + j < (greedyRep U hU N).length := by omega
    have hsub : (greedyRep U hU N).length - (i + j) = m - j := by omega
    simpa [hsub] using hw_props.2.2 (i + j) hij
  have hg_bound : ∀ j : ℕ, j < m →
      evalPosNat U ((greedyRep U hU (U m - 1)).drop j) < U (m - j) := by
    simpa [hg_len] using hg_props.2.2
  have heval_le : evalPosNat U ((greedyRep U hU N).drop i) ≤
      evalPosNat U (greedyRep U hU (U m - 1)) := by
    have h0 := hdrop_bound 0 hm
    simp only [List.drop_zero, Nat.sub_zero] at h0
    rw [hg_props.1]; omega
  exact (evalPosNat_le_iff_not_lex hU hdrop_len hg_len hdrop_bound hg_bound).1 heval_le

/-- For `1 ≤ m`, `greedyRep U hU (U m - 1)` is the unique lexicographically greatest word of length
`m` in `Set.range (greedyRep U hU)`. -/
theorem eq_greedyRep_pred_of_lex_max {U : ℕ → ℕ} (hU : IsWeightSeq U) {m : ℕ} (hm : 1 ≤ m)
    {w : List ℕ} (hmem : w ∈ Set.range (greedyRep U hU)) (hlen : w.length = m)
    (hmax : ∀ N : ℕ, (greedyRep U hU N).length = m → ¬ List.Lex (· < ·) w (greedyRep U hU N)) :
    w = greedyRep U hU (U m - 1) := by
  obtain ⟨N₀, rfl⟩ := hmem
  have h1 := hmax (U m - 1) (length_greedyRep_pred hU hm)
  have h2 : ¬ List.Lex (· < ·) (greedyRep U hU (U m - 1)) (greedyRep U hU N₀) := by
    simpa using not_lex_greedyRep_pred_drop hU hm N₀ 0 (by omega) (by omega)
  exact Std.Trichotomous.trichotomous _ _ h1 h2

end GreedyPositional

/-! ### 2. Bertrand Numeration Systems -/

section BertrandSystems

/-- Bertrand weight sequence `U : ℕ → ℕ` associated with a digit sequence `d : ℕ → ℕ`, defined
recursively by `U 0 = 1` and `U (i + 1) = (∑ j : Fin (i + 1), d j.1 * U (i - j.1)) + 1`. -/
def bertrandWeights (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (∑ j : Fin (i + 1), d j.1 * bertrandWeights d (i - j.1)) + 1

/-- Definitional unfolding of `bertrandWeights`. -/
theorem bertrandWeights_def (d : ℕ → ℕ) (n : ℕ) :
    bertrandWeights d n = match n with
      | 0 => 1
      | i + 1 => (∑ j : Fin (i + 1), d j.1 * bertrandWeights d (i - j.1)) + 1 := by
  cases n <;> rw [bertrandWeights]

/-- Initial value `bertrandWeights d 0 = 1`. -/
@[simp, grind =] theorem bertrandWeights_zero (d : ℕ → ℕ) : bertrandWeights d 0 = 1 := by
  rw [bertrandWeights]

/-- Recurrence step for `bertrandWeights d (i + 1)`. -/
theorem bertrandWeights_succ (d : ℕ → ℕ) (i : ℕ) :
    bertrandWeights d (i + 1) =
      (∑ j : Fin (i + 1), d j.1 * bertrandWeights d (i - j.1)) + 1 := by
  rw [bertrandWeights]

/-- Whenever `1 ≤ d 0`, `bertrandWeights d` is a valid strictly increasing weight sequence. -/
theorem isWeightSeq_bertrandWeights {d : ℕ → ℕ} (hd0 : 1 ≤ d 0) :
    IsWeightSeq (bertrandWeights d) := by
  refine ⟨bertrandWeights_zero d, strictMono_nat_of_lt_succ fun i ↦ ?_⟩
  rw [bertrandWeights_succ]
  have hle : d 0 * bertrandWeights d i ≤
      ∑ j : Fin (i + 1), d j.1 * bertrandWeights d (i - j.1) := by
    simpa using Finset.single_le_sum (f := fun j : Fin (i + 1) ↦
      d j.1 * bertrandWeights d (i - j.1)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
  have hmul : bertrandWeights d i ≤ d 0 * bertrandWeights d i := by
    simpa using Nat.mul_le_mul_right (bertrandWeights d i) hd0
  omega

/-- For `10^ω` (`oneZeroSeq`), the Bertrand weights equal `i + 1` for every `i : ℕ`. -/
theorem bertrandWeights_oneZeroSeq (i : ℕ) : bertrandWeights oneZeroSeq i = i + 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [bertrandWeights_succ, Fin.sum_univ_succ]; simp [ih]

/-- Canonical Bertrand numeration system associated with a real base `β > 1`, given by the greedy
representation for `bertrandWeights (quasiGreedyBetaOne β)`. -/
noncomputable def canonicalBertrandRep (β : ℝ) (hβ : 1 < β) : ℕ → List ℕ :=
  greedyRep (bertrandWeights (quasiGreedyBetaOne β))
    (isWeightSeq_bertrandWeights (one_le_quasiGreedyBetaOne_zero hβ))

/-- Definitional unfolding of `canonicalBertrandRep`. -/
theorem canonicalBertrandRep_def (β : ℝ) (hβ : 1 < β) :
    canonicalBertrandRep β hβ =
      greedyRep (bertrandWeights (quasiGreedyBetaOne β))
        (isWeightSeq_bertrandWeights (one_le_quasiGreedyBetaOne_zero hβ)) := rfl

/-- Non-canonical Bertrand numeration system associated with a real base `β > 1`, given by the
greedy representation for `bertrandWeights (renyiBetaOne β)`. -/
noncomputable def nonCanonicalBertrandRep (β : ℝ) (hβ : 1 < β) : ℕ → List ℕ :=
  greedyRep (bertrandWeights (renyiBetaOne β))
    (isWeightSeq_bertrandWeights (one_le_renyiBetaOne_zero hβ))

/-- Definitional unfolding of `nonCanonicalBertrandRep`. -/
theorem nonCanonicalBertrandRep_def (β : ℝ) (hβ : 1 < β) :
    nonCanonicalBertrandRep β hβ =
      greedyRep (bertrandWeights (renyiBetaOne β))
        (isWeightSeq_bertrandWeights (one_le_renyiBetaOne_zero hβ)) := rfl

/-- When `β > 1` is not a simple Parry number, the non-canonical and canonical Bertrand numeration
systems for `β` coincide. -/
theorem nonCanonicalBertrandRep_eq_canonicalBertrandRep_of_not_isSimpleParry {β : ℝ} (hβ : 1 < β)
    (hns : ¬ IsSimpleParry β) :
    nonCanonicalBertrandRep β hβ = canonicalBertrandRep β hβ :=
  greedyRep_congr _ _
    (congrArg bertrandWeights (quasiGreedyBetaOne_eq_renyiBetaOne_of_not_isSimpleParry hβ hns).symm)

/-- Trivial Bertrand numeration system over `ℕ`, given by the greedy representation for the weight
sequence `U_i = i + 1`. -/
noncomputable def trivialBertrandRep : ℕ → List ℕ :=
  greedyRep (fun i ↦ i + 1) ⟨rfl, fun _ _ h ↦ Nat.add_lt_add_right h 1⟩

/-- Definitional unfolding of `trivialBertrandRep`. -/
theorem trivialBertrandRep_def :
    trivialBertrandRep = greedyRep (fun i ↦ i + 1) ⟨rfl, fun _ _ h ↦ Nat.add_lt_add_right h 1⟩ :=
  rfl

/-- `trivialBertrandRep` coincides with the greedy representation for
`bertrandWeights oneZeroSeq`. -/
theorem trivialBertrandRep_eq :
    trivialBertrandRep =
      greedyRep (bertrandWeights oneZeroSeq) (isWeightSeq_bertrandWeights (by simp)) :=
  greedyRep_congr _ _ (funext bertrandWeights_oneZeroSeq).symm

/-- Predicate characterizing Bertrand numeration systems associated with Parry numbers (canonical
for a Parry number, non-canonical for a simple Parry number, or trivial). -/
def IsParryBertrandSystem (rep : ℕ → List ℕ) : Prop :=
  (∃ (β : ℝ) (h : IsParryNumber β), rep = canonicalBertrandRep β h.1) ∨
    (∃ (β : ℝ) (h : IsSimpleParry β), rep = nonCanonicalBertrandRep β h.1) ∨
    rep = trivialBertrandRep

/-- Definitional unfolding of `IsParryBertrandSystem`. -/
theorem isParryBertrandSystem_def (rep : ℕ → List ℕ) :
    IsParryBertrandSystem rep =
      ((∃ (β : ℝ) (h : IsParryNumber β), rep = canonicalBertrandRep β h.1) ∨
        (∃ (β : ℝ) (h : IsSimpleParry β), rep = nonCanonicalBertrandRep β h.1) ∨
        rep = trivialBertrandRep) := rfl

/-- Equivalence characterizing `IsParryBertrandSystem`. -/
@[simp, grind =] theorem isParryBertrandSystem_iff {rep : ℕ → List ℕ} :
    IsParryBertrandSystem rep ↔
      (∃ (β : ℝ) (h : IsParryNumber β), rep = canonicalBertrandRep β h.1) ∨
        (∃ (β : ℝ) (h : IsSimpleParry β), rep = nonCanonicalBertrandRep β h.1) ∨
        rep = trivialBertrandRep := Iff.rfl

/-- Predicate characterizing all Bertrand numeration systems over `ℕ` (canonical for `β > 1`,
non-canonical for `β > 1`, or trivial). -/
def IsBertrandSystem (rep : ℕ → List ℕ) : Prop :=
  (∃ (β : ℝ) (hβ : 1 < β), rep = canonicalBertrandRep β hβ) ∨
    (∃ (β : ℝ) (hβ : 1 < β), rep = nonCanonicalBertrandRep β hβ) ∨
    rep = trivialBertrandRep

/-- Definitional unfolding of `IsBertrandSystem`. -/
theorem isBertrandSystem_def (rep : ℕ → List ℕ) :
    IsBertrandSystem rep =
      ((∃ (β : ℝ) (hβ : 1 < β), rep = canonicalBertrandRep β hβ) ∨
        (∃ (β : ℝ) (hβ : 1 < β), rep = nonCanonicalBertrandRep β hβ) ∨
        rep = trivialBertrandRep) := rfl

/-- Equivalence characterizing `IsBertrandSystem`. -/
@[simp, grind =] theorem isBertrandSystem_iff {rep : ℕ → List ℕ} :
    IsBertrandSystem rep ↔
      (∃ (β : ℝ) (hβ : 1 < β), rep = canonicalBertrandRep β hβ) ∨
        (∃ (β : ℝ) (hβ : 1 < β), rep = nonCanonicalBertrandRep β hβ) ∨
        rep = trivialBertrandRep := Iff.rfl

/-- Every Parry–Bertrand numeration system is a Bertrand numeration system. -/
theorem IsParryBertrandSystem.isBertrandSystem {rep : ℕ → List ℕ} (h : IsParryBertrandSystem rep) :
    IsBertrandSystem rep := by
  rcases h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩ | rfl
  · exact .inl ⟨β, hβ.1, rfl⟩
  · exact .inr (.inl ⟨β, hβ.1, rfl⟩)
  · exact .inr (.inr rfl)

end BertrandSystems

/-! ### 3. Weak-Parry Property of `quasiGreedyBetaOne` and Structural Bertrand Properties -/

section BertrandWeakParry

/-- The sequence `10^ω` (`oneZeroSeq`) satisfies the weak lexicographic Parry condition. -/
theorem satisfiesWeakParry_oneZeroSeq : SatisfiesWeakParry oneZeroSeq := fun i hi ↦
  le_of_lt (toLex_lt_iff.mpr ⟨0, by simp, by simp [oneZeroSeq_of_ne_zero (by omega : i ≠ 0)]⟩)

/-- For every real base `β > 1`, the quasi-greedy expansion `quasiGreedyBetaOne β` satisfies the
weak lexicographic Parry condition. -/
theorem satisfiesWeakParry_quasiGreedyBetaOne {β : ℝ} (hβ : 1 < β) :
    SatisfiesWeakParry (quasiGreedyBetaOne β) := by
  by_cases hs : IsSimpleParry β
  · have hd : SatisfiesStrictParry (renyiBetaOne β) := satisfiesStrictParry_renyiBetaOne hβ
    obtain ⟨ℓ, ⟨hℓ1, hlast, _, hq⟩, _⟩ :=
      existsUnique_length_and_quasiGreedyBetaOne_of_isSimpleParry hs
    have hq_per : ∀ k : ℕ, quasiGreedyBetaOne β (k + ℓ) = quasiGreedyBetaOne β k := fun k ↦ by
      rw [hq (k + ℓ), hq k, Nat.add_mod_right]
    have hq_mul : ∀ a b : ℕ, quasiGreedyBetaOne β (a + ℓ * b) = quasiGreedyBetaOne β a := fun a b ↦
      Nat.recOn b (by simp) fun b ih ↦ by rw [Nat.mul_succ, ← Nat.add_assoc, hq_per, ih]
    intro i _
    let r := i % ℓ
    have hshift : shiftSeq i (quasiGreedyBetaOne β) = shiftSeq r (quasiGreedyBetaOne β) := by
      ext k; simp only [shiftSeq_apply]
      have hik : i + k = (r + k) + ℓ * (i / ℓ) := by have := Nat.mod_add_div i ℓ; dsimp [r]; omega
      rw [hik, hq_mul]
    rw [hshift]
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · rw [hr0, shiftSeq_zero]
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr_ne
      have hr_lt : r < ℓ := Nat.mod_lt i (by omega)
      let j₀ := ℓ - 1 - r
      have hq_lt_last : ∀ t : ℕ, t < ℓ - 1 → quasiGreedyBetaOne β t = renyiBetaOne β t :=
        fun t ht ↦ by
          rw [hq t, Nat.mod_eq_of_lt (by omega : t < ℓ), ite_eq_right (by omega : t ≠ ℓ - 1)]
      have hq_at_last : quasiGreedyBetaOne β (ℓ - 1) = renyiBetaOne β (ℓ - 1) - 1 := by
        rw [hq (ℓ - 1), Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ), ite_eq_left rfl]
      obtain ⟨m, hjm, hdm⟩ := toLex_lt_iff.mp (hd.2 r hr1)
      simp only [shiftSeq_apply] at hjm hdm
      refine le_of_lt ?_
      rcases lt_or_ge m j₀ with hm_lt | hm_ge
      · refine toLex_lt_iff.mpr ⟨m, fun j hj ↦ ?_, ?_⟩
        · simp only [shiftSeq_apply]
          rw [hq_lt_last (r + j) (by omega), hq_lt_last j (by omega)]; exact hjm j hj
        · simp only [shiftSeq_apply]
          rw [hq_lt_last (r + m) (by omega), hq_lt_last m (by omega)]; exact hdm
      · refine toLex_lt_iff.mpr ⟨j₀, fun j hj ↦ ?_, ?_⟩
        · simp only [shiftSeq_apply]
          rw [hq_lt_last (r + j) (by omega), hq_lt_last j (by omega)]
          exact hjm j (lt_of_lt_of_le hj hm_ge)
        · simp only [shiftSeq_apply]
          have hrj₀ : r + j₀ = ℓ - 1 := by omega
          rw [hrj₀, hq_at_last, hq_lt_last j₀ (by omega)]
          rcases eq_or_lt_of_le hm_ge with hmj | hj₀_lt
          · subst hmj; rw [hrj₀] at hdm; omega
          · have heq := hjm j₀ hj₀_lt
            rw [hrj₀] at heq; omega
  · rw [quasiGreedyBetaOne_eq_renyiBetaOne_of_not_isSimpleParry hβ hs]
    exact (satisfiesStrictParry_renyiBetaOne hβ).satisfiesWeakParry

private lemma map_range_succ_shiftSeq_aux (d : ℕ → ℕ) (m t : ℕ) :
    (List.range (t + 1)).map (shiftSeq m d) =
      d m :: (List.range t).map (shiftSeq (m + 1) d) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [shiftSeq_apply, Nat.add_zero]
  congr 1; apply List.map_congr_left; intro j _
  simp [Function.comp, shiftSeq_apply, Nat.add_assoc, Nat.add_comm 1 j]

private lemma drop_map_range_aux (f : ℕ → ℕ) (i m : ℕ) :
    ((List.range m).map f).drop i = (List.range (m - i)).map (shiftSeq i f) := by
  induction i generalizing f m with
  | zero => simp [shiftSeq_zero]
  | succ i ih =>
    cases m with
    | zero => simp
    | succ t =>
      have hmap : (List.range (t + 1)).map f = f 0 :: (List.range t).map (shiftSeq 1 f) := by
        simpa [shiftSeq_zero] using map_range_succ_shiftSeq_aux f 0 t
      rw [hmap, List.drop_succ_cons, ih (shiftSeq 1 f) t, Nat.succ_sub_succ_eq_sub,
        ← shiftSeq_add, Nat.add_comm 1 i]

private lemma evalPosNat_map_range_succ (U f : ℕ → ℕ) (i : ℕ) :
    evalPosNat U ((List.range (i + 1)).map f) =
      ∑ j : Fin (i + 1), f j.1 * U (i - j.1) := by
  induction i generalizing U with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, evalPosNat_append,
      List.length_singleton, ih (fun r ↦ U (r + 1)), Fin.sum_univ_castSucc (n := i + 1)]
    simp only [evalPosNat_cons, List.length_nil, evalPosNat_nil, add_zero,
      Fin.val_castSucc, Fin.val_last, Nat.sub_self]
    refine congrArg (· + f (i + 1) * U 0) (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 2; have := j.isLt; omega

/-- Evaluating the length-`t` prefix `[d_0, ..., d_{t-1}]` with `bertrandWeights d` yields
`bertrandWeights d t - 1`. -/
theorem evalPosNat_map_range_bertrandWeights (d : ℕ → ℕ) (t : ℕ) :
    evalPosNat (bertrandWeights d) ((List.range t).map d) + 1 = bertrandWeights d t := by
  cases t with
  | zero => simp
  | succ i => rw [bertrandWeights_succ, evalPosNat_map_range_succ]

private lemma map_range_split (g : ℕ → ℕ) (r s : ℕ) :
    (List.range (r + 1 + s)).map g =
      (List.range r).map g ++ (g r :: (List.range s).map (fun j ↦ g (r + 1 + j))) := by
  rw [List.range_add, List.map_append, List.range_succ, List.map_append, List.map_singleton,
    List.map_map, List.append_assoc]; rfl

/-- Key weak-Parry evaluation bound: if `SatisfiesWeakParry d`, every shifted block
`[d_i, ..., d_{i+t-1}]` evaluates to at most `bertrandWeights d t - 1`. -/
theorem evalPosNat_map_range_shiftSeq_bertrandWeights_le {d : ℕ → ℕ} (hw : SatisfiesWeakParry d)
    (t i : ℕ) :
    evalPosNat (bertrandWeights d) ((List.range t).map (shiftSeq i d)) + 1 ≤
      bertrandWeights d t := by
  induction t using Nat.strong_induction_on generalizing i with
  | ind t ih =>
    by_cases hagree : ∀ j < t, shiftSeq i d j = d j
    · rw [List.map_congr_left fun j hj ↦ hagree j (List.mem_range.1 hj),
        evalPosNat_map_range_bertrandWeights]
    · push Not at hagree
      obtain ⟨j₀, hj₀_lt, hj₀_ne⟩ := hagree
      have hi1 : 1 ≤ i := by
        rcases eq_or_ne i 0 with rfl | hne
        · simp at hj₀_ne
        · exact Nat.one_le_iff_ne_zero.mpr hne
      have hlt_lex : toLex (shiftSeq i d) < toLex d :=
        lt_of_le_of_ne (hw i hi1) fun h ↦ hj₀_ne (congr_fun (toLex.injective h) j₀)
      obtain ⟨r, hjr, hdr⟩ := toLex_lt_iff.mp hlt_lex
      have hr_lt : r < t := by by_contra htr; exact hj₀_ne (hjr j₀ (by omega))
      let s := t - 1 - r
      have hts : t = r + 1 + s := by omega
      have hih := ih s (by omega) (i + r + 1)
      have hpref_eq : (List.range r).map (shiftSeq i d) = (List.range r).map d :=
        List.map_congr_left fun j hj ↦ hjr j (List.mem_range.1 hj)
      have htail₁ : (fun j ↦ shiftSeq i d (r + 1 + j)) = shiftSeq (i + r + 1) d := by
        ext j; simp [shiftSeq_apply, Nat.add_assoc]
      rw [hts, map_range_split (shiftSeq i d) r s, hpref_eq, htail₁, evalPosNat_append,
        evalPosNat_cons]
      have hd_eq := evalPosNat_map_range_bertrandWeights d (r + 1 + s)
      rw [map_range_split d r s, evalPosNat_append, evalPosNat_cons] at hd_eq
      simp only [List.length_cons, List.length_map, List.length_range] at hd_eq ⊢
      have hstep : shiftSeq i d r * bertrandWeights d s +
          evalPosNat (bertrandWeights d) ((List.range s).map (shiftSeq (i + r + 1) d)) + 1 ≤
          d r * bertrandWeights d s := by
        calc shiftSeq i d r * bertrandWeights d s +
              evalPosNat (bertrandWeights d) ((List.range s).map (shiftSeq (i + r + 1) d)) + 1
            ≤ shiftSeq i d r * bertrandWeights d s + bertrandWeights d s := by omega
          _ = (shiftSeq i d r + 1) * bertrandWeights d s := by ring
          _ ≤ d r * bertrandWeights d s := Nat.mul_le_mul_right _ hdr
      omega

private lemma bertrandWeights_succ_le_mul_of_satisfiesWeakParry {d : ℕ → ℕ}
    (hw : SatisfiesWeakParry d) (r : ℕ) :
    bertrandWeights d (r + 1) ≤ (d 0 + 1) * bertrandWeights d r := by
  have h1 := evalPosNat_map_range_bertrandWeights d (r + 1)
  have hmap : (List.range (r + 1)).map d = d 0 :: (List.range r).map (shiftSeq 1 d) := by
    simpa [shiftSeq_zero] using map_range_succ_shiftSeq_aux d 0 r
  rw [hmap, evalPosNat_cons, List.length_map, List.length_range] at h1
  have h2 := evalPosNat_map_range_shiftSeq_bertrandWeights_le hw r 1
  have hring : (d 0 + 1) * bertrandWeights d r =
      d 0 * bertrandWeights d r + bertrandWeights d r := by ring
  omega

private lemma greedyDigits_le_of_succ_le_mul {U : ℕ → ℕ} (hU : IsWeightSeq U) {c : ℕ}
    (hstep : ∀ r : ℕ, U (r + 1) ≤ (c + 1) * U r) :
    ∀ (k n : ℕ), n < U (k + 1) → ∀ x ∈ greedyDigits U k n, x ≤ c := by
  intro k
  induction k with
  | zero =>
    intro n hn x hx
    simp only [greedyDigits_zero, List.mem_singleton] at hx
    have h1 := hstep 0; have h0 := hU.1
    rw [h0] at h1 hx; omega
  | succ k ih =>
    intro n hn x hx
    simp only [greedyDigits_succ, List.mem_cons] at hx
    rcases hx with rfl | hx_tail
    · have hlt_mul : n < (c + 1) * U (k + 1) := lt_of_lt_of_le hn (hstep (k + 1))
      by_contra hgt
      have hmul := Nat.mul_le_mul_right (U (k + 1)) (show c + 1 ≤ n / U (k + 1) by omega)
      have hdiv := Nat.div_mul_le_self n (U (k + 1)); omega
    · exact ih (n % U (k + 1)) (Nat.mod_lt n (hU.pos (k + 1))) x hx_tail

private lemma isPositionalNat_greedyRep_bertrandWeights {d : ℕ → ℕ} (hd0 : 1 ≤ d 0)
    (hw : SatisfiesWeakParry d) :
    IsPositionalNat (greedyRep (bertrandWeights d) (isWeightSeq_bertrandWeights hd0)) := by
  have hU := isWeightSeq_bertrandWeights hd0
  refine ⟨⟨d 0, fun n x hx ↦ ?_⟩, bertrandWeights d, evalPosNat_greedyRep _ hU⟩
  by_cases hn : n = 0
  · subst hn; simp at hx
  · rw [greedyRep, ite_eq_right hn] at hx
    obtain ⟨_, hlt⟩ := find_weight_bounds hU (Nat.one_le_iff_ne_zero.2 hn)
    exact greedyDigits_le_of_succ_le_mul hU
      (bertrandWeights_succ_le_mul_of_satisfiesWeakParry hw) _ n hlt x hx

/-- Every Bertrand numeration system over `ℕ` (canonical, non-canonical, or trivial) is a positional
numeration system over `ℕ`. -/
theorem isPositionalNat_bertrandSystem {rep : ℕ → List ℕ} (h : IsBertrandSystem rep) :
    IsPositionalNat rep := by
  rcases h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩ | rfl
  · exact isPositionalNat_greedyRep_bertrandWeights (one_le_quasiGreedyBetaOne_zero hβ)
      (satisfiesWeakParry_quasiGreedyBetaOne hβ)
  · exact isPositionalNat_greedyRep_bertrandWeights (one_le_renyiBetaOne_zero hβ)
      (satisfiesStrictParry_renyiBetaOne hβ).satisfiesWeakParry
  · rw [trivialBertrandRep_eq]
    exact isPositionalNat_greedyRep_bertrandWeights (by simp) satisfiesWeakParry_oneZeroSeq

private lemma greedyRep_bertrandWeights_pred {d : ℕ → ℕ} (hd0 : 1 ≤ d 0)
    (hw : SatisfiesWeakParry d) (m : ℕ) :
    greedyRep (bertrandWeights d) (isWeightSeq_bertrandWeights hd0) (bertrandWeights d m - 1) =
      (List.range m).map d := by
  have hU := isWeightSeq_bertrandWeights hd0
  symm
  refine (eq_greedyRep_iff hU).2 ⟨?_, ?_, ?_⟩
  · have h := evalPosNat_map_range_bertrandWeights d m; have hpos := hU.pos m; omega
  · intro tail hcons
    cases m with
    | zero => simp at hcons
    | succ k =>
      have hmap : (List.range (k + 1)).map d = d 0 :: (List.range k).map (shiftSeq 1 d) := by
        simpa [shiftSeq_zero] using map_range_succ_shiftSeq_aux d 0 k
      rw [hmap, List.cons.injEq] at hcons; omega
  · intro i hi
    simp only [List.length_map, List.length_range] at hi ⊢
    rw [drop_map_range_aux]; exact evalPosNat_map_range_shiftSeq_bertrandWeights_le hw (m - i) i

private lemma mem_range_greedyRep_bertrandWeights_iff {d : ℕ → ℕ} (hd0 : 1 ≤ d 0)
    (hw : SatisfiesWeakParry d) {w : List ℕ} :
    w ∈ Set.range (greedyRep (bertrandWeights d) (isWeightSeq_bertrandWeights hd0)) ↔
      (∀ tail, w ≠ 0 :: tail) ∧
        ∀ i : ℕ, i < w.length →
          ¬ List.Lex (· < ·) ((List.range (w.length - i)).map d) (w.drop i) := by
  have hU := isWeightSeq_bertrandWeights hd0
  refine ⟨?_, ?_⟩
  · rintro ⟨N, rfl⟩
    have hprops := (eq_greedyRep_iff hU).1
      (rfl : greedyRep (bertrandWeights d) hU N = greedyRep (bertrandWeights d) hU N)
    refine ⟨hprops.2.1, fun i hi ↦ ?_⟩
    have hm : 1 ≤ (greedyRep (bertrandWeights d) hU N).length - i := by omega
    rw [← greedyRep_bertrandWeights_pred hd0 hw ((greedyRep (bertrandWeights d) hU N).length - i)]
    exact not_lex_greedyRep_pred_drop hU hm N i hi rfl
  · rintro ⟨hlead, hlex⟩
    refine ⟨evalPosNat (bertrandWeights d) w, ((eq_greedyRep_iff hU).2 ⟨rfl, hlead, ?_⟩).symm⟩
    have hsuff : ∀ t : ℕ, 1 ≤ t → t ≤ w.length →
        evalPosNat (bertrandWeights d) (w.drop (w.length - t)) < bertrandWeights d t := by
      intro t ht1 htle
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        have hi : w.length - t < w.length := by omega
        have hlen_sub : w.length - (w.length - t) = t := by omega
        have hnot_lex : ¬ List.Lex (· < ·) ((List.range t).map d) (w.drop (w.length - t)) := by
          simpa [hlen_sub] using hlex (w.length - t) hi
        have hdrop_sub : ∀ j : ℕ, 1 ≤ j → j < t →
            evalPosNat (bertrandWeights d) ((w.drop (w.length - t)).drop j) <
              bertrandWeights d (t - j) := by
          intro j hj1 hjt
          rw [List.drop_drop, show w.length - t + j = w.length - (t - j) by omega]
          exact ih (t - j) (by omega) (by omega) (by omega)
        rcases eq_or_ne (w.drop (w.length - t)) ((List.range t).map d) with heq | hne
        · rw [heq]; have h := evalPosNat_map_range_bertrandWeights d t; omega
        · have hlt_lex : List.Lex (· < ·) (w.drop (w.length - t)) ((List.range t).map d) := by
            by_contra h12; exact hne (Std.Trichotomous.trichotomous _ _ h12 hnot_lex)
          have h1 := evalPosNat_lt_of_lex hU (by simp [hlen_sub]) (by simp) hdrop_sub hlt_lex
          have h2 := evalPosNat_map_range_bertrandWeights d t
          omega
    intro i hi
    simpa [show w.length - (w.length - i) = i by omega] using
      hsuff (w.length - i) (by omega) (by omega)

private lemma lex_append_of_length_eq {l₁ l₂ : List ℕ} (t₁ t₂ : List ℕ)
    (hlen : l₁.length = l₂.length) (hl : List.Lex (· < ·) l₁ l₂) :
    List.Lex (· < ·) (l₁ ++ t₁) (l₂ ++ t₂) := by
  induction l₁ generalizing l₂ with
  | nil => rw [List.length_eq_zero_iff.1 hlen.symm] at hl; cases hl
  | cons x₁ xs₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons x₂ xs₂ =>
      cases hl with
      | rel hlt => exact List.Lex.rel hlt
      | cons hxs => exact List.Lex.cons (ih (by simpa using hlen) hxs)

private lemma not_lex_append_zero_iff (d : ℕ → ℕ) {u : List ℕ} {t : ℕ} (hu : u.length = t) :
    ¬ List.Lex (· < ·) ((List.range (t + 1)).map d) (u ++ [0]) ↔
      ¬ List.Lex (· < ·) ((List.range t).map d) u := by
  rw [List.range_succ, List.map_append, List.map_singleton]
  have hv : ((List.range t).map d).length = u.length := by simp [hu]
  rcases eq_or_ne ((List.range t).map d) u with heq | hne
  · rw [heq]
    refine ⟨fun _ h ↦ _root_.irrefl _ h, fun _ h ↦ ?_⟩
    have hcancel : ∀ (l : List ℕ) (x y : ℕ),
        List.Lex (· < ·) (l ++ [x]) (l ++ [y]) → x < y := by
      intro l x y hl
      induction l with
      | nil => exact (List.lex_singleton_iff x y).1 hl
      | cons _ ls ihl => exact ihl (List.lex_cons_iff.1 hl)
    exact absurd (hcancel u (d t) 0 h) (Nat.not_lt_zero _)
  · refine ⟨fun h hlex ↦ h (lex_append_of_length_eq [d t] [0] hv hlex), fun h hlex ↦ h ?_⟩
    by_contra hnot
    have hrev : List.Lex (· < ·) u ((List.range t).map d) := by
      by_contra h2; exact hne (Std.Trichotomous.trichotomous _ _ hnot h2)
    exact _root_.asymm hlex (lex_append_of_length_eq [0] [d t] hv.symm hrev)

/-- Right-extension by `0` in Bertrand numeration systems: for any Bertrand numeration system `rep`
and any nonempty word `w ≠ []`, `w` represents a natural number if and only if `w ++ [0]` does. -/
theorem bertrandSystem_mem_range_append_zero_iff {rep : ℕ → List ℕ} (h : IsBertrandSystem rep)
    {w : List ℕ} (hw_ne : w ≠ []) :
    w ∈ Set.range rep ↔ w ++ [0] ∈ Set.range rep := by
  have hgen : ∀ {d : ℕ → ℕ} (hd0 : 1 ≤ d 0) (hw : SatisfiesWeakParry d),
      w ∈ Set.range (greedyRep (bertrandWeights d) (isWeightSeq_bertrandWeights hd0)) ↔
        w ++ [0] ∈ Set.range
          (greedyRep (bertrandWeights d) (isWeightSeq_bertrandWeights hd0)) := by
    intro d hd0 hw
    rw [mem_range_greedyRep_bertrandWeights_iff hd0 hw,
      mem_range_greedyRep_bertrandWeights_iff hd0 hw]
    have hlead : (∀ tail, w ≠ 0 :: tail) ↔ ∀ tail, w ++ [0] ≠ 0 :: tail := by
      cases w with
      | nil => contradiction
      | cons c u =>
        simp only [List.cons_append, ne_eq, List.cons.injEq, not_and]
        exact ⟨fun h _ hc ↦ absurd hc (by have := h u; tauto),
          fun h _ hc ↦ absurd hc (by have := h (u ++ [0]); tauto)⟩
    rw [hlead]
    refine and_congr_right fun _ ↦ ⟨fun hsuff i hi ↦ ?_, fun hsuff i hi ↦ ?_⟩
    · simp only [List.length_append, List.length_singleton] at hi ⊢
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi_lt
      · rw [List.drop_left' rfl, show w.length + 1 - w.length = 1 by omega]; simp
      · rw [List.drop_append_of_le_length hi_lt.le,
          show w.length + 1 - i = (w.length - i) + 1 by omega]
        exact (not_lex_append_zero_iff d List.length_drop).2 (hsuff i hi_lt)
    · have h0 := hsuff i (by simp; omega : i < (w ++ [0]).length)
      simp only [List.length_append, List.length_singleton, List.drop_append_of_le_length hi.le,
        show w.length + 1 - i = (w.length - i) + 1 by omega] at h0
      exact (not_lex_append_zero_iff d List.length_drop).1 h0
  rcases h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩ | rfl
  · exact hgen (one_le_quasiGreedyBetaOne_zero hβ) (satisfiesWeakParry_quasiGreedyBetaOne hβ)
  · exact hgen (one_le_renyiBetaOne_zero hβ)
      (satisfiesStrictParry_renyiBetaOne hβ).satisfiesWeakParry
  · rw [trivialBertrandRep_eq]; exact hgen (by simp) satisfiesWeakParry_oneZeroSeq

/-- Prefix coherence of lexicographically greatest representations in Bertrand numeration systems:
for every Bertrand numeration system `rep`, there exist lexicographically greatest representations
`g m ∈ Set.range rep` of every length `m : ℕ` that are all prefixes of one another. -/
theorem bertrandSystem_lexGreatest_prefix {rep : ℕ → List ℕ} (h : IsBertrandSystem rep) :
    ∃ g : ℕ → List ℕ,
      (∀ m : ℕ, g m ∈ Set.range rep ∧ (g m).length = m ∧
        ∀ N : ℕ, (rep N).length = m → ¬ List.Lex (· < ·) (g m) (rep N)) ∧
      ∀ ⦃m₁ m₂ : ℕ⦄, m₁ ≤ m₂ → g m₁ <+: g m₂ := by
  have hgen : ∀ {d : ℕ → ℕ} (hd0 : 1 ≤ d 0) (hw : SatisfiesWeakParry d),
      ∃ g : ℕ → List ℕ,
        (∀ m : ℕ,
          g m ∈ Set.range (greedyRep (bertrandWeights d) (isWeightSeq_bertrandWeights hd0)) ∧
          (g m).length = m ∧
          ∀ N : ℕ, (greedyRep (bertrandWeights d) (isWeightSeq_bertrandWeights hd0) N).length = m →
            ¬ List.Lex (· < ·) (g m)
              (greedyRep (bertrandWeights d) (isWeightSeq_bertrandWeights hd0) N)) ∧
        ∀ ⦃m₁ m₂ : ℕ⦄, m₁ ≤ m₂ → g m₁ <+: g m₂ := by
    intro d hd0 hw
    refine ⟨fun m ↦ (List.range m).map d, ⟨fun m ↦ ?_, fun m₁ m₂ hle ↦ ?_⟩⟩
    · refine ⟨⟨bertrandWeights d m - 1, greedyRep_bertrandWeights_pred hd0 hw m⟩, by simp,
        fun N hlen ↦ ?_⟩
      rcases eq_or_ne m 0 with rfl | hm_ne
      · rw [List.length_eq_zero_iff.1 hlen]; simp
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
        dsimp only
        rw [← greedyRep_bertrandWeights_pred hd0 hw m]
        simpa using not_lex_greedyRep_pred_drop (isWeightSeq_bertrandWeights hd0) hm1 N 0
          (by omega) (by omega)
    · have hm₂ : m₂ = m₁ + (m₂ - m₁) := (Nat.add_sub_of_le hle).symm
      dsimp only
      rw [hm₂, List.range_add, List.map_append]; exact List.prefix_append _ _
  rcases h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩ | rfl
  · exact hgen (one_le_quasiGreedyBetaOne_zero hβ) (satisfiesWeakParry_quasiGreedyBetaOne hβ)
  · exact hgen (one_le_renyiBetaOne_zero hβ)
      (satisfiesStrictParry_renyiBetaOne hβ).satisfiesWeakParry
  · rw [trivialBertrandRep_eq]; exact hgen (by simp) satisfiesWeakParry_oneZeroSeq

end BertrandWeakParry

end Papers.arxiv_2503_04487
