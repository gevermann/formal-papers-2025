module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Barrese, Jennifer Elder, Pamela E.
   Harris, Anthony Simpson, "Enumerating Flat Fubini Rankings", arXiv:2504.06466,
   https://arxiv.org/abs/2504.06466. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2504_06466.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Flat Fubini Ranking Conjectures (`genfunc` and `conj:2`)

Formalization of the two open conjectures for strictly flattened Fubini rankings with runs of
strict ascents in *Enumerating Flat Fubini Rankings* (`arXiv:2504.06466`, Sections 4 and 6), under
standard Lean axioms:

- **Second-order Eulerian numbers (`stirlingDescentCount`, `secondOrderEulerian`)**:
  number of Stirling permutations of order `n` having `k` descents, with exact proof of
  `secondOrderEulerian n 0 = 1` for all `n` (via `canonStirling n`) and small-case
  values `secondOrderEulerian 1 0 = 1`, `secondOrderEulerian 2 0 = 1`,
  `secondOrderEulerian 2 1 = 2`, and `secondOrderEulerian 3 0 = 1`.
- **Generating-function conjecture (`GenFuncLiteral`, `genfunc_literal_disproof`,
  `GenFuncConjecture`)**: formal coefficient extraction `[x^k]` of
  `∑_{m ≥ 0} 2^{-(m+1)} ∏_{i=1}^m (1 + x (1 + x)^i)`, summability for all `k`, exact evaluation at
  `k = 0, 1, 2` (`1, 1, 3`), disproof of the unshifted literal formula `GenFuncLiteral` at
  `k = 2` (`s_2 = 1 ≠ 3`), and statement plus `k = 0, 1, 2` verification of the shifted conjecture
  `GenFuncConjecture` (`s_{k+1} = [x^k] RHS`, OEIS A338793).
- **Max-runs odd conjecture (`Conj2Literal`, `conj2_literal_disproof`, `MaxRunsOddConjecture`)**:
  disproof of the literal paper formula `Conj2Literal` at `j = 1` (`s(3, 0) = 0 ≠ 1`), refutation
  of the LHS-only fix at `j = 1` (`s(3, 2) = 2 ≠ 1`), and statement plus `j = 1` verification of
  the repaired conjecture `MaxRunsOddConjecture` (`s(2j+1, j+1) = ∑_{i<j} E_2(j, i) 2^{i+1}`,
  OEIS A112487).

## Main declarations

- `Papers.«arxiv-2504.06466».stirlingDescentCount`,
  `Papers.«arxiv-2504.06466».secondOrderEulerian`,
  `Papers.«arxiv-2504.06466».secondOrderEulerian_zero`,
  `Papers.«arxiv-2504.06466».secondOrderEulerian_one_zero`,
  `Papers.«arxiv-2504.06466».secondOrderEulerian_two_zero`,
  `Papers.«arxiv-2504.06466».secondOrderEulerian_two_one`,
  `Papers.«arxiv-2504.06466».secondOrderEulerian_three_zero`
- `Papers.«arxiv-2504.06466».genFuncPoly`,
  `Papers.«arxiv-2504.06466».genFuncRHSCoeff`,
  `Papers.«arxiv-2504.06466».summable_genFuncRHSCoeff`,
  `Papers.«arxiv-2504.06466».genFuncRHSCoeff_zero`,
  `Papers.«arxiv-2504.06466».genFuncRHSCoeff_one`,
  `Papers.«arxiv-2504.06466».genFuncRHSCoeff_two`
- `Papers.«arxiv-2504.06466».GenFuncLiteral`,
  `Papers.«arxiv-2504.06466».genfunc_literal_disproof`,
  `Papers.«arxiv-2504.06466».GenFuncConjecture`,
  `Papers.«arxiv-2504.06466».genFuncConjecture_at_zero`,
  `Papers.«arxiv-2504.06466».genFuncConjecture_at_one`,
  `Papers.«arxiv-2504.06466».genFuncConjecture_at_two`
- `Papers.«arxiv-2504.06466».Conj2Literal`,
  `Papers.«arxiv-2504.06466».conj2_literal_disproof`,
  `Papers.«arxiv-2504.06466».conj2_lhs_only_repair_false`,
  `Papers.«arxiv-2504.06466».MaxRunsOddConjecture`,
  `Papers.«arxiv-2504.06466».maxRunsOddConjecture_at_one`

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`):
- Conjecture `\ref{genfunc}` (`article.tex:809–816`, `1081–1089`): `genFuncPoly`,
  `genFuncRHSCoeff`, `GenFuncLiteral`, `genfunc_literal_disproof`, `GenFuncConjecture`.
- Conjecture `\ref{conj:2}` and Table 2 (`article.tex:828–868`, `1093–1097`):
  `stirlingDescentCount`, `secondOrderEulerian`, `Conj2Literal`, `conj2_literal_disproof`,
  `MaxRunsOddConjecture`.

## Formalization notes

Both literal conjecture statements in `article.tex` have index typos and are refuted alongside
their corrected forms matching the OEIS sequences cited in the paper:
- Conjecture `\ref{genfunc}` (`article.tex:815`, `1086`): the literal power series aligns
  `s_k = |\flatruns(\FR_k)|` with `[x^k]` (`GenFuncLiteral`, false at `k = 2` since `s_2 = 1 ≠ 3`),
  whereas OEIS A338793 corresponds to the index-shifted series `s_{k+1}` (`GenFuncConjecture`).
- Conjecture `\ref{conj:2}` (`article.tex:862`, `1096`): the literal formula equates
  `s(2j+1, j-1)` with `∑_{i=0}^{j-1} E_2(2j+1, i) 2^i` (`Conj2Literal`, false at `j = 1` since
  `s(3, 0) = 0 ≠ 1`), and even replacing `j - 1` by `j + 1` alone fails at `j = 1` (`2 ≠ 1`);
  Table 2 and OEIS A112487 match `s(2j+1, j+1) = ∑_{i=0}^{j-1} E_2(j, i) 2^{i+1}`
  (`MaxRunsOddConjecture`).
-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Second-order Eulerian numbers -/

section SecondOrderEulerian

/-- A Stirling permutation of order `n`: a function `w : Fin (2 * n) → Fin n` in which each value
`v : Fin n` appears exactly twice and every entry strictly between the two occurrences of `v` is
at least `v`. -/
@[ext]
structure StirlingPermutation (n : ℕ) where
  /-- Underlying word `Fin (2 * n) → Fin n`. -/
  toFun : Fin (2 * n) → Fin n
  /-- Each value `v : Fin n` occurs exactly twice. -/
  count_eq_two : ∀ v : Fin n, (Finset.univ.filter fun i ↦ toFun i = v).card = 2
  /-- Entries between two equal values are at least that value. -/
  between_ge : ∀ i j k : Fin (2 * n), i < j → j < k → toFun i = toFun k → toFun i ≤ toFun j

instance {n : ℕ} : CoeFun (StirlingPermutation n) (fun _ ↦ Fin (2 * n) → Fin n) :=
  ⟨StirlingPermutation.toFun⟩

instance {n : ℕ} : DecidableEq (StirlingPermutation n) := fun a b ↦
  decidable_of_iff (a.toFun = b.toFun)
    ⟨fun h ↦ StirlingPermutation.ext h, congrArg StirlingPermutation.toFun⟩

def stirlingEquivSubtype (n : ℕ) :
    StirlingPermutation n ≃
      {f : Fin (2 * n) → Fin n //
        (∀ v : Fin n, (Finset.univ.filter fun i ↦ f i = v).card = 2) ∧
        (∀ i j k : Fin (2 * n), i < j → j < k → f i = f k → f i ≤ f j)} where
  toFun w := ⟨w.toFun, w.count_eq_two, w.between_ge⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {n : ℕ} : Fintype (StirlingPermutation n) :=
  Fintype.ofEquiv _ (stirlingEquivSubtype n).symm

/-- The canonical monotone Stirling permutation `(0, 0, 1, 1, ..., n - 1, n - 1)` of order `n`. -/
@[expose] def canonStirling (n : ℕ) : StirlingPermutation n where
  toFun i := ⟨i.1 / 2, by omega⟩
  count_eq_two v := by
    have hset : (Finset.univ.filter fun i : Fin (2 * n) ↦
        (⟨i.1 / 2, by omega⟩ : Fin n) = v) =
        {⟨2 * v.1, by omega⟩, ⟨2 * v.1 + 1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, Finset.card_pair]
    intro h
    simp only [Fin.ext_iff] at h
    omega
  between_ge i j _ hij _ _ := by
    change i.1 / 2 ≤ j.1 / 2
    exact Nat.div_le_div_right (Fin.lt_def.mp hij).le

/-- Entrywise formula for `canonStirling n`. -/
theorem canonStirling_apply {n : ℕ} (i : Fin (2 * n)) :
    (canonStirling n i : ℕ) = i.1 / 2 := rfl

/-- Number of descents in a Stirling permutation `w : StirlingPermutation n`, i.e.,
indices `i : Fin (2 * n)` with `i + 1 < 2 * n` and `w (i + 1) < w i`. -/
def stirlingDescentCount {n : ℕ} (w : StirlingPermutation n) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦
    (if h : i.1 + 1 < 2 * n then decide (w ⟨i.1 + 1, h⟩ < w i) else false) = true).card

/-- Unfolding identity for `stirlingDescentCount` via consecutive index pairs. -/
theorem stirlingDescentCount_def {n : ℕ} (w : StirlingPermutation n) :
    stirlingDescentCount w =
      (Finset.univ.filter fun i : Fin (2 * n) ↦
        ∃ j : Fin (2 * n), j.1 = i.1 + 1 ∧ w j < w i).card := by
  unfold stirlingDescentCount
  refine congrArg Finset.card ?_
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : i.1 + 1 < 2 * n
  · simp only [h, ↓reduceDIte, decide_eq_true_eq]
    constructor
    · intro hlt
      exact ⟨⟨i.1 + 1, h⟩, rfl, hlt⟩
    · rintro ⟨j, hj, hlt⟩
      have hjeq : j = ⟨i.1 + 1, h⟩ := Fin.ext hj
      simpa [hjeq] using hlt
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj _
    exact h (hj ▸ j.isLt)

/-- Dependent-bound characterization of `stirlingDescentCount`. -/
theorem stirlingDescentCount_eq_dite {n : ℕ} (w : StirlingPermutation n) :
    stirlingDescentCount w =
      (Finset.univ.filter fun i : Fin (2 * n) ↦
        (if h : i.1 + 1 < 2 * n then decide (w ⟨i.1 + 1, h⟩ < w i) else false) = true).card := by
  unfold stirlingDescentCount; rfl

/-- Second-order Eulerian number `E₂(n, k)`: the number of Stirling permutations of order `n`
with exactly `k` descents. -/
def secondOrderEulerian (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : StirlingPermutation n ↦
    stirlingDescentCount w = k).card

/-- Unfolding identity for `secondOrderEulerian`. -/
theorem secondOrderEulerian_def (n k : ℕ) :
    secondOrderEulerian n k =
      (Finset.univ.filter fun w : StirlingPermutation n ↦
        stirlingDescentCount w = k).card := by
  unfold secondOrderEulerian; rfl

private theorem stirlingDescentCount_eq_zero_iff_forall {n : ℕ}
    (w : StirlingPermutation n) :
    stirlingDescentCount w = 0 ↔
      ∀ i : Fin (2 * n), ∀ h : i.1 + 1 < 2 * n, w i ≤ w ⟨i.1 + 1, h⟩ := by
  rw [stirlingDescentCount_eq_dite, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i hi
    have hnot := h (Finset.mem_univ i)
    simp only [hi, ↓reduceDIte, decide_eq_true_eq, not_lt] at hnot
    exact hnot
  · intro h i _
    by_cases hi : i.1 + 1 < 2 * n
    · simp only [hi, ↓reduceDIte, decide_eq_true_eq, not_lt]
      exact h i hi
    · simp [hi]

private theorem monotone_of_stirlingDescentCount_eq_zero {n : ℕ}
    {w : StirlingPermutation n} (hw : stirlingDescentCount w = 0) :
    Monotone (w : Fin (2 * n) → Fin n) := by
  have hadj := (stirlingDescentCount_eq_zero_iff_forall w).mp hw
  suffices hstep : ∀ d : ℕ, ∀ i j : Fin (2 * n), i ≤ j → j.1 - i.1 = d → w i ≤ w j from
    fun i j hij ↦ hstep (j.1 - i.1) i j hij rfl
  intro d
  induction d with
  | zero =>
    intro i j hij hd
    have hij' : i = j := Fin.ext (by
      have : i.1 ≤ j.1 := hij
      omega)
    subst hij'
    exact le_rfl
  | succ d ih =>
    intro i j hij hd
    have hi1 : i.1 + 1 < 2 * n := by
      have : i.1 ≤ j.1 := hij
      have hj : j.1 < 2 * n := j.isLt
      omega
    let i' : Fin (2 * n) := ⟨i.1 + 1, hi1⟩
    have hii' : w i ≤ w i' := hadj i hi1
    have hi'j : i' ≤ j := by
      change i.1 + 1 ≤ j.1
      have : i.1 ≤ j.1 := hij
      omega
    have hd' : j.1 - i'.1 = d := by
      change j.1 - (i.1 + 1) = d
      have : i.1 ≤ j.1 := hij
      omega
    exact hii'.trans (ih i' j hi'j hd')

private theorem card_fin_filter_lt (M k : ℕ) (hk : k ≤ M) :
    (Finset.univ.filter fun i : Fin M ↦ i.1 < k).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr hi
  · rw [Finset.mem_range] at hm
    exact ⟨⟨m, hm.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩

private theorem downward_closed_fin_eq_filter_lt {M : ℕ} (S : Finset (Fin M))
    (hS : ∀ {a b : Fin M}, a < b → b ∈ S → a ∈ S) :
    S = Finset.univ.filter fun i : Fin M ↦ i.1 < S.card := by
  let T : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ i.1 < S.card
  have hsub : S ⊆ T := by
    intro b hb
    have hIic : Finset.Iic b ⊆ S := by
      intro a ha
      rw [Finset.mem_Iic] at ha
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact hb
      · exact hS hlt hb
    have hcard : b.1 + 1 ≤ S.card := by
      simpa [Fin.card_Iic] using Finset.card_le_card hIic
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcard⟩
  have hcardT : T.card = S.card := by
    have hle : S.card ≤ M := by
      simpa using Finset.card_le_univ S
    exact card_fin_filter_lt M S.card hle
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcardT])

/-- A Stirling permutation of order `n` has `0` descents if and only if it equals
`canonStirling n`. -/
theorem stirlingDescentCount_eq_zero_iff {n : ℕ} (w : StirlingPermutation n) :
    stirlingDescentCount w = 0 ↔ w = canonStirling n := by
  constructor
  · intro hw
    have hmono := monotone_of_stirlingDescentCount_eq_zero hw
    have hmem_iff : ∀ v : ℕ, v ≤ n → ∀ i : Fin (2 * n), (w i).1 < v ↔ i.1 < 2 * v := by
      intro v hv i
      let S : Finset (Fin (2 * n)) := Finset.univ.filter fun j : Fin (2 * n) ↦ (w j).1 < v
      have hdown : ∀ {a b : Fin (2 * n)}, a < b → b ∈ S → a ∈ S := by
        intro a b hab hb
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact lt_of_le_of_lt (hmono hab.le) hb
      have hScard : S.card = 2 * v := by
        let U : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.1 < v
        have hS_eq : S = U.biUnion fun u ↦ Finset.univ.filter fun j : Fin (2 * n) ↦ w j = u := by
          ext j
          simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro hj
            exact ⟨w j, hj, rfl⟩
          · rintro ⟨u, hu, rfl⟩
            exact hu
        rw [hS_eq, Finset.card_biUnion]
        · have hU : U.card = v := card_fin_filter_lt n v hv
          simp [w.count_eq_two, Finset.sum_const, smul_eq_mul, hU, mul_comm]
        · intro u₁ _ u₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_filter]
          intro j _ h1 h2
          exact hne (h1.symm.trans h2)
      have hSeq := downward_closed_fin_eq_filter_lt S hdown
      rw [hScard] at hSeq
      have hiS : i ∈ S ↔ i ∈ Finset.univ.filter fun j : Fin (2 * n) ↦ j.1 < 2 * v := by
        rw [hSeq]
      simpa [S] using hiS
    refine StirlingPermutation.ext (funext fun i ↦ Fin.ext ?_)
    rw [canonStirling_apply]
    have hlt1 : ¬ (w i).1 < (w i).1 := lt_irrefl _
    have h1 : 2 * (w i).1 ≤ i.1 := by
      have hnot := mt (hmem_iff (w i).1 (w i).isLt.le i).mpr hlt1
      omega
    have h2 : i.1 < 2 * ((w i).1 + 1) :=
      (hmem_iff ((w i).1 + 1) (w i).isLt i).mp (Nat.lt_succ_self _)
    change (w i).1 = i.1 / 2
    omega
  · rintro rfl
    rw [stirlingDescentCount_eq_zero_iff_forall]
    intro i hi
    rw [Fin.le_def, canonStirling_apply, canonStirling_apply]
    exact Nat.div_le_div_right (Nat.le_succ _)

/-- For every order `n`, there is a unique Stirling permutation with `0` descents, so
`secondOrderEulerian n 0 = 1`. -/
theorem secondOrderEulerian_zero (n : ℕ) : secondOrderEulerian n 0 = 1 := by
  rw [secondOrderEulerian_def]
  have hfilt : (Finset.univ.filter fun w : StirlingPermutation n ↦
      stirlingDescentCount w = 0) = {canonStirling n} := by
    ext w
    simp [stirlingDescentCount_eq_zero_iff]
  rw [hfilt, Finset.card_singleton]

/-- Verification of `E₂(1, 0) = 1`. -/
theorem secondOrderEulerian_one_zero : secondOrderEulerian 1 0 = 1 :=
  secondOrderEulerian_zero 1

/-- Verification of `E₂(2, 0) = 1`. -/
theorem secondOrderEulerian_two_zero : secondOrderEulerian 2 0 = 1 :=
  secondOrderEulerian_zero 2

/-- Verification of `E₂(2, 1) = 2`. -/
theorem secondOrderEulerian_two_one : secondOrderEulerian 2 1 = 2 := by
  rw [secondOrderEulerian_def]
  have hcard :
      (Finset.univ.filter fun w : StirlingPermutation 2 ↦
        stirlingDescentCount w = 1).card =
      (Finset.univ.filter fun f : Fin 4 → Fin 2 ↦
        (∀ v : Fin 2, (Finset.univ.filter fun i ↦ f i = v).card = 2) ∧
        (∀ i j k : Fin 4, i < j → j < k → f i = f k → f i ≤ f j) ∧
        (Finset.univ.filter fun i : Fin 4 ↦
          (if h : i.1 + 1 < 4 then decide (f ⟨i.1 + 1, h⟩ < f i) else false) =
            true).card = 1).card := by
    refine Finset.card_bij (fun w _ ↦ w.toFun) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨w.count_eq_two, w.between_ge, hw⟩
    · intro w₁ _ w₂ _ h
      exact StirlingPermutation.ext h
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact ⟨⟨f, hf.1, hf.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.2⟩, rfl⟩
  rw [hcard]
  decide

/-- Verification of `E₂(3, 0) = 1`. -/
theorem secondOrderEulerian_three_zero : secondOrderEulerian 3 0 = 1 :=
  secondOrderEulerian_zero 3

end SecondOrderEulerian

/-! ### Conjecture `\ref{genfunc}`: generating-function coefficients and literal disproof -/

section GenFunc

/-- Partial polynomial product `∏_{i=1}^m (1 + x (1 + x)^i)`. -/
noncomputable def genFuncPoly (m : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.Icc 1 m, (1 + Polynomial.X * (1 + Polynomial.X) ^ i)

/-- Unfolding identity for `genFuncPoly`. -/
theorem genFuncPoly_def (m : ℕ) :
    genFuncPoly m = ∏ i ∈ Finset.Icc 1 m, (1 + Polynomial.X * (1 + Polynomial.X) ^ i) := by
  unfold genFuncPoly; rfl

/-- Formal coefficient `[x^k]` of the right-hand side series
`∑_{m ≥ 0} 2^{-(m+1)} ∏_{i=1}^m (1 + x (1 + x)^i)`. -/
noncomputable def genFuncRHSCoeff (k : ℕ) : ℝ :=
  ∑' m : ℕ, (genFuncPoly m).coeff k / (2 : ℝ) ^ (m + 1)

/-- Unfolding identity for `genFuncRHSCoeff`. -/
theorem genFuncRHSCoeff_def (k : ℕ) :
    genFuncRHSCoeff k = ∑' m : ℕ, (genFuncPoly m).coeff k / (2 : ℝ) ^ (m + 1) := by
  unfold genFuncRHSCoeff; rfl

private theorem genFuncPoly_zero : genFuncPoly 0 = 1 := by
  rw [genFuncPoly_def]
  simp

private theorem genFuncPoly_succ (m : ℕ) :
    genFuncPoly (m + 1) = genFuncPoly m * (1 + Polynomial.X * (1 + Polynomial.X) ^ (m + 1)) := by
  rw [genFuncPoly_def, genFuncPoly_def, Finset.prod_Icc_succ_top (by omega)]

private theorem coeff_factor_zero (i : ℕ) :
    ((1 : Polynomial ℝ) + Polynomial.X * (1 + Polynomial.X) ^ i).coeff 0 = 1 := by
  simp

private theorem coeff_factor_succ (i d : ℕ) :
    ((1 : Polynomial ℝ) + Polynomial.X * (1 + Polynomial.X) ^ i).coeff (d + 1) =
      (i.choose d : ℝ) := by
  rw [Polynomial.coeff_add, Polynomial.coeff_one]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
    Polynomial.coeff_X_mul]
  simpa using Polynomial.coeff_one_add_X_pow ℝ i d

private theorem coeff_genFuncPoly_succ (m k : ℕ) :
    (genFuncPoly (m + 1)).coeff k =
      (genFuncPoly m).coeff k +
        ∑ j ∈ Finset.range k, (genFuncPoly m).coeff j * ((m + 1).choose (k - 1 - j) : ℝ) := by
  rw [genFuncPoly_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [Nat.sub_self, coeff_factor_zero, mul_one, add_comm]
  refine congrArg ((genFuncPoly m).coeff k + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hjk : j < k := Finset.mem_range.mp hj
  have hsub : k - j = (k - 1 - j) + 1 := by omega
  rw [hsub, coeff_factor_succ]

private theorem coeff_genFuncPoly_nonneg (m k : ℕ) : 0 ≤ (genFuncPoly m).coeff k := by
  induction m generalizing k with
  | zero =>
    rw [genFuncPoly_zero, Polynomial.coeff_one]
    split_ifs <;> positivity
  | succ m ih =>
    rw [coeff_genFuncPoly_succ]
    refine add_nonneg (ih k) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ih j) ?_)
    positivity

private theorem coeff_genFuncPoly_zero (m : ℕ) : (genFuncPoly m).coeff 0 = 1 := by
  induction m with
  | zero => simp [genFuncPoly_zero]
  | succ m ih => simp [coeff_genFuncPoly_succ, ih]

private theorem coeff_genFuncPoly_one (m : ℕ) : (genFuncPoly m).coeff 1 = (m : ℝ) := by
  induction m with
  | zero => simp [genFuncPoly_zero, Polynomial.coeff_one]
  | succ m ih =>
    rw [coeff_genFuncPoly_succ, ih]
    simp [coeff_genFuncPoly_zero]

private theorem coeff_genFuncPoly_two (m : ℕ) : (genFuncPoly m).coeff 2 = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp [genFuncPoly_zero, Polynomial.coeff_one]
  | succ m ih =>
    rw [coeff_genFuncPoly_succ, ih]
    simp [Finset.sum_range_succ, coeff_genFuncPoly_zero, coeff_genFuncPoly_one]
    ring

private theorem coeff_genFuncPoly_poly_bound :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ j ≤ k, ∀ m : ℕ, (genFuncPoly m).coeff j ≤ C * ((m : ℝ) + 1) ^ (2 * j) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun j hj m ↦ ?_⟩
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    simp [coeff_genFuncPoly_zero]
  | succ k ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨C * ((k : ℝ) + 1), by positivity, fun j hj m ↦ ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rcases eq_or_lt_of_le hj with rfl | hjk
    · have hd_step : ∀ m' : ℕ, m' < m →
          (genFuncPoly (m' + 1)).coeff (k + 1) - (genFuncPoly m').coeff (k + 1) ≤
            C * ((k : ℝ) + 1) * ((m : ℝ) + 1) ^ (2 * k) := by
        intro m' hm'
        rw [coeff_genFuncPoly_succ, add_sub_cancel_left]
        have hm'm : (m' : ℝ) + 1 ≤ (m : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ hm'.le
        have hterm : ∀ i ∈ Finset.range (k + 1),
            (genFuncPoly m').coeff i * ((m' + 1).choose (k - i) : ℝ) ≤
              C * ((m : ℝ) + 1) ^ (2 * k) := by
          intro i hi
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hci := hC i hik m'
          have hch : ((m' + 1).choose (k - i) : ℝ) ≤ ((m' : ℝ) + 1) ^ (k - i) := by
            exact_mod_cast Nat.choose_le_pow (m' + 1) (k - i)
          have hmul : (genFuncPoly m').coeff i * ((m' + 1).choose (k - i) : ℝ) ≤
              (C * ((m' : ℝ) + 1) ^ (2 * i)) * ((m' : ℝ) + 1) ^ (k - i) :=
            mul_le_mul hci hch (by positivity) (by positivity)
          refine hmul.trans ?_
          rw [mul_assoc, ← pow_add]
          have hexp : 2 * i + (k - i) ≤ 2 * k := by omega
          have hpow1 : ((m' : ℝ) + 1) ^ (2 * i + (k - i)) ≤ ((m' : ℝ) + 1) ^ (2 * k) :=
            pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m']) hexp
          have hpow2 : ((m' : ℝ) + 1) ^ (2 * k) ≤ ((m : ℝ) + 1) ^ (2 * k) :=
            pow_le_pow_left₀ (by positivity) hm'm (2 * k)
          exact mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hC0
        calc
          ∑ i ∈ Finset.range (k + 1),
              (genFuncPoly m').coeff i * ((m' + 1).choose (k + 1 - 1 - i) : ℝ)
              = ∑ i ∈ Finset.range (k + 1),
                  (genFuncPoly m').coeff i * ((m' + 1).choose (k - i) : ℝ) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp
          _ ≤ ∑ _i ∈ Finset.range (k + 1), C * ((m : ℝ) + 1) ^ (2 * k) :=
                Finset.sum_le_sum hterm
          _ = C * ((k : ℝ) + 1) * ((m : ℝ) + 1) ^ (2 * k) := by
                simp [Finset.sum_const, nsmul_eq_mul]
                ring
      have htele : (genFuncPoly m).coeff (k + 1) =
          ∑ m' ∈ Finset.range m,
            ((genFuncPoly (m' + 1)).coeff (k + 1) - (genFuncPoly m').coeff (k + 1)) := by
        rw [Finset.sum_range_sub (fun n ↦ (genFuncPoly n).coeff (k + 1))]
        simp [genFuncPoly_zero, Polynomial.coeff_one]
      rw [htele]
      have hsum_le :
          ∑ m' ∈ Finset.range m,
            ((genFuncPoly (m' + 1)).coeff (k + 1) - (genFuncPoly m').coeff (k + 1)) ≤
              ∑ _m' ∈ Finset.range m, C * ((k : ℝ) + 1) * ((m : ℝ) + 1) ^ (2 * k) :=
        Finset.sum_le_sum fun m' hm' ↦ hd_step m' (Finset.mem_range.mp hm')
      refine hsum_le.trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hm_le : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc
        (m : ℝ) * (C * ((k : ℝ) + 1) * ((m : ℝ) + 1) ^ (2 * k))
            = C * ((k : ℝ) + 1) * ((m : ℝ) * ((m : ℝ) + 1) ^ (2 * k)) := by ring
        _ ≤ C * ((k : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ (2 * k)) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hm_le (by positivity)) (by positivity)
        _ = C * ((k : ℝ) + 1) * ((m : ℝ) + 1) ^ (2 * (k + 1)) := by
              rw [← pow_add]
              ring_nf
    · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hjk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        (genFuncPoly m).coeff j ≤ C * ((m : ℝ) + 1) ^ (2 * j) := hC j hjk' m
        _ ≤ C * ((k : ℝ) + 1) * ((m : ℝ) + 1) ^ (2 * j) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (by positivity) hk1) hC0

private theorem summable_succ_pow_div_two (d : ℕ) :
    Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ d / (2 : ℝ) ^ (m + 1) := by
  let f : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ d / (2 : ℝ) ^ (m + 1)
  have hf_ne : ∀ᶠ m in Filter.atTop, f m ≠ 0 := by
    refine Filter.Eventually.of_forall fun m ↦ ?_
    positivity
  have hadd1 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlim1 : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2) / ((m : ℝ) + 1)) Filter.atTop
      (nhds 1) := by
    have hdiv : (fun m : ℕ ↦ ((m : ℝ) + 2) / ((m : ℝ) + 1)) =
        fun m : ℕ ↦ 1 + ((m : ℝ) + 1)⁻¹ := by
      ext m
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm]
      ring
    rw [hdiv]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hadd1)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ ‖f (m + 1)‖ / ‖f m‖) Filter.atTop
      (nhds (1 / 2 : ℝ)) := by
    have hratio : (fun m : ℕ ↦ ‖f (m + 1)‖ / ‖f m‖) =
        fun m : ℕ ↦ (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ d / 2 := by
      ext m
      have hf0 : 0 ≤ f m := by positivity
      have hf1 : 0 ≤ f (m + 1) := by positivity
      rw [Real.norm_of_nonneg hf1, Real.norm_of_nonneg hf0]
      simp only [f, Nat.cast_add, Nat.cast_one]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring, pow_succ, div_pow]
      field_simp [hm1]
    rw [hratio]
    simpa using (hlim1.pow d).div_const 2
  exact summable_of_ratio_test_tendsto_lt_one (by norm_num) hf_ne hlim

/-- For every `k : ℕ`, the series defining `genFuncRHSCoeff k` is summable. -/
theorem summable_genFuncRHSCoeff (k : ℕ) :
    Summable fun m : ℕ ↦ (genFuncPoly m).coeff k / (2 : ℝ) ^ (m + 1) := by
  obtain ⟨C, hC0, hC⟩ := coeff_genFuncPoly_poly_bound k
  have hdom : Summable fun m : ℕ ↦ C * (((m : ℝ) + 1) ^ (2 * k) / (2 : ℝ) ^ (m + 1)) :=
    (summable_succ_pow_div_two (2 * k)).mul_left C
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hdom
  · exact div_nonneg (coeff_genFuncPoly_nonneg m k) (by positivity)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hC k le_rfl m) (by positivity)

private theorem summable_natCast_div_two :
    Summable fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ (m + 1) := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    (summable_succ_pow_div_two 1)
  have hm : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 1 := by linarith
  exact div_le_div_of_nonneg_right hm (by positivity)

private theorem summable_natCast_sq_div_two :
    Summable fun m : ℕ ↦ (m : ℝ) ^ 2 / (2 : ℝ) ^ (m + 1) := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    (summable_succ_pow_div_two 2)
  have hm : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  exact div_le_div_of_nonneg_right hm (by positivity)

private theorem tsum_one_div_two : (∑' m : ℕ, (1 : ℝ) / (2 : ℝ) ^ (m + 1)) = 1 := by
  have h : (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (m + 1)) = fun m : ℕ ↦ (1 : ℝ) / 2 / 2 ^ m := by
    ext m
    rw [pow_succ']
    ring
  rw [h, tsum_geometric_two' 1]

private theorem tsum_natCast_div_two : (∑' m : ℕ, (m : ℝ) / (2 : ℝ) ^ (m + 1)) = 1 := by
  have hS0 : Summable fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (m + 1) := by
    simpa using summable_succ_pow_div_two 0
  have hS1 := summable_natCast_div_two
  have hshift := hS1.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_div, zero_add] at hshift
  have hexp : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1 + 1)) =
      fun m : ℕ ↦ (1 / 2 : ℝ) * ((m : ℝ) / (2 : ℝ) ^ (m + 1) + 1 / (2 : ℝ) ^ (m + 1)) := by
    ext m
    push_cast
    rw [pow_succ']
    ring
  rw [hexp, tsum_mul_left, hS1.tsum_add hS0, tsum_one_div_two] at hshift
  linarith

private theorem tsum_natCast_sq_div_two :
    (∑' m : ℕ, (m : ℝ) ^ 2 / (2 : ℝ) ^ (m + 1)) = 3 := by
  have hS0 : Summable fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (m + 1) := by
    simpa using summable_succ_pow_div_two 0
  have hS1 := summable_natCast_div_two
  have hS2 := summable_natCast_sq_div_two
  have hS1_two : Summable fun m : ℕ ↦ (2 : ℝ) * ((m : ℝ) / (2 : ℝ) ^ (m + 1)) :=
    hS1.mul_left 2
  have hshift := hS2.tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    zero_add] at hshift
  have hexp : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (m + 1 + 1)) =
      fun m : ℕ ↦ (1 / 2 : ℝ) * ((m : ℝ) ^ 2 / (2 : ℝ) ^ (m + 1) +
        ((2 : ℝ) * ((m : ℝ) / (2 : ℝ) ^ (m + 1)) + (1 : ℝ) / (2 : ℝ) ^ (m + 1))) := by
    ext m
    push_cast
    rw [pow_succ']
    ring
  rw [hexp, tsum_mul_left, hS2.tsum_add (hS1_two.add hS0), hS1_two.tsum_add hS0,
    tsum_mul_left, tsum_natCast_div_two, tsum_one_div_two] at hshift
  linarith

/-- Exact value `[x^0] RHS = 1`. -/
theorem genFuncRHSCoeff_zero : genFuncRHSCoeff 0 = 1 := by
  rw [genFuncRHSCoeff_def]
  simp_rw [coeff_genFuncPoly_zero]
  exact tsum_one_div_two

/-- Exact value `[x^1] RHS = 1`. -/
theorem genFuncRHSCoeff_one : genFuncRHSCoeff 1 = 1 := by
  rw [genFuncRHSCoeff_def]
  simp_rw [coeff_genFuncPoly_one]
  exact tsum_natCast_div_two

/-- Exact value `[x^2] RHS = 3`. -/
theorem genFuncRHSCoeff_two : genFuncRHSCoeff 2 = 3 := by
  rw [genFuncRHSCoeff_def]
  simp_rw [coeff_genFuncPoly_two]
  exact tsum_natCast_sq_div_two

/-- Literal formal-power-series statement of the generating-function conjecture:
`|\flatruns(\FR_k)| = [x^k] ∑_{m ≥ 0} 2^{-(m+1)} ∏_{i=1}^m (1 + x (1 + x)^i)` for all `k : ℕ`. -/
def GenFuncLiteral : Prop :=
  ∀ k : ℕ, ((flatRunsFR k).card : ℝ) = genFuncRHSCoeff k

/-- Unfolding equivalence for `GenFuncLiteral`. -/
theorem genFuncLiteral_iff :
    GenFuncLiteral ↔ ∀ k : ℕ, ((flatRunsFR k).card : ℝ) = genFuncRHSCoeff k :=
  Iff.rfl

/-- Faithful shifted generating-function conjecture matching OEIS A338793:
`|\flatruns(\FR_{k+1})| = [x^k] ∑_{m ≥ 0} 2^{-(m+1)} ∏_{i=1}^m (1 + x (1 + x)^i)` for all `k`.
-/
def GenFuncConjecture : Prop :=
  ∀ k : ℕ, ((flatRunsFR (k + 1)).card : ℝ) = genFuncRHSCoeff k

/-- Unfolding equivalence for `GenFuncConjecture`. -/
theorem genFuncConjecture_iff :
    GenFuncConjecture ↔ ∀ k : ℕ, ((flatRunsFR (k + 1)).card : ℝ) = genFuncRHSCoeff k :=
  Iff.rfl

private def splitWord {α : Type*} (r : α → α → Prop) [DecidableRel r] :
    List α → List (List α)
  | [] => []
  | [x] => [[x]]
  | x :: y :: xs =>
    match splitWord r (y :: xs) with
    | [] => [[x]]
    | run :: runs => if r x y then (x :: run) :: runs else [x] :: run :: runs

private theorem splitByRel_eq_splitWord {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (w : List α) : splitByRel r w = splitWord r w := by
  induction w with
  | nil => simp [splitWord]
  | cons x xs ih =>
    cases xs with
    | nil => simp [splitWord]
    | cons y ys =>
      rw [splitByRel_cons_cons, ih]
      rfl

private def wordOfFun {n : ℕ} (r : Fin n → Fin n) : List ℕ :=
  List.ofFn fun i ↦ (r i : ℕ) + 1

private theorem toWord_eq_wordOfFun {n : ℕ} (r : Fin n → Fin n) :
    toWord r = wordOfFun r := by
  rw [toWord_def]
  rfl

private theorem flatRunsFR_eq_filter (n : ℕ) :
    flatRunsFR n =
      Finset.univ.filter fun r : Fin n → Fin n ↦
        (∀ x ∈ wordOfFun r,
          1 ≤ x ∧ x ≤ (wordOfFun r).length ∧
            ((wordOfFun r).filter (· < x)).length = x - 1) ∧
        ((splitWord (· < ·) (wordOfFun r)).filterMap List.head?).Pairwise (· < ·) := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_flatRunsFR,
    isFubiniRanking_iff_isFubiniWord_toWord, isFubiniWord_def, isFlattenedAscent_iff,
    ascentLeadingTerms_def, leadingTermsByRel_def, splitByRel_eq_splitWord, toWord_eq_wordOfFun]

private theorem flatRunsFRk_eq_filter (n k : ℕ) :
    flatRunsFRk n k =
      Finset.univ.filter fun r : Fin n → Fin n ↦
        (∀ x ∈ wordOfFun r,
          1 ≤ x ∧ x ≤ (wordOfFun r).length ∧
            ((wordOfFun r).filter (· < x)).length = x - 1) ∧
        ((splitWord (· < ·) (wordOfFun r)).filterMap List.head?).Pairwise (· < ·) ∧
        (splitWord (· < ·) (wordOfFun r)).length = k := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_flatRunsFRk,
    isFubiniRanking_iff_isFubiniWord_toWord, isFubiniWord_def, isFlattenedAscent_iff,
    ascentLeadingTerms_def, leadingTermsByRel_def, ascentRunCount_def, ascentRuns_def,
    splitByRel_eq_splitWord, toWord_eq_wordOfFun]

/-- Exact counts `|\flatruns(\FR_n)|` for `n = 0, 1, 2, 3`. -/
theorem card_flatRunsFR_le_three :
    (flatRunsFR 0).card = 1 ∧ (flatRunsFR 1).card = 1 ∧
      (flatRunsFR 2).card = 1 ∧ (flatRunsFR 3).card = 3 := by
  simp only [flatRunsFR_eq_filter]
  decide

/-- Disproof of the literal generating-function conjecture `GenFuncLiteral` at `k = 2`, since
`|\flatruns(\FR_2)| = 1` whereas `[x^2] RHS = 3`. -/
theorem genfunc_literal_disproof : ¬ GenFuncLiteral := by
  intro h
  have h2 := h 2
  have hcard : (flatRunsFR 2).card = 1 := card_flatRunsFR_le_three.2.2.1
  rw [hcard, genFuncRHSCoeff_two] at h2
  norm_num at h2

/-- Verification of the shifted generating-function conjecture `GenFuncConjecture` at `k = 0`. -/
theorem genFuncConjecture_at_zero : ((flatRunsFR 1).card : ℝ) = genFuncRHSCoeff 0 := by
  rw [card_flatRunsFR_le_three.2.1, genFuncRHSCoeff_zero]
  norm_num

/-- Verification of the shifted generating-function conjecture `GenFuncConjecture` at `k = 1`. -/
theorem genFuncConjecture_at_one : ((flatRunsFR 2).card : ℝ) = genFuncRHSCoeff 1 := by
  rw [card_flatRunsFR_le_three.2.2.1, genFuncRHSCoeff_one]
  norm_num

/-- Verification of the shifted generating-function conjecture `GenFuncConjecture` at `k = 2`. -/
theorem genFuncConjecture_at_two : ((flatRunsFR 3).card : ℝ) = genFuncRHSCoeff 2 := by
  rw [card_flatRunsFR_le_three.2.2.2, genFuncRHSCoeff_two]
  norm_num

end GenFunc

/-! ### Conjecture `\ref{conj:2}`: literal disproof and odd max-runs repair -/

section Conj2

/-- Literal statement of the odd maximal-runs conjecture:
`s(2j + 1, j - 1) = ∑_{i=0}^{j-1} E₂(2j + 1, i) 2^i` for all `j ≥ 1`. -/
def Conj2Literal : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (flatRunsFRk (2 * j + 1) (j - 1)).card =
      ∑ i ∈ Finset.range j, secondOrderEulerian (2 * j + 1) i * 2 ^ i

/-- Unfolding equivalence for `Conj2Literal`. -/
theorem conj2Literal_iff :
    Conj2Literal ↔
      ∀ j : ℕ, 1 ≤ j →
        (flatRunsFRk (2 * j + 1) (j - 1)).card =
          ∑ i ∈ Finset.range j, secondOrderEulerian (2 * j + 1) i * 2 ^ i :=
  Iff.rfl

/-- Exact repaired odd maximal-runs conjecture matching the small-order enumeration table and
OEIS A112487: `s(2j + 1, j + 1) = ∑_{i=0}^{j-1} E₂(j, i) 2^{i+1}` for all `j ≥ 1`. -/
def MaxRunsOddConjecture : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (flatRunsFRk (2 * j + 1) (j + 1)).card =
      ∑ i ∈ Finset.range j, secondOrderEulerian j i * 2 ^ (i + 1)

/-- Unfolding equivalence for `MaxRunsOddConjecture`. -/
theorem maxRunsOddConjecture_iff :
    MaxRunsOddConjecture ↔
      ∀ j : ℕ, 1 ≤ j →
        (flatRunsFRk (2 * j + 1) (j + 1)).card =
          ∑ i ∈ Finset.range j, secondOrderEulerian j i * 2 ^ (i + 1) :=
  Iff.rfl

/-- No positive-length flattened Fubini ranking has `0` runs of strict ascents. -/
theorem flatRunsFRk_zero_of_pos {n : ℕ} (hn : 0 < n) : (flatRunsFRk n 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [mem_flatRunsFRk] at hr
  have hne : toWord r ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [length_toWord, List.length_nil] at hlen
    omega
  have hruns : ascentRuns (toWord r) ≠ [] := by
    rw [ascentRuns_def, ne_eq, splitByRel_eq_nil_iff]
    exact hne
  have hpos : 0 < ascentRunCount (toWord r) := by
    rw [ascentRunCount_def]
    exact List.length_pos_iff.mpr hruns
  omega

/-- Disproof of the literal odd maximal-runs conjecture `Conj2Literal` at `j = 1`, since
`s(3, 0) = 0` whereas `E₂(3, 0) * 2^0 = 1`. -/
theorem conj2_literal_disproof : ¬ Conj2Literal := by
  intro h
  have h1 := h 1 le_rfl
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.sub_self, Finset.range_one,
    Finset.sum_singleton, pow_zero, mul_one, secondOrderEulerian_three_zero] at h1
  have hzero : (flatRunsFRk 3 0).card = 0 := flatRunsFRk_zero_of_pos (by omega)
  omega

/-- Exact count `s(3, 2) = 2`. -/
theorem card_flatRunsFRk_three_two : (flatRunsFRk 3 2).card = 2 := by
  rw [flatRunsFRk_eq_filter]
  decide

/-- Even repairing only the left-hand run count `j - 1` to `j + 1` while keeping
`∑_{i<j} E₂(2j + 1, i) 2^i` remains false at `j = 1` (`s(3, 2) = 2 ≠ 1`). -/
theorem conj2_lhs_only_repair_false :
    ¬ ∀ j : ℕ, 1 ≤ j →
      (flatRunsFRk (2 * j + 1) (j + 1)).card =
        ∑ i ∈ Finset.range j, secondOrderEulerian (2 * j + 1) i * 2 ^ i := by
  intro h
  have h1 := h 1 le_rfl
  simp only [Nat.reduceMul, Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, pow_zero,
    mul_one, secondOrderEulerian_three_zero] at h1
  rw [card_flatRunsFRk_three_two] at h1
  omega

/-- Verification of the repaired odd maximal-runs conjecture `MaxRunsOddConjecture` at `j = 1`,
where both sides equal `2`. -/
theorem maxRunsOddConjecture_at_one :
    (flatRunsFRk 3 2).card =
      ∑ i ∈ Finset.range 1, secondOrderEulerian 1 i * 2 ^ (i + 1) := by
  simp [card_flatRunsFRk_three_two, secondOrderEulerian_one_zero]

/-- Exact evaluation of the repaired right-hand side at `j = 2`, yielding the second term `10` of
OEIS A112487. -/
theorem maxRunsOddRHS_two :
    ∑ i ∈ Finset.range 2, secondOrderEulerian 2 i * 2 ^ (i + 1) = 10 := by
  simp [Finset.sum_range_succ, secondOrderEulerian_two_zero, secondOrderEulerian_two_one]

end Conj2

end Papers.arxiv_2504_06466
