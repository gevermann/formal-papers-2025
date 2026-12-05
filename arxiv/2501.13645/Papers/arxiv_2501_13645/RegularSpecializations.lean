module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Cornerless, peakless,
   valleyless Motzkin paths (regular and skew) and applications to bargraphs", arXiv:2501.13645,
   https://arxiv.org/abs/2501.13645v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13645.Bargraphs
public import Papers.arxiv_2501_13645.RegularKernel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Specializations, Series Expansions, and Bargraph Enumeration for Regular Motzkin Paths

Bivariate (`z`, `u`) and open-end (`u = 1`) total path weights, the bargraph-to-automaton
enumeration link via the Deutsch–Elizalde bijection, closed-form excursion generating series for
the four `(σ, τ) ∈ {0, 1}^2` specializations, exact symbolic trivariate, excursion, bivariate,
and open-end series expansions, and exact OEIS integer sequences, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2501_13645.regBivWeight`, `Papers.arxiv_2501_13645.regBivWeight_zero`,
  `Papers.arxiv_2501_13645.regBivWeight_eq_sum`,
  `Papers.arxiv_2501_13645.regBivWeight_eq_coeff_gen`: bivariate total weight in `(σ, τ, u)`.
* `Papers.arxiv_2501_13645.regOpenWeight`, `Papers.arxiv_2501_13645.regOpenWeight_eq_biv_one`,
  `Papers.arxiv_2501_13645.regOpenWeight_eq_sum`: open-end (`u = 1`) total weight.
* `Papers.arxiv_2501_13645.card_bargraph_eq_regTotalWeight_zero_zero`: equality between the
  number of bargraphs of interior length `n + 1` and the cornerless excursion weight.
* `Papers.arxiv_2501_13645.regExcursionSeries_zero_one_closed`,
  `Papers.arxiv_2501_13645.regExcursionSeries_one_zero_closed`,
  `Papers.arxiv_2501_13645.regExcursionSeries_one_zero_eq_one_add_X_mul_zero_one`,
  `Papers.arxiv_2501_13645.regExcursionSeries_zero_zero_closed`,
  `Papers.arxiv_2501_13645.regExcursionSeries_one_one_closed`: closed-form excursion series.
* `Papers.arxiv_2501_13645.regBivWeight_0` through `regBivWeight_7`,
  `Papers.arxiv_2501_13645.regExcursionWeight_0` through `regExcursionWeight_7`,
  `Papers.arxiv_2501_13645.regBivWeight_zero_one_0` through `regBivWeight_zero_one_6`,
  `Papers.arxiv_2501_13645.regBivWeight_one_zero_0` through `regBivWeight_one_zero_6`,
  `Papers.arxiv_2501_13645.regBivWeight_zero_zero_0` through `regBivWeight_zero_zero_7`,
  `Papers.arxiv_2501_13645.regOpenWeight_0` through `regOpenWeight_7`: exact series expansions.
* `Papers.arxiv_2501_13645.regExcursion_zero_one_seq`,
  `Papers.arxiv_2501_13645.regExcursion_one_zero_seq`,
  `Papers.arxiv_2501_13645.regExcursion_zero_zero_seq`,
  `Papers.arxiv_2501_13645.regExcursion_one_one_seq`,
  `Papers.arxiv_2501_13645.regOpen_zero_one_seq`,
  `Papers.arxiv_2501_13645.regOpen_one_zero_seq`,
  `Papers.arxiv_2501_13645.regOpen_zero_zero_seq`,
  `Papers.arxiv_2501_13645.regOpen_one_one_seq`: integer sequences for excursions and open paths.
-/

public section

namespace Papers.arxiv_2501_13645

open Combinatorics PowerSeries

/-! ## Bivariate and Open-End Weights and Bargraph Enumeration Link -/

/-- Total bivariate weight of length-`n` regular Motzkin paths weighted by `σ` per `DU` valley,
`τ` per `UD` peak, and `u` per unit of terminal height. -/
def regBivWeight {R : Type*} [Semiring R] (σ τ u : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), regTotalWeight σ τ n i * u ^ i

theorem regBivWeight_def {R : Type*} [Semiring R] (σ τ u : R) (n : ℕ) :
    regBivWeight σ τ u n =
      ∑ i ∈ Finset.range (n + 1), regTotalWeight σ τ n i * u ^ i := by rfl

/-- Evaluating the bivariate weight at `u = 0` recovers the excursion weight at height `0`. -/
@[simp]
theorem regBivWeight_zero {R : Type*} [Semiring R] (σ τ : R) (n : ℕ) :
    regBivWeight σ τ 0 n = regTotalWeight σ τ n 0 := by
  rw [regBivWeight_def, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [zero_pow hi]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim

/-- Combinatorial expression for `regBivWeight σ τ u n` as a weighted sum over canonical
Motzkin paths of length `n` ending at any height `i ≤ n`. -/
theorem regBivWeight_eq_sum {R : Type*} [CommSemiring R] (σ τ u : R) (n : ℕ) :
    regBivWeight σ τ u n =
      ∑ i ∈ Finset.range (n + 1),
        ∑ ω : MotzkinPath n 0 i, σ ^ countDU ω * τ ^ countUD ω * u ^ i := by
  rw [regBivWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [regTotalWeight_eq_sum, Finset.sum_mul]

/-- Identification of `regBivWeight σ τ u n` with the coefficient of `z^n` in
`F(u) + G(u) + H(u)`. -/
theorem regBivWeight_eq_coeff_gen {R : Type*} [Semiring R] (σ τ u : R) (n : ℕ) :
    regBivWeight σ τ u n =
      ∑ i ∈ Finset.range (n + 1),
        coeff n (coeff i (regFGen σ τ + regGGen σ τ + regHGen σ τ)) * u ^ i := by
  rw [regBivWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [regTotalWeight_def]

/-- Total open-end weight (`u = 1`) of length-`n` regular Motzkin paths ending at any height. -/
def regOpenWeight {R : Type*} [Semiring R] (σ τ : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), regTotalWeight σ τ n i

theorem regOpenWeight_def {R : Type*} [Semiring R] (σ τ : R) (n : ℕ) :
    regOpenWeight σ τ n = ∑ i ∈ Finset.range (n + 1), regTotalWeight σ τ n i := by rfl

/-- The open-end weight is the `u = 1` specialization of the bivariate weight. -/
theorem regOpenWeight_eq_biv_one {R : Type*} [Semiring R] (σ τ : R) (n : ℕ) :
    regOpenWeight σ τ n = regBivWeight σ τ 1 n := by
  simp [regOpenWeight_def, regBivWeight_def]

/-- Combinatorial expression for `regOpenWeight σ τ n` as a weighted sum over all open regular
Motzkin paths of length `n`. -/
theorem regOpenWeight_eq_sum {R : Type*} [CommSemiring R] (σ τ : R) (n : ℕ) :
    regOpenWeight σ τ n =
      ∑ i ∈ Finset.range (n + 1),
        ∑ ω : MotzkinPath n 0 i, σ ^ countDU ω * τ ^ countUD ω := by
  rw [regOpenWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact regTotalWeight_eq_sum σ τ n i

/-- Bargraphs of interior length `n + 1` are enumerated by the cornerless (`σ = τ = 0`)
regular Motzkin excursion weight at length `n + 1`. -/
theorem card_bargraph_eq_regTotalWeight_zero_zero (n : ℕ) :
    Fintype.card (Bargraph (n + 1)) = regTotalWeight (0 : ℕ) 0 (n + 1) 0 := by
  rw [← Fintype.card_congr (cornerlessEquivBargraph n), regTotalWeight_zero_zero]

/-! ## Closed-Form Excursion Specializations -/

/-- Closed-form excursion generating series for valleyless Motzkin paths (`σ = 0, τ = 1`,
OEIS A004148). -/
theorem regExcursionSeries_zero_one_closed {R : Type*} [CommRing R] [Invertible (2 : R)] :
    -2 * X ^ 3 * regExcursionSeries (0 : R) 1 =
      X ^ 2 + X - 1 + posSqrt ((1 + X ^ 2 + X) * (X ^ 2 - 3 * X + 1)) := by
  have h := regExcursionSeries_closed (0 : R) 1
  have hW : regW (0 : R) 1 = posSqrt ((1 + X ^ 2 + X) * (X ^ 2 - 3 * X + 1)) := by
    rw [regW_def, regDiscriminantSq_def]
    congr 1
    simp only [map_add, map_sub, map_mul, map_zero, map_one]
    ring
  rw [hW] at h
  simp only [map_mul, map_zero, map_one] at h
  linear_combination h

/-- Closed-form excursion generating series for peakless Motzkin paths (`σ = 1, τ = 0`,
shifted OEIS A004148). -/
theorem regExcursionSeries_one_zero_closed {R : Type*} [CommRing R] [Invertible (2 : R)] :
    -2 * X ^ 2 * regExcursionSeries (1 : R) 0 =
      X - 1 - X ^ 2 + posSqrt ((1 + X ^ 2 + X) * (X ^ 2 - 3 * X + 1)) := by
  have h := regExcursionSeries_closed (1 : R) 0
  have hW : regW (1 : R) 0 = posSqrt ((1 + X ^ 2 + X) * (X ^ 2 - 3 * X + 1)) := by
    rw [regW_def, regDiscriminantSq_def]
    congr 1
    simp only [map_add, map_sub, map_mul, map_zero, map_one]
    ring
  rw [hW] at h
  simp only [map_mul, map_zero, map_one] at h
  linear_combination h

/-- Shift identity relating peakless (`σ = 1, τ = 0`) and valleyless (`σ = 0, τ = 1`) Motzkin
excursion generating series: `E_{1,0}(z) = 1 + z E_{0,1}(z)`. -/
theorem regExcursionSeries_one_zero_eq_one_add_X_mul_zero_one
    {R : Type*} [CommRing R] [Invertible (2 : R)] :
    regExcursionSeries (1 : R) 0 = 1 + X * regExcursionSeries (0 : R) 1 := by
  have h01 := regExcursionSeries_zero_one_closed (R := R)
  have h10 := regExcursionSeries_one_zero_closed (R := R)
  have h2 : (-2 : R⟦X⟧) * (X ^ 2 * regExcursionSeries (1 : R) 0) =
      (-2 : R⟦X⟧) * (X ^ 2 * (1 + X * regExcursionSeries (0 : R) 1)) := by
    linear_combination h10 - h01
  have hinv : (-C (⅟(2 : R)) : R⟦X⟧) * (-2 : R⟦X⟧) = 1 := by
    rw [neg_mul_neg, ← map_ofNat (C : R →+* R⟦X⟧) 2, ← map_mul, invOf_mul_self, map_one]
  apply mul_left_cancel_X_pow 2
  calc
    X ^ 2 * regExcursionSeries (1 : R) 0
        = (-C (⅟(2 : R)) * (-2 : R⟦X⟧)) * (X ^ 2 * regExcursionSeries (1 : R) 0) := by
          rw [hinv, one_mul]
    _ = -C (⅟(2 : R)) * ((-2 : R⟦X⟧) * (X ^ 2 * regExcursionSeries (1 : R) 0)) := by ring
    _ = -C (⅟(2 : R)) * ((-2 : R⟦X⟧) * (X ^ 2 * (1 + X * regExcursionSeries (0 : R) 1))) := by
          rw [h2]
    _ = (-C (⅟(2 : R)) * (-2 : R⟦X⟧)) * (X ^ 2 * (1 + X * regExcursionSeries (0 : R) 1)) := by
          ring
    _ = X ^ 2 * (1 + X * regExcursionSeries (0 : R) 1) := by rw [hinv, one_mul]

/-- Closed-form excursion generating series for cornerless Motzkin paths (`σ = 0, τ = 0`,
OEIS A004149). -/
theorem regExcursionSeries_zero_zero_closed {R : Type*} [CommRing R] [Invertible (2 : R)] :
    -2 * X ^ 3 * regExcursionSeries (0 : R) 0 =
      X + posSqrt ((1 - X ^ 4) * (-X ^ 2 - 2 * X + 1)) - 1 + X ^ 2 - X ^ 3 := by
  have h := regExcursionSeries_closed (0 : R) 0
  have hW : regW (0 : R) 0 = posSqrt ((1 - X ^ 4) * (-X ^ 2 - 2 * X + 1)) := by
    rw [regW_def, regDiscriminantSq_def]
    congr 1
    simp only [map_add, map_sub, map_mul, map_zero, map_one]
    ring
  rw [hW] at h
  simp only [map_mul, map_zero] at h
  linear_combination h

/-- Closed-form excursion generating series for ordinary Motzkin paths (`σ = 1, τ = 1`,
OEIS A001006). -/
theorem regExcursionSeries_one_one_closed {R : Type*} [CommRing R] [Invertible (2 : R)] :
    2 * X ^ 2 * regExcursionSeries (1 : R) 1 =
      1 - X - posSqrt (1 - 2 * X - 3 * X ^ 2) := by
  have h := regExcursionSeries_closed (1 : R) 1
  have hW : regW (1 : R) 1 = posSqrt (1 - 2 * X - 3 * X ^ 2) := by
    rw [regW_def, regDiscriminantSq_def]
    congr 1
    simp only [map_add, map_sub, map_mul, map_one]
    ring
  rw [hW] at h
  simp only [map_mul, map_one] at h
  linear_combination -h

/-! ## Private Memoized Evaluators for Exact Polynomial and Integer Expansions -/

private def evalUni {R : Type*} [CommSemiring R] (x : R) : List ℕ → R
  | [] => 0
  | c :: cs => (c : R) + x * evalUni x cs

private def uniAdd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: uniAdd p q

private theorem evalUni_uniAdd {R : Type*} [CommSemiring R] (x : R) :
    ∀ p q : List ℕ, evalUni x (uniAdd p q) = evalUni x p + evalUni x q
  | [], q => by simp [uniAdd, evalUni]
  | _ :: _, [] => by simp [uniAdd, evalUni]
  | a :: p, b :: q => by
    simp only [uniAdd, evalUni, Nat.cast_add, evalUni_uniAdd x p q]
    ring

private def evalBiv {R : Type*} [CommSemiring R] (σ τ : R) : List (List ℕ) → R
  | [] => 0
  | p :: ps => evalUni τ p + σ * evalBiv σ τ ps

private def bivAdd : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => uniAdd a b :: bivAdd p q

private theorem evalBiv_bivAdd {R : Type*} [CommSemiring R] (σ τ : R) :
    ∀ p q : List (List ℕ), evalBiv σ τ (bivAdd p q) = evalBiv σ τ p + evalBiv σ τ q
  | [], q => by simp [bivAdd, evalBiv]
  | _ :: _, [] => by simp [bivAdd, evalBiv]
  | a :: p, b :: q => by
    simp only [bivAdd, evalBiv, evalUni_uniAdd, evalBiv_bivAdd σ τ p q]
    ring

private def bivMulS (p : List (List ℕ)) : List (List ℕ) :=
  [] :: p

private theorem evalBiv_bivMulS {R : Type*} [CommSemiring R] (σ τ : R) (p : List (List ℕ)) :
    evalBiv σ τ (bivMulS p) = σ * evalBiv σ τ p := by
  simp [bivMulS, evalBiv, evalUni]

private def bivMulT (p : List (List ℕ)) : List (List ℕ) :=
  p.map (0 :: ·)

private theorem evalBiv_bivMulT {R : Type*} [CommSemiring R] (σ τ : R) :
    ∀ p : List (List ℕ), evalBiv σ τ (bivMulT p) = τ * evalBiv σ τ p
  | [] => by simp [bivMulT, evalBiv]
  | a :: p => by
    simp only [bivMulT, List.map_cons, evalBiv, evalUni, Nat.cast_zero, zero_add]
    rw [show p.map (0 :: ·) = bivMulT p from rfl, evalBiv_bivMulT σ τ p]
    ring

private abbrev RegCell := List (List ℕ) × List (List ℕ) × List (List ℕ)

private def getRegCell (row : List RegCell) (i : ℕ) : RegCell :=
  row[i]?.getD ([], [], [])

private def regStepRow (prev : List RegCell) (n : ℕ) : List RegCell :=
  (List.range (n + 2)).map fun i ↦
    let f :=
      match i with
      | 0 => []
      | i' + 1 =>
        let c := getRegCell prev i'
        bivAdd (bivAdd c.1 c.2.1) (bivMulS c.2.2)
    let c0 := getRegCell prev i
    let g := bivAdd (bivAdd c0.1 c0.2.1) c0.2.2
    let c1 := getRegCell prev (i + 1)
    let h := bivAdd (bivAdd (bivMulT c1.1) c1.2.1) c1.2.2
    (f, g, h)

private def regRowBiv : ℕ → List RegCell
  | 0 => [([], [[1]], [])]
  | n + 1 => regStepRow (regRowBiv n) n

private theorem evalBiv_getRegCell_regRowBiv {R : Type*} [CommSemiring R] (σ τ : R) :
    ∀ n i : ℕ,
      evalBiv σ τ (getRegCell (regRowBiv n) i).1 = regLayerWeight σ τ n .layerF i ∧
      evalBiv σ τ (getRegCell (regRowBiv n) i).2.1 = regLayerWeight σ τ n .layerG i ∧
      evalBiv σ τ (getRegCell (regRowBiv n) i).2.2 = regLayerWeight σ τ n .layerH i
  | 0, i => by
    cases i with
    | zero => simp [regRowBiv, getRegCell, evalBiv, evalUni]
    | succ i' => simp [regRowBiv, getRegCell, evalBiv]
  | n + 1, i => by
    have ih := evalBiv_getRegCell_regRowBiv (R := R) σ τ n
    by_cases hi : i < n + 2
    · have hget : getRegCell (regRowBiv (n + 1)) i =
          (match i with
            | 0 => []
            | i' + 1 =>
              let c := getRegCell (regRowBiv n) i'
              bivAdd (bivAdd c.1 c.2.1) (bivMulS c.2.2),
           let c0 := getRegCell (regRowBiv n) i
           bivAdd (bivAdd c0.1 c0.2.1) c0.2.2,
           let c1 := getRegCell (regRowBiv n) (i + 1)
           bivAdd (bivAdd (bivMulT c1.1) c1.2.1) c1.2.2) := by
        cases i <;> simp [regRowBiv, regStepRow, getRegCell, hi]
      rw [hget]
      refine ⟨?_, ?_, ?_⟩
      · cases i with
        | zero => simp [evalBiv]
        | succ i' =>
          have h' := ih i'
          simp [evalBiv_bivAdd, evalBiv_bivMulS, h'.1, h'.2.1, h'.2.2]
      · have h0 := ih i
        simp [evalBiv_bivAdd, h0.1, h0.2.1, h0.2.2]
      · have h1 := ih (i + 1)
        simp [evalBiv_bivAdd, evalBiv_bivMulT, h1.1, h1.2.1, h1.2.2]
    · have hgt : n + 1 < i := by omega
      have hget : getRegCell (regRowBiv (n + 1)) i = ([], [], []) := by
        simp [regRowBiv, regStepRow, getRegCell, hi]
      rw [hget]
      simp [evalBiv, regLayerWeight_eq_zero_of_lt σ τ _ hgt]

private def regTotalBiv (n i : ℕ) : List (List ℕ) :=
  let c := getRegCell (regRowBiv n) i
  bivAdd (bivAdd c.1 c.2.1) c.2.2

private theorem evalBiv_regTotalBiv {R : Type*} [CommSemiring R] (σ τ : R) (n i : ℕ) :
    evalBiv σ τ (regTotalBiv n i) = regTotalWeight σ τ n i := by
  have h := evalBiv_getRegCell_regRowBiv (R := R) σ τ n i
  simp [regTotalBiv, regTotalWeight_def, evalBiv_bivAdd, h.1, h.2.1, h.2.2]

private def evalTriv {R : Type*} [CommSemiring R] (σ τ u : R) : List (List (List ℕ)) → R
  | [] => 0
  | p :: ps => evalBiv σ τ p + u * evalTriv σ τ u ps

private theorem evalTriv_append_singleton {R : Type*} [CommSemiring R] (σ τ u : R)
    (xs : List (List (List ℕ))) (y : List (List ℕ)) :
    evalTriv σ τ u (xs ++ [y]) = evalTriv σ τ u xs + evalBiv σ τ y * u ^ xs.length := by
  induction xs with
  | nil => simp [evalTriv]
  | cons x xs ih =>
    simp only [List.cons_append, evalTriv, ih, List.length_cons, pow_succ]
    ring

private def regBivPolyAux (n : ℕ) : ℕ → List (List (List ℕ))
  | 0 => []
  | m + 1 => regBivPolyAux n m ++ [regTotalBiv n m]

private theorem length_regBivPolyAux (n m : ℕ) : (regBivPolyAux n m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [regBivPolyAux, ih]

private theorem evalTriv_regBivPolyAux {R : Type*} [CommSemiring R] (σ τ u : R) (n m : ℕ) :
    evalTriv σ τ u (regBivPolyAux n m) =
      ∑ i ∈ Finset.range m, regTotalWeight σ τ n i * u ^ i := by
  induction m with
  | zero => simp [regBivPolyAux, evalTriv]
  | succ m ih =>
    rw [regBivPolyAux, evalTriv_append_singleton, ih, length_regBivPolyAux,
      evalBiv_regTotalBiv, Finset.sum_range_succ]

private def regBivPoly (n : ℕ) : List (List (List ℕ)) :=
  regBivPolyAux n (n + 1)

private theorem evalTriv_regBivPoly {R : Type*} [CommSemiring R] (σ τ u : R) (n : ℕ) :
    evalTriv σ τ u (regBivPoly n) = regBivWeight σ τ u n := by
  rw [regBivPoly, evalTriv_regBivPolyAux, regBivWeight_def]

private def regOpenBivAux (n : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | m + 1 => bivAdd (regOpenBivAux n m) (regTotalBiv n m)

private theorem evalBiv_regOpenBivAux {R : Type*} [CommSemiring R] (σ τ : R) (n m : ℕ) :
    evalBiv σ τ (regOpenBivAux n m) = ∑ i ∈ Finset.range m, regTotalWeight σ τ n i := by
  induction m with
  | zero => simp [regOpenBivAux, evalBiv]
  | succ m ih =>
    rw [regOpenBivAux, evalBiv_bivAdd, ih, evalBiv_regTotalBiv, Finset.sum_range_succ]

private def regOpenBiv (n : ℕ) : List (List ℕ) :=
  regOpenBivAux n (n + 1)

private theorem evalBiv_regOpenBiv {R : Type*} [CommSemiring R] (σ τ : R) (n : ℕ) :
    evalBiv σ τ (regOpenBiv n) = regOpenWeight σ τ n := by
  rw [regOpenBiv, evalBiv_regOpenBivAux, regOpenWeight_def]

private def getNatCell (row : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ × ℕ × ℕ :=
  row[i]?.getD (0, 0, 0)

private def regStepRowNat (s t : ℕ) (prev : List (ℕ × ℕ × ℕ)) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (n + 2)).map fun i ↦
    let f :=
      match i with
      | 0 => 0
      | i' + 1 =>
        let c := getNatCell prev i'
        c.1 + c.2.1 + s * c.2.2
    let c0 := getNatCell prev i
    let g := c0.1 + c0.2.1 + c0.2.2
    let c1 := getNatCell prev (i + 1)
    let h := t * c1.1 + c1.2.1 + c1.2.2
    (f, g, h)

private def regRowNat (s t : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(0, 1, 0)]
  | n + 1 => regStepRowNat s t (regRowNat s t n) n

private theorem getNatCell_regRowNat (s t : ℕ) :
    ∀ n i : ℕ,
      (getNatCell (regRowNat s t n) i).1 = regLayerWeight s t n .layerF i ∧
      (getNatCell (regRowNat s t n) i).2.1 = regLayerWeight s t n .layerG i ∧
      (getNatCell (regRowNat s t n) i).2.2 = regLayerWeight s t n .layerH i
  | 0, i => by
    cases i with
    | zero => simp [regRowNat, getNatCell]
    | succ i' => simp [regRowNat, getNatCell]
  | n + 1, i => by
    have ih := getNatCell_regRowNat s t n
    by_cases hi : i < n + 2
    · have hget : getNatCell (regRowNat s t (n + 1)) i =
          (match i with
            | 0 => 0
            | i' + 1 =>
              let c := getNatCell (regRowNat s t n) i'
              c.1 + c.2.1 + s * c.2.2,
           let c0 := getNatCell (regRowNat s t n) i
           c0.1 + c0.2.1 + c0.2.2,
           let c1 := getNatCell (regRowNat s t n) (i + 1)
           t * c1.1 + c1.2.1 + c1.2.2) := by
        cases i <;> simp [regRowNat, regStepRowNat, getNatCell, hi]
      rw [hget]
      refine ⟨?_, ?_, ?_⟩
      · cases i with
        | zero => simp
        | succ i' =>
          have h' := ih i'
          simp [h'.1, h'.2.1, h'.2.2]
      · have h0 := ih i
        simp [h0.1, h0.2.1, h0.2.2]
      · have h1 := ih (i + 1)
        simp [h1.1, h1.2.1, h1.2.2]
    · have hgt : n + 1 < i := by omega
      have hget : getNatCell (regRowNat s t (n + 1)) i = (0, 0, 0) := by
        simp [regRowNat, regStepRowNat, getNatCell, hi]
      rw [hget]
      simp [regLayerWeight_eq_zero_of_lt s t _ hgt]

private def regTotalNat (s t n i : ℕ) : ℕ :=
  let c := getNatCell (regRowNat s t n) i
  c.1 + c.2.1 + c.2.2

private theorem regTotalNat_eq (s t n i : ℕ) :
    regTotalNat s t n i = regTotalWeight s t n i := by
  have h := getNatCell_regRowNat s t n i
  simp [regTotalNat, regTotalWeight_def, h.1, h.2.1, h.2.2]

private def regOpenNatAux (s t n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => regOpenNatAux s t n m + regTotalNat s t n m

private theorem regOpenNatAux_eq (s t n m : ℕ) :
    regOpenNatAux s t n m = ∑ i ∈ Finset.range m, regTotalWeight s t n i := by
  induction m with
  | zero => simp [regOpenNatAux]
  | succ m ih =>
    rw [regOpenNatAux, ih, regTotalNat_eq, Finset.sum_range_succ]

private def regOpenNat (s t n : ℕ) : ℕ :=
  regOpenNatAux s t n (n + 1)

private theorem regOpenNat_eq (s t n : ℕ) :
    regOpenNat s t n = regOpenWeight s t n := by
  rw [regOpenNat, regOpenNatAux_eq, regOpenWeight_def]

/-! ## Exact Symbolic Trivariate Expansions (`n = 0, ..., 7`) -/

/-- Coefficient of `z^0` in the trivariate series `F(u) + G(u) + H(u)`. -/
theorem regBivWeight_0 {R : Type*} [CommSemiring R] (σ τ u : R) :
    regBivWeight σ τ u 0 = 1 := by
  rw [← evalTriv_regBivPoly]
  have h : regBivPoly 0 = [[[1]]] := by rfl
  rw [h]; simp only [evalTriv, evalBiv, evalUni]; ring

/-- Coefficient of `z^1` in the trivariate series `F(u) + G(u) + H(u)`. -/
theorem regBivWeight_1 {R : Type*} [CommSemiring R] (σ τ u : R) :
    regBivWeight σ τ u 1 = 1 + u := by
  rw [← evalTriv_regBivPoly]
  have h : regBivPoly 1 = [[[1]], [[1]]] := by rfl
  rw [h]; simp only [evalTriv, evalBiv, evalUni]; ring

/-- Coefficient of `z^2` in the trivariate series `F(u) + G(u) + H(u)`. -/
theorem regBivWeight_2 {R : Type*} [CommSemiring R] (σ τ u : R) :
    regBivWeight σ τ u 2 = u ^ 2 + 2 * u + τ + 1 := by
  rw [← evalTriv_regBivPoly]
  have h : regBivPoly 2 = [[[1, 1]], [[2]], [[1]]] := by rfl
  rw [h]; simp only [evalTriv, evalBiv, evalUni]; ring

/-- Coefficient of `z^3` in the trivariate series `F(u) + G(u) + H(u)`. -/
theorem regBivWeight_3 {R : Type*} [CommSemiring R] (σ τ u : R) :
    regBivWeight σ τ u 3 =
      2 + τ * σ * u + u ^ 3 + u * τ + 3 * u + 2 * τ + 3 * u ^ 2 := by
  rw [← evalTriv_regBivPoly]
  have h : regBivPoly 3 = [[[2, 2]], [[3, 1], [0, 1]], [[3]], [[1]]] := by rfl
  rw [h]; simp only [evalTriv, evalBiv, evalUni]; ring

/-- Coefficient of `z^4` in the trivariate series `F(u) + G(u) + H(u)`. -/
theorem regBivWeight_4 {R : Type*} [CommSemiring R] (σ τ u : R) :
    regBivWeight σ τ u 4 =
      4 + 2 * τ * u ^ 2 * σ + 2 * τ * σ * u + 4 * u ^ 3 + u ^ 4 + τ * u ^ 2 +
      4 * u * τ + u * σ + τ ^ 2 * σ + 5 * u + 4 * τ + 6 * u ^ 2 := by
  rw [← evalTriv_regBivPoly]
  have h : regBivPoly 4 =
      [[[4, 4], [0, 0, 1]], [[5, 4], [1, 2]], [[6, 1], [0, 2]], [[4]], [[1]]] := by rfl
  rw [h]; simp only [evalTriv, evalBiv, evalUni]; ring

/-- Coefficient of `z^5` in the trivariate series `F(u) + G(u) + H(u)`. -/
theorem regBivWeight_5 {R : Type*} [CommSemiring R] (σ τ u : R) :
    regBivWeight σ τ u 5 =
      8 + 6 * τ * u ^ 2 * σ + 4 * τ * σ * u + 2 * u * τ ^ 2 * σ +
      u * τ ^ 2 * σ ^ 2 + 10 * u ^ 3 + 5 * u ^ 4 + 6 * τ * u ^ 2 + 2 * u ^ 2 * σ +
      τ * u ^ 3 + 10 * u * τ + 2 * τ * σ + 3 * u * σ + u ^ 5 + 2 * τ ^ 2 * σ +
      3 * τ * σ * u ^ 3 + 10 * u + 8 * τ + 11 * u ^ 2 + τ ^ 2 := by
  rw [← evalTriv_regBivPoly]
  have h : regBivPoly 5 =
      [[[8, 8, 1], [0, 2, 2]], [[10, 10], [3, 4, 2], [0, 0, 1]], [[11, 6], [2, 6]],
       [[10, 1], [0, 3]], [[5]], [[1]]] := by rfl
  rw [h]; simp only [evalTriv, evalBiv, evalUni]; ring

/-- Coefficient of `z^6` in the trivariate series `F(u) + G(u) + H(u)`. -/
theorem regBivWeight_6 {R : Type*} [CommSemiring R] (σ τ u : R) :
    regBivWeight σ τ u 6 =
      16 + 14 * τ * u ^ 2 * σ + 2 * u * σ ^ 2 * τ + 12 * τ * σ * u +
      8 * u * τ ^ 2 * σ + 2 * u * τ ^ 2 * σ ^ 2 + 21 * u ^ 3 + σ + 15 * u ^ 4 +
      19 * τ * u ^ 2 + 8 * u ^ 2 * σ + 8 * τ * u ^ 3 + 3 * u ^ 2 * τ ^ 2 * σ ^ 2 +
      2 * u * τ ^ 2 + 22 * u * τ + 6 * τ * σ + τ * u ^ 4 + 3 * u ^ 3 * σ +
      7 * u * σ + τ ^ 3 * σ ^ 2 + 6 * u ^ 5 + u ^ 6 + 6 * τ ^ 2 * σ +
      12 * τ * σ * u ^ 3 + 4 * τ * σ * u ^ 4 + 3 * τ ^ 2 * σ * u ^ 2 + 21 * u +
      18 * τ + 22 * u ^ 2 + 3 * τ ^ 2 := by
  rw [← evalTriv_regBivPoly]
  have h : regBivPoly 6 =
      [[[16, 18, 3], [1, 6, 6], [0, 0, 0, 1]],
       [[21, 22, 2], [7, 12, 8], [0, 2, 2]],
       [[22, 19], [8, 14, 3], [0, 0, 3]],
       [[21, 8], [3, 12]], [[15, 1], [0, 4]], [[6]], [[1]]] := by rfl
  rw [h]; simp only [evalTriv, evalBiv, evalUni]; ring

/-- Coefficient of `z^7` in the trivariate series `F(u) + G(u) + H(u)`. -/
theorem regBivWeight_7 {R : Type*} [CommSemiring R] (σ τ u : R) :
    regBivWeight σ τ u 7 =
      33 + 36 * τ * u ^ 2 * σ + 6 * u * σ ^ 2 * τ + 36 * τ * σ * u +
      23 * u * τ ^ 2 * σ + 6 * u * τ ^ 2 * σ ^ 2 + 6 * τ * u ^ 2 * σ ^ 2 +
      44 * u ^ 3 + 4 * σ + 36 * u ^ 4 + 2 * τ ^ 3 * σ + 48 * τ * u ^ 2 +
      22 * u ^ 2 * σ + u * σ ^ 2 + 4 * u ^ 4 * σ + 31 * τ * u ^ 3 +
      9 * u ^ 2 * τ ^ 2 * σ ^ 2 + 9 * u * τ ^ 2 + 50 * u * τ + 18 * τ * σ +
      10 * τ * u ^ 4 + 3 * τ ^ 2 * u ^ 2 + u ^ 5 * τ + 15 * u ^ 3 * σ +
      17 * u * σ + 2 * τ ^ 3 * σ ^ 2 + 21 * u ^ 5 + 7 * u ^ 6 + u ^ 7 +
      3 * u * τ ^ 3 * σ ^ 2 + 4 * τ ^ 2 * σ * u ^ 3 + 16 * τ ^ 2 * σ +
      3 * τ ^ 2 * σ ^ 2 + 33 * τ * σ * u ^ 3 + 20 * τ * σ * u ^ 4 +
      τ ^ 3 * σ ^ 3 * u + 18 * τ ^ 2 * σ * u ^ 2 + 5 * τ * σ * u ^ 5 +
      6 * τ ^ 2 * σ ^ 2 * u ^ 3 + 44 * u + 40 * τ + 47 * u ^ 2 + 9 * τ ^ 2 := by
  rw [← evalTriv_regBivPoly]
  have h : regBivPoly 7 =
      [[[33, 40, 9], [4, 18, 16, 2], [0, 0, 3, 2]],
       [[44, 50, 9], [17, 36, 23], [1, 6, 6, 3], [0, 0, 0, 1]],
       [[47, 48, 3], [22, 36, 18], [0, 6, 9]],
       [[44, 31], [15, 33, 4], [0, 0, 6]],
       [[36, 10], [4, 20]], [[21, 1], [0, 5]], [[7]], [[1]]] := by rfl
  rw [h]; simp only [evalTriv, evalBiv, evalUni]; ring

/-! ## Exact Symbolic Excursion Expansions (`u = 0`, `n = 0, ..., 7`) -/

/-- Coefficient of `z^0` in the symbolic excursion series `F(0) + G(0) + H(0)`. -/
theorem regExcursionWeight_0 {R : Type*} [CommSemiring R] (σ τ : R) :
    regTotalWeight σ τ 0 0 = 1 := by
  rw [← regBivWeight_zero, regBivWeight_0]

/-- Coefficient of `z^1` in the symbolic excursion series `F(0) + G(0) + H(0)`. -/
theorem regExcursionWeight_1 {R : Type*} [CommSemiring R] (σ τ : R) :
    regTotalWeight σ τ 1 0 = 1 := by
  rw [← regBivWeight_zero, regBivWeight_1]; ring

/-- Coefficient of `z^2` in the symbolic excursion series `F(0) + G(0) + H(0)`. -/
theorem regExcursionWeight_2 {R : Type*} [CommSemiring R] (σ τ : R) :
    regTotalWeight σ τ 2 0 = 1 + τ := by
  rw [← regBivWeight_zero, regBivWeight_2]; ring

/-- Coefficient of `z^3` in the symbolic excursion series `F(0) + G(0) + H(0)`. -/
theorem regExcursionWeight_3 {R : Type*} [CommSemiring R] (σ τ : R) :
    regTotalWeight σ τ 3 0 = 2 * (1 + τ) := by
  rw [← regBivWeight_zero, regBivWeight_3]; ring

/-- Coefficient of `z^4` in the symbolic excursion series `F(0) + G(0) + H(0)`. -/
theorem regExcursionWeight_4 {R : Type*} [CommSemiring R] (σ τ : R) :
    regTotalWeight σ τ 4 0 = 4 + τ ^ 2 * σ + 4 * τ := by
  rw [← regBivWeight_zero, regBivWeight_4]; ring

/-- Coefficient of `z^5` in the symbolic excursion series `F(0) + G(0) + H(0)`. -/
theorem regExcursionWeight_5 {R : Type*} [CommSemiring R] (σ τ : R) :
    regTotalWeight σ τ 5 0 = 8 + 2 * τ * σ + 2 * τ ^ 2 * σ + 8 * τ + τ ^ 2 := by
  rw [← regBivWeight_zero, regBivWeight_5]; ring

/-- Coefficient of `z^6` in the symbolic excursion series `F(0) + G(0) + H(0)`. -/
theorem regExcursionWeight_6 {R : Type*} [CommSemiring R] (σ τ : R) :
    regTotalWeight σ τ 6 0 =
      16 + σ + 6 * τ * σ + τ ^ 3 * σ ^ 2 + 6 * τ ^ 2 * σ + 18 * τ + 3 * τ ^ 2 := by
  rw [← regBivWeight_zero, regBivWeight_6]; ring

/-- Coefficient of `z^7` in the symbolic excursion series `F(0) + G(0) + H(0)`. -/
theorem regExcursionWeight_7 {R : Type*} [CommSemiring R] (σ τ : R) :
    regTotalWeight σ τ 7 0 =
      33 + 4 * σ + 2 * τ ^ 3 * σ + 18 * τ * σ + 2 * τ ^ 3 * σ ^ 2 +
      16 * τ ^ 2 * σ + 3 * τ ^ 2 * σ ^ 2 + 40 * τ + 9 * τ ^ 2 := by
  rw [← regBivWeight_zero, regBivWeight_7]; ring

/-! ## Specialized Bivariate Expansions (`σ = 0, τ = 1`; `σ = 1, τ = 0`; `σ = 0, τ = 0`) -/

/-- Valleyless (`σ = 0, τ = 1`) bivariate weight at length `0`. -/
theorem regBivWeight_zero_one_0 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 1 u 0 = 1 := by
  rw [regBivWeight_0]

/-- Valleyless (`σ = 0, τ = 1`) bivariate weight at length `1`. -/
theorem regBivWeight_zero_one_1 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 1 u 1 = 1 + u := by
  rw [regBivWeight_1]

/-- Valleyless (`σ = 0, τ = 1`) bivariate weight at length `2`. -/
theorem regBivWeight_zero_one_2 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 1 u 2 = 2 * u + u ^ 2 + 2 := by
  rw [regBivWeight_2]; ring

/-- Valleyless (`σ = 0, τ = 1`) bivariate weight at length `3`. -/
theorem regBivWeight_zero_one_3 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 1 u 3 = 4 + 4 * u + 3 * u ^ 2 + u ^ 3 := by
  rw [regBivWeight_3]; ring

/-- Valleyless (`σ = 0, τ = 1`) bivariate weight at length `4`. -/
theorem regBivWeight_zero_one_4 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 1 u 4 = 8 + 9 * u + 7 * u ^ 2 + 4 * u ^ 3 + u ^ 4 := by
  rw [regBivWeight_4]; ring

/-- Valleyless (`σ = 0, τ = 1`) bivariate weight at length `5`. -/
theorem regBivWeight_zero_one_5 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 1 u 5 =
      17 + 20 * u + 17 * u ^ 2 + 11 * u ^ 3 + 5 * u ^ 4 + u ^ 5 := by
  rw [regBivWeight_5]; ring

/-- Valleyless (`σ = 0, τ = 1`) bivariate weight at length `6`. -/
theorem regBivWeight_zero_one_6 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 1 u 6 =
      37 + 29 * u ^ 3 + 45 * u + 16 * u ^ 4 + 6 * u ^ 5 + 41 * u ^ 2 + u ^ 6 := by
  rw [regBivWeight_6]; ring

/-- Peakless (`σ = 1, τ = 0`) bivariate weight at length `0`. -/
theorem regBivWeight_one_zero_0 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (1 : R) 0 u 0 = 1 := by
  rw [regBivWeight_0]

/-- Peakless (`σ = 1, τ = 0`) bivariate weight at length `1`. -/
theorem regBivWeight_one_zero_1 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (1 : R) 0 u 1 = 1 + u := by
  rw [regBivWeight_1]

/-- Peakless (`σ = 1, τ = 0`) bivariate weight at length `2`. -/
theorem regBivWeight_one_zero_2 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (1 : R) 0 u 2 = 1 + 2 * u + u ^ 2 := by
  rw [regBivWeight_2]; ring

/-- Peakless (`σ = 1, τ = 0`) bivariate weight at length `3`. -/
theorem regBivWeight_one_zero_3 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (1 : R) 0 u 3 = 2 + 3 * u + 3 * u ^ 2 + u ^ 3 := by
  rw [regBivWeight_3]; ring

/-- Peakless (`σ = 1, τ = 0`) bivariate weight at length `4`. -/
theorem regBivWeight_one_zero_4 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (1 : R) 0 u 4 = 4 + 6 * u + 6 * u ^ 2 + 4 * u ^ 3 + u ^ 4 := by
  rw [regBivWeight_4]; ring

/-- Peakless (`σ = 1, τ = 0`) bivariate weight at length `5`. -/
theorem regBivWeight_one_zero_5 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (1 : R) 0 u 5 =
      8 + 13 * u + 13 * u ^ 2 + 10 * u ^ 3 + 5 * u ^ 4 + u ^ 5 := by
  rw [regBivWeight_5]; ring

/-- Peakless (`σ = 1, τ = 0`) bivariate weight at length `6`. -/
theorem regBivWeight_one_zero_6 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (1 : R) 0 u 6 =
      17 + 28 * u + 30 * u ^ 2 + 24 * u ^ 3 + 15 * u ^ 4 + 6 * u ^ 5 + u ^ 6 := by
  rw [regBivWeight_6]; ring

/-- Cornerless (`σ = 0, τ = 0`) bivariate weight at length `0`. -/
theorem regBivWeight_zero_zero_0 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 0 u 0 = 1 := by
  rw [regBivWeight_0]

/-- Cornerless (`σ = 0, τ = 0`) bivariate weight at length `1`. -/
theorem regBivWeight_zero_zero_1 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 0 u 1 = 1 + u := by
  rw [regBivWeight_1]

/-- Cornerless (`σ = 0, τ = 0`) bivariate weight at length `2`. -/
theorem regBivWeight_zero_zero_2 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 0 u 2 = (1 + u) ^ 2 := by
  rw [regBivWeight_2]; ring

/-- Cornerless (`σ = 0, τ = 0`) bivariate weight at length `3`. -/
theorem regBivWeight_zero_zero_3 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 0 u 3 = (2 + u) * (u ^ 2 + u + 1) := by
  rw [regBivWeight_3]; ring

/-- Cornerless (`σ = 0, τ = 0`) bivariate weight at length `4`. -/
theorem regBivWeight_zero_zero_4 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 0 u 4 = 4 + 5 * u + 6 * u ^ 2 + 4 * u ^ 3 + u ^ 4 := by
  rw [regBivWeight_4]; ring

/-- Cornerless (`σ = 0, τ = 0`) bivariate weight at length `5`. -/
theorem regBivWeight_zero_zero_5 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 0 u 5 =
      (2 + u) * (u ^ 4 + 3 * u ^ 3 + 4 * u ^ 2 + 3 * u + 4) := by
  rw [regBivWeight_5]; ring

/-- Cornerless (`σ = 0, τ = 0`) bivariate weight at length `6`. -/
theorem regBivWeight_zero_zero_6 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 0 u 6 =
      16 + 21 * u + 22 * u ^ 2 + 21 * u ^ 3 + 15 * u ^ 4 + 6 * u ^ 5 + u ^ 6 := by
  rw [regBivWeight_6]; ring

/-- Cornerless (`σ = 0, τ = 0`) bivariate weight at length `7`. -/
theorem regBivWeight_zero_zero_7 {R : Type*} [CommSemiring R] (u : R) :
    regBivWeight (0 : R) 0 u 7 =
      33 + 44 * u ^ 3 + 36 * u ^ 4 + 21 * u ^ 5 + 7 * u ^ 6 + u ^ 7 +
      44 * u + 47 * u ^ 2 := by
  rw [regBivWeight_7]; ring

/-! ## Exact Symbolic Open-End Expansions (`u = 1`, `n = 0, ..., 7`) -/

/-- Coefficient of `z^0` in the open-end series `F(1) + G(1) + H(1)`. -/
theorem regOpenWeight_0 {R : Type*} [CommSemiring R] (σ τ : R) :
    regOpenWeight σ τ 0 = 1 := by
  rw [← evalBiv_regOpenBiv]
  have h : regOpenBiv 0 = [[1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^1` in the open-end series `F(1) + G(1) + H(1)`. -/
theorem regOpenWeight_1 {R : Type*} [CommSemiring R] (σ τ : R) :
    regOpenWeight σ τ 1 = 2 := by
  rw [← evalBiv_regOpenBiv]
  have h : regOpenBiv 1 = [[2]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^2` in the open-end series `F(1) + G(1) + H(1)`. -/
theorem regOpenWeight_2 {R : Type*} [CommSemiring R] (σ τ : R) :
    regOpenWeight σ τ 2 = 4 + τ := by
  rw [← evalBiv_regOpenBiv]
  have h : regOpenBiv 2 = [[4, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^3` in the open-end series `F(1) + G(1) + H(1)`. -/
theorem regOpenWeight_3 {R : Type*} [CommSemiring R] (σ τ : R) :
    regOpenWeight σ τ 3 = τ * σ + 9 + 3 * τ := by
  rw [← evalBiv_regOpenBiv]
  have h : regOpenBiv 3 = [[9, 3], [0, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^4` in the open-end series `F(1) + G(1) + H(1)`. -/
theorem regOpenWeight_4 {R : Type*} [CommSemiring R] (σ τ : R) :
    regOpenWeight σ τ 4 = σ + 9 * τ + 20 + 4 * τ * σ + τ ^ 2 * σ := by
  rw [← evalBiv_regOpenBiv]
  have h : regOpenBiv 4 = [[20, 9], [1, 4, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^5` in the open-end series `F(1) + G(1) + H(1)`. -/
theorem regOpenWeight_5 {R : Type*} [CommSemiring R] (σ τ : R) :
    regOpenWeight σ τ 5 =
      25 * τ + 5 * σ + 4 * τ ^ 2 * σ + 15 * τ * σ + 45 + τ ^ 2 + τ ^ 2 * σ ^ 2 := by
  rw [← evalBiv_regOpenBiv]
  have h : regOpenBiv 5 = [[45, 25, 1], [5, 15, 4], [0, 0, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^6` in the open-end series `F(1) + G(1) + H(1)`. -/
theorem regOpenWeight_6 {R : Type*} [CommSemiring R] (σ τ : R) :
    regOpenWeight σ τ 6 =
      68 * τ + 19 * σ + 17 * τ ^ 2 * σ + 5 * τ ^ 2 + 48 * τ * σ + 102 +
      5 * τ ^ 2 * σ ^ 2 + 2 * τ * σ ^ 2 + τ ^ 3 * σ ^ 2 := by
  rw [← evalBiv_regOpenBiv]
  have h : regOpenBiv 6 = [[102, 68, 5], [19, 48, 17], [0, 2, 5, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-- Coefficient of `z^7` in the open-end series `F(1) + G(1) + H(1)`. -/
theorem regOpenWeight_7 {R : Type*} [CommSemiring R] (σ τ : R) :
    regOpenWeight σ τ 7 =
      233 + 148 * τ * σ + 180 * τ + 21 * τ ^ 2 + σ ^ 2 + 24 * τ ^ 2 * σ ^ 2 +
      61 * τ ^ 2 * σ + 12 * τ * σ ^ 2 + 62 * σ + τ ^ 3 * σ ^ 3 +
      5 * τ ^ 3 * σ ^ 2 + 2 * τ ^ 3 * σ := by
  rw [← evalBiv_regOpenBiv]
  have h : regOpenBiv 7 =
      [[233, 180, 21], [62, 148, 61, 2], [1, 12, 24, 5], [0, 0, 0, 1]] := by rfl
  rw [h]; simp only [evalBiv, evalUni]; ring

/-! ## Exact Integer Sequences (OEIS Specializations) -/

/-- Valleyless Motzkin excursion counts (`σ = 0, τ = 1`, OEIS A004148) for `n = 0, ..., 7`. -/
theorem regExcursion_zero_one_seq :
    [0, 1, 2, 3, 4, 5, 6, 7].map (fun n ↦ regTotalWeight (0 : ℕ) 1 n 0) =
      [1, 1, 2, 4, 8, 17, 37, 82] := by
  simp_rw [← regTotalNat_eq]
  rfl

/-- Peakless Motzkin excursion counts (`σ = 1, τ = 0`, shifted OEIS A004148) for
`n = 0, ..., 7`. -/
theorem regExcursion_one_zero_seq :
    [0, 1, 2, 3, 4, 5, 6, 7].map (fun n ↦ regTotalWeight (1 : ℕ) 0 n 0) =
      [1, 1, 1, 2, 4, 8, 17, 37] := by
  simp_rw [← regTotalNat_eq]
  rfl

/-- Cornerless Motzkin excursion counts (`σ = 0, τ = 0`, OEIS A004149) for `n = 0, ..., 7`. -/
theorem regExcursion_zero_zero_seq :
    [0, 1, 2, 3, 4, 5, 6, 7].map (fun n ↦ regTotalWeight (0 : ℕ) 0 n 0) =
      [1, 1, 1, 2, 4, 8, 16, 33] := by
  simp_rw [← regTotalNat_eq]
  rfl

/-- Ordinary Motzkin excursion counts (`σ = 1, τ = 1`, OEIS A001006) for `n = 0, ..., 8`. -/
theorem regExcursion_one_one_seq :
    [0, 1, 2, 3, 4, 5, 6, 7, 8].map (fun n ↦ regTotalWeight (1 : ℕ) 1 n 0) =
      [1, 1, 2, 4, 9, 21, 51, 127, 323] := by
  simp_rw [← regTotalNat_eq]
  rfl

/-- Open-end valleyless Motzkin path counts (`σ = 0, τ = 1`) for `n = 0, ..., 10`. -/
theorem regOpen_zero_one_seq :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun n ↦ regOpenWeight (0 : ℕ) 1 n) =
      [1, 2, 5, 12, 29, 71, 175, 434, 1082, 2709, 6807] := by
  simp_rw [← regOpenNat_eq]
  rfl

/-- Open-end peakless Motzkin path counts (`σ = 1, τ = 0`, OEIS A091964) for `n = 0, ..., 10`. -/
theorem regOpen_one_zero_seq :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun n ↦ regOpenWeight (1 : ℕ) 0 n) =
      [1, 2, 4, 9, 21, 50, 121, 296, 730, 1812, 4521] := by
  simp_rw [← regOpenNat_eq]
  rfl

/-- Open-end cornerless Motzkin path counts (`σ = 0, τ = 0`, OEIS A308435) for
`n = 0, ..., 10`. -/
theorem regOpen_zero_zero_seq :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun n ↦ regOpenWeight (0 : ℕ) 0 n) =
      [1, 2, 4, 9, 20, 45, 102, 233, 535, 1234, 2857] := by
  simp_rw [← regOpenNat_eq]
  rfl

/-- Open-end ordinary Motzkin path counts (`σ = 1, τ = 1`, OEIS A005773) for `n = 0, ..., 10`. -/
theorem regOpen_one_one_seq :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun n ↦ regOpenWeight (1 : ℕ) 1 n) =
      [1, 2, 5, 13, 35, 96, 267, 750, 2123, 6046, 17303] := by
  simp_rw [← regOpenNat_eq]
  rfl

end Papers.arxiv_2501_13645
