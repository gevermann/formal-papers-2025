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

public import Papers.arxiv_2501_13645.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-Layer Automaton Equivalence and Bivariate Linear System for Regular Motzkin Paths

Combinatorial automaton equivalence, univariate layer recursions, bivariate functional equations,
and Cramer-elimination kernel identities for regular Motzkin paths weighted by peaks (`UD`,
variable `τ`) and valleys (`DU`, variable `σ`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13645.regLayerWeight_eq_sum`,
  `Papers.arxiv_2501_13645.regTotalWeight_eq_sum`: equivalence between the three-layer automaton
  recursion and weighted sums over canonical Motzkin paths.
* `Papers.arxiv_2501_13645.regTotalWeight_one_one`,
  `Papers.arxiv_2501_13645.regTotalWeight_one_zero`,
  `Papers.arxiv_2501_13645.regTotalWeight_zero_one`,
  `Papers.arxiv_2501_13645.regTotalWeight_zero_zero`,
  `Papers.arxiv_2501_13645.regTotalWeight_one_one_zero_eq_motzkin`,
  `Papers.arxiv_2501_13645.regExcursionSeries_one_one`: counting specializations for all,
  peakless, valleyless, and cornerless Motzkin paths and identification with `Nat.motzkin`.
* `Papers.arxiv_2501_13645.regFSeries_zero`, `Papers.arxiv_2501_13645.regFSeries_succ`,
  `Papers.arxiv_2501_13645.regGSeries_eq`, `Papers.arxiv_2501_13645.regHSeries_eq`:
  univariate generating-series recursions for the three automaton layers.
* `Papers.arxiv_2501_13645.regFGen_eq`, `Papers.arxiv_2501_13645.regGGen_eq`,
  `Papers.arxiv_2501_13645.X_mul_regHGen_eq`: bivariate functional equations in `(R⟦X⟧)⟦X⟧`.
* `Papers.arxiv_2501_13645.regNumF`, `Papers.arxiv_2501_13645.regNumG`,
  `Papers.arxiv_2501_13645.regNumH`, `Papers.arxiv_2501_13645.regKernelDenom_mul_regFGen`,
  `Papers.arxiv_2501_13645.regKernelDenom_mul_regGGen`,
  `Papers.arxiv_2501_13645.regKernelDenom_mul_regHGen`: explicit numerators and elimination
  identities for the regular Motzkin kernel system.
-/

public section

namespace Papers.arxiv_2501_13645

open Combinatorics PowerSeries

/-! ## Combinatorial Equivalence of the Three-Layer Automaton -/

private theorem sum_motzkinPath_split_layer {R : Type*} [AddCommMonoid R]
    {n j i : ℕ} (f : MotzkinPath n j i → R) :
    ∑ ω : MotzkinPath n j i, f ω =
      (∑ ω ∈ Finset.univ.filter (fun ω : MotzkinPath n j i ↦ motzkinEndLayer ω = .layerF),
        f ω) +
      (∑ ω ∈ Finset.univ.filter (fun ω : MotzkinPath n j i ↦ motzkinEndLayer ω = .layerG),
        f ω) +
      (∑ ω ∈ Finset.univ.filter (fun ω : MotzkinPath n j i ↦ motzkinEndLayer ω = .layerH),
        f ω) := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  cases motzkinEndLayer ω <;> simp

private theorem motzkinPath_zero_eq_nil (ω : MotzkinPath 0 0 0) :
    ω = MotzkinPath.nil 0 := by
  cases ω
  rfl

private theorem isEmpty_motzkinPath_zero_succ (i : ℕ) :
    IsEmpty (MotzkinPath 0 0 (i + 1)) :=
  ⟨fun ω ↦ nomatch ω⟩

private theorem sum_motzkinPath_succ_right {R : Type*} [AddCommMonoid R]
    {n j i : ℕ} (f : MotzkinPath (n + 1) j i → R) :
    ∑ ω : MotzkinPath (n + 1) j i, f ω =
      (match i with
        | 0 => 0
        | i' + 1 => ∑ ω : MotzkinPath n j i', f (ω.snoc .up (MotzkinStep.nextHeight?_up i'))) +
      (∑ ω : MotzkinPath n j i, f (ω.snoc .level (MotzkinStep.nextHeight?_level i))) +
      (∑ ω : MotzkinPath n j (i + 1), f (ω.snoc .down (MotzkinStep.nextHeight?_down_succ i))) := by
  cases i with
  | zero =>
      rw [← Equiv.sum_comp (MotzkinPath.equivSuccRight n j 0).symm]
      simp only [Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
      congr 1
  | succ i' =>
      rw [← Equiv.sum_comp (MotzkinPath.equivSuccRight n j (i' + 1)).symm]
      simp only [Fintype.sum_sum_type, add_assoc]
      congr 1

/-- Main automaton equivalence: `regLayerWeight σ τ n layer i` equals the sum of
`σ ^ countDU ω * τ ^ countUD ω` over all Motzkin paths of length `n` from height `0` to height `i`
ending in `layer`. -/
theorem regLayerWeight_eq_sum {R : Type*} [CommSemiring R] (σ τ : R) (n : ℕ)
    (layer : MotzkinLayer) (i : ℕ) :
    regLayerWeight σ τ n layer i =
      ∑ ω ∈ Finset.univ.filter (fun ω : MotzkinPath n 0 i ↦ motzkinEndLayer ω = layer),
        σ ^ countDU ω * τ ^ countUD ω := by
  induction n generalizing layer i with
  | zero =>
      cases i with
      | zero =>
          have huniv : (Finset.univ : Finset (MotzkinPath 0 0 0)) = {MotzkinPath.nil 0} := by
            ext ω
            simp [motzkinPath_zero_eq_nil ω]
          rw [huniv, Finset.sum_filter]
          cases layer <;> simp
      | succ i' =>
          have : IsEmpty (MotzkinPath 0 0 (i' + 1)) := isEmpty_motzkinPath_zero_succ i'
          cases layer <;> simp [Finset.univ_eq_empty]
  | succ n ih =>
      rw [Finset.sum_filter, sum_motzkinPath_succ_right]
      simp only [motzkinEndLayer_snoc_level, motzkinEndLayer_snoc_down]
      cases layer with
      | layerF =>
          simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero]
          cases i with
          | zero =>
              simp
          | succ i' =>
              simp only [motzkinEndLayer_snoc_up, ↓reduceIte]
              rw [sum_motzkinPath_split_layer]
              rw [regLayerWeight_succ_layerF_succ, ih .layerF i', ih .layerG i', ih .layerH i',
                Finset.mul_sum]
              congr 1
              · congr 1
                · refine Finset.sum_congr rfl fun ω hω ↦ ?_
                  have hl : motzkinEndLayer ω = .layerF := (Finset.mem_filter.mp hω).2
                  simp [countDU_snoc, countUD_snoc, hl]
                · refine Finset.sum_congr rfl fun ω hω ↦ ?_
                  have hl : motzkinEndLayer ω = .layerG := (Finset.mem_filter.mp hω).2
                  simp [countDU_snoc, countUD_snoc, hl]
              · refine Finset.sum_congr rfl fun ω hω ↦ ?_
                have hl : motzkinEndLayer ω = .layerH := (Finset.mem_filter.mp hω).2
                simp [countDU_snoc, countUD_snoc, hl, pow_succ, mul_comm, mul_assoc]
      | layerG =>
          cases i <;>
          · simp only [motzkinEndLayer_snoc_up, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
              zero_add, add_zero]
            rw [sum_motzkinPath_split_layer, regLayerWeight_succ_layerG, ih .layerF, ih .layerG,
              ih .layerH]
            congr 1
            · congr 1
              · refine Finset.sum_congr rfl fun ω _ ↦ ?_
                simp [countDU_snoc, countUD_snoc]
              · refine Finset.sum_congr rfl fun ω _ ↦ ?_
                simp [countDU_snoc, countUD_snoc]
            · refine Finset.sum_congr rfl fun ω _ ↦ ?_
              simp [countDU_snoc, countUD_snoc]
      | layerH =>
          cases i <;>
          · simp only [motzkinEndLayer_snoc_up, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
              zero_add]
            rw [sum_motzkinPath_split_layer, regLayerWeight_succ_layerH, ih .layerF, ih .layerG,
              ih .layerH, Finset.mul_sum]
            congr 1
            · congr 1
              · refine Finset.sum_congr rfl fun ω hω ↦ ?_
                have hl : motzkinEndLayer ω = .layerF := (Finset.mem_filter.mp hω).2
                simp [countDU_snoc, countUD_snoc, hl, pow_succ, mul_comm, mul_left_comm]
              · refine Finset.sum_congr rfl fun ω hω ↦ ?_
                have hl : motzkinEndLayer ω = .layerG := (Finset.mem_filter.mp hω).2
                simp [countDU_snoc, countUD_snoc, hl]
            · refine Finset.sum_congr rfl fun ω hω ↦ ?_
              have hl : motzkinEndLayer ω = .layerH := (Finset.mem_filter.mp hω).2
              simp [countDU_snoc, countUD_snoc, hl]

/-- Total automaton weight at length `n` and height `i` equals the weighted sum over all
`MotzkinPath n 0 i`. -/
theorem regTotalWeight_eq_sum {R : Type*} [CommSemiring R] (σ τ : R) (n i : ℕ) :
    regTotalWeight σ τ n i =
      ∑ ω : MotzkinPath n 0 i, σ ^ countDU ω * τ ^ countUD ω := by
  rw [regTotalWeight_def, regLayerWeight_eq_sum, regLayerWeight_eq_sum, regLayerWeight_eq_sum,
    ← sum_motzkinPath_split_layer]

/-- At `σ = τ = 1`, `regTotalWeight` counts all Motzkin paths of length `n` from `0` to `i`. -/
theorem regTotalWeight_one_one (n i : ℕ) :
    regTotalWeight (1 : ℕ) 1 n i = Fintype.card (MotzkinPath n 0 i) := by
  rw [regTotalWeight_eq_sum]
  simp

/-- At `σ = 1, τ = 0`, `regTotalWeight` counts peakless Motzkin paths of length `n` from `0` to
`i`. -/
theorem regTotalWeight_one_zero (n i : ℕ) :
    regTotalWeight (1 : ℕ) 0 n i = Fintype.card {ω : MotzkinPath n 0 i // IsPeakless ω} := by
  rw [regTotalWeight_eq_sum, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [one_pow, one_mul, isPeakless_iff]
  cases countUD ω <;> simp

/-- At `σ = 0, τ = 1`, `regTotalWeight` counts valleyless Motzkin paths of length `n` from `0` to
`i`. -/
theorem regTotalWeight_zero_one (n i : ℕ) :
    regTotalWeight (0 : ℕ) 1 n i = Fintype.card {ω : MotzkinPath n 0 i // IsValleyless ω} := by
  rw [regTotalWeight_eq_sum, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [one_pow, mul_one, isValleyless_iff]
  cases countDU ω <;> simp

/-- At `σ = τ = 0`, `regTotalWeight` counts cornerless Motzkin paths of length `n` from `0` to
`i`. -/
theorem regTotalWeight_zero_zero (n i : ℕ) :
    regTotalWeight (0 : ℕ) 0 n i = Fintype.card {ω : MotzkinPath n 0 i // IsCornerless ω} := by
  rw [regTotalWeight_eq_sum, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [isCornerless_iff]
  cases countDU ω <;> cases countUD ω <;> simp

/-- Every layer weight vanishes when the target height `i` exceeds the path length `n`. -/
theorem regLayerWeight_eq_zero_of_lt {R : Type*} [Semiring R] (σ τ : R) {n i : ℕ}
    (layer : MotzkinLayer) (h : n < i) :
    regLayerWeight σ τ n layer i = 0 := by
  induction n generalizing layer i with
  | zero =>
      cases i with
      | zero => omega
      | succ i' => cases layer <;> simp
  | succ n ih =>
      cases layer with
      | layerF =>
          cases i with
          | zero => simp
          | succ i' =>
              have hi : n < i' := Nat.lt_of_succ_lt_succ h
              simp [ih .layerF hi, ih .layerG hi, ih .layerH hi]
      | layerG =>
          have hi : n < i := Nat.lt_of_succ_lt h
          simp [ih .layerF hi, ih .layerG hi, ih .layerH hi]
      | layerH =>
          have hi : n < i + 1 := Nat.lt_of_succ_lt (Nat.lt_succ_of_lt h)
          simp [ih .layerF hi, ih .layerG hi, ih .layerH hi]

/-- The total automaton weight vanishes whenever `n < i`. -/
theorem regTotalWeight_eq_zero_of_lt {R : Type*} [Semiring R] (σ τ : R) {n i : ℕ} (h : n < i) :
    regTotalWeight σ τ n i = 0 := by
  rw [regTotalWeight_def, regLayerWeight_eq_zero_of_lt σ τ .layerF h,
    regLayerWeight_eq_zero_of_lt σ τ .layerG h, regLayerWeight_eq_zero_of_lt σ τ .layerH h,
    add_zero, add_zero]

private theorem regTotalWeight_one_one_eq_coeff_motzkinSeries {R : Type*} [CommSemiring R]
    (n i : ℕ) :
    regTotalWeight (1 : R) 1 n i = coeff n ((X * motzkinSeries R) ^ i * motzkinSeries R) := by
  have hM : X ^ 2 * motzkinSeries R ^ 2 + X * motzkinSeries R + 1 = motzkinSeries R :=
    motzkinSeries_eq R
  induction n generalizing i with
  | zero =>
      cases i with
      | zero =>
          simp [regTotalWeight_def, coeff_motzkinSeries]
      | succ i' =>
          have hpow : (X * motzkinSeries R) ^ (i' + 1) * motzkinSeries R =
              X * (motzkinSeries R * ((X * motzkinSeries R) ^ i' * motzkinSeries R)) := by
            ring
          rw [hpow, coeff_zero_X_mul]
          simp [regTotalWeight_def]
  | succ n ih =>
      cases i with
      | zero =>
          have h0 :
              regTotalWeight (1 : R) 1 (n + 1) 0 =
                regTotalWeight (1 : R) 1 n 0 + regTotalWeight (1 : R) 1 n 1 := by
            simp only [regTotalWeight_def, regLayerWeight_succ_layerF_zero,
              regLayerWeight_succ_layerG, regLayerWeight_succ_layerH, one_mul, zero_add]
          have hS0 :
              (X * motzkinSeries R) ^ 0 * motzkinSeries R =
                1 + X * ((X * motzkinSeries R) ^ 0 * motzkinSeries R) +
                  X * ((X * motzkinSeries R) ^ 1 * motzkinSeries R) := by
            calc
              (X * motzkinSeries R) ^ 0 * motzkinSeries R = motzkinSeries R := by simp
              _ = X ^ 2 * motzkinSeries R ^ 2 + X * motzkinSeries R + 1 := hM.symm
              _ = 1 + X * ((X * motzkinSeries R) ^ 0 * motzkinSeries R) +
                    X * ((X * motzkinSeries R) ^ 1 * motzkinSeries R) := by ring
          rw [h0, ih 0, ih 1]
          conv_rhs => rw [hS0]
          simp [coeff_succ_X_mul]
      | succ i' =>
          have hrec :
              regTotalWeight (1 : R) 1 (n + 1) (i' + 1) =
                regTotalWeight (1 : R) 1 n i' + regTotalWeight (1 : R) 1 n (i' + 1) +
                  regTotalWeight (1 : R) 1 n (i' + 2) := by
            simp only [regTotalWeight_def, regLayerWeight_succ_layerF_succ,
              regLayerWeight_succ_layerG, regLayerWeight_succ_layerH, one_mul]
          have hSi :
              (X * motzkinSeries R) ^ (i' + 1) * motzkinSeries R =
                X * ((X * motzkinSeries R) ^ i' * motzkinSeries R) +
                  X * ((X * motzkinSeries R) ^ (i' + 1) * motzkinSeries R) +
                  X * ((X * motzkinSeries R) ^ (i' + 2) * motzkinSeries R) := by
            calc
              (X * motzkinSeries R) ^ (i' + 1) * motzkinSeries R =
                  X * (X * motzkinSeries R) ^ i' * motzkinSeries R * motzkinSeries R := by ring
              _ = X * (X * motzkinSeries R) ^ i' * motzkinSeries R *
                    (X ^ 2 * motzkinSeries R ^ 2 + X * motzkinSeries R + 1) := by
                    congr 1
                    exact hM.symm
              _ = X * ((X * motzkinSeries R) ^ i' * motzkinSeries R) +
                    X * ((X * motzkinSeries R) ^ (i' + 1) * motzkinSeries R) +
                    X * ((X * motzkinSeries R) ^ (i' + 2) * motzkinSeries R) := by ring
          rw [hrec, ih i', ih (i' + 1), ih (i' + 2)]
          conv_rhs => rw [hSi]
          simp [coeff_succ_X_mul]

/-- At `σ = τ = 1`, the excursion generating series equals the classical Motzkin series. -/
theorem regExcursionSeries_one_one {R : Type*} [CommSemiring R] :
    regExcursionSeries (1 : R) 1 = motzkinSeries R := by
  ext n
  rw [coeff_regExcursionSeries, regTotalWeight_one_one_eq_coeff_motzkinSeries, pow_zero, one_mul]

/-- At `σ = τ = 1` and terminal height `0`, `regTotalWeight` equals the `n`-th Motzkin number. -/
theorem regTotalWeight_one_one_zero_eq_motzkin (n : ℕ) :
    regTotalWeight (1 : ℕ) 1 n 0 = Nat.motzkin n := by
  have h := congr_arg (coeff n) (regExcursionSeries_one_one (R := ℕ))
  simpa [coeff_regExcursionSeries, coeff_motzkinSeries] using h

/-! ## Univariate Layer Recursions -/

/-- Layer `F` vanishes at height `0`: `f_0(z) = 0`. -/
theorem regFSeries_zero {R : Type*} [CommSemiring R] (σ τ : R) :
    regFSeries σ τ 0 = 0 := by
  ext n
  cases n <;> simp

/-- Layer `F` height recursion: `f_{i+1}(z) = z f_i(z) + z g_i(z) + σ z h_i(z)`. -/
theorem regFSeries_succ {R : Type*} [CommSemiring R] (σ τ : R) (i : ℕ) :
    regFSeries σ τ (i + 1) =
      X * regFSeries σ τ i + X * regGSeries σ τ i + C σ * X * regHSeries σ τ i := by
  ext n
  cases n with
  | zero =>
      simp [mul_assoc]
  | succ n =>
      simp [mul_assoc, coeff_succ_X_mul]

/-- Layer `G` height recursion: `g_i(z) = [i = 0] + z f_i(z) + z g_i(z) + z h_i(z)`. -/
theorem regGSeries_eq {R : Type*} [CommSemiring R] (σ τ : R) (i : ℕ) :
    regGSeries σ τ i =
      (if i = 0 then 1 else 0) + X * regFSeries σ τ i + X * regGSeries σ τ i +
        X * regHSeries σ τ i := by
  ext n
  cases n with
  | zero =>
      cases i <;> simp
  | succ n =>
      cases i <;> simp [coeff_succ_X_mul]

/-- Layer `H` height recursion: `h_i(z) = τ z f_{i+1}(z) + z g_{i+1}(z) + z h_{i+1}(z)`. -/
theorem regHSeries_eq {R : Type*} [CommSemiring R] (σ τ : R) (i : ℕ) :
    regHSeries σ τ i =
      C τ * X * regFSeries σ τ (i + 1) + X * regGSeries σ τ (i + 1) +
        X * regHSeries σ τ (i + 1) := by
  ext n
  cases n with
  | zero =>
      simp [mul_assoc]
  | succ n =>
      simp [mul_assoc, coeff_succ_X_mul]

/-- The excursion generating series equals `g_0(z) + h_0(z)`. -/
theorem regExcursionSeries_eq_add {R : Type*} [CommSemiring R] (σ τ : R) :
    regExcursionSeries σ τ = regGSeries σ τ 0 + regHSeries σ τ 0 := by
  ext n
  have hf : regLayerWeight σ τ n .layerF 0 = 0 := by
    cases n <;> simp
  simp [regTotalWeight_def, hf]

/-! ## Bivariate Functional Equations -/

/-- Bivariate functional equation for `F(u)`:
`F(u) = z u F(u) + z u G(u) + σ z u H(u)`. -/
theorem regFGen_eq {R : Type*} [CommSemiring R] (σ τ : R) :
    regFGen σ τ =
      C X * X * regFGen σ τ + C X * X * regGGen σ τ + C (C σ * X) * X * regHGen σ τ := by
  refine PowerSeries.ext fun j ↦ ?_
  cases j with
  | zero =>
      simp [regFSeries_zero, mul_assoc]
  | succ j =>
      simp [regFSeries_succ, mul_assoc, coeff_succ_X_mul]

/-- Bivariate functional equation for `G(u)`:
`G(u) = 1 + z F(u) + z G(u) + z H(u)`. -/
theorem regGGen_eq {R : Type*} [CommSemiring R] (σ τ : R) :
    regGGen σ τ =
      1 + C X * regFGen σ τ + C X * regGGen σ τ + C X * regHGen σ τ := by
  refine PowerSeries.ext fun j ↦ ?_
  cases j with
  | zero =>
      simpa [← coeff_zero_eq_constantCoeff] using regGSeries_eq σ τ 0
  | succ j =>
      simpa using regGSeries_eq σ τ (j + 1)

/-- Bivariate functional equation for `H(u)` cleared of the denominator `u`:
`u H(u) = τ z F(u) + z (G(u) - G(0)) + z (H(u) - H(0))`. -/
theorem X_mul_regHGen_eq {R : Type*} [CommRing R] (σ τ : R) :
    X * regHGen σ τ =
      C (C τ * X) * regFGen σ τ +
        C X * (regGGen σ τ - C (regGSeries σ τ 0)) +
        C X * (regHGen σ τ - C (regHSeries σ τ 0)) := by
  refine PowerSeries.ext fun j ↦ ?_
  cases j with
  | zero =>
      simp only [mul_assoc, map_add, map_sub, map_mul, coeff_zero_X_mul, coeff_C_mul, coeff_C,
        ↓reduceIte, coeff_regFGen, coeff_regGGen, coeff_regHGen, regFSeries_zero, mul_zero,
        sub_self, add_zero]
  | succ j =>
      simpa [mul_assoc, coeff_succ_X_mul] using regHSeries_eq σ τ j

/-! ## Explicit Numerators and Linear System Elimination -/

/-- Explicit numerator for `F(u)` over the common kernel denominator `regKernelDenom σ τ`. -/
noncomputable def regNumF {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  -C (X : R⟦X⟧) * X *
    (C (C σ * X - X - C σ * X * regGSeries σ τ 0 - C σ * X * regHSeries σ τ 0 +
        C σ * X ^ 2 * regGSeries σ τ 0 + C σ * X ^ 2 * regHSeries σ τ 0 -
        X ^ 2 * regGSeries σ τ 0 - X ^ 2 * regHSeries σ τ 0) + X)

theorem regNumF_def {R : Type*} [CommRing R] (σ τ : R) :
    regNumF σ τ =
      -C (X : R⟦X⟧) * X *
        (C (C σ * X - X - C σ * X * regGSeries σ τ 0 - C σ * X * regHSeries σ τ 0 +
            C σ * X ^ 2 * regGSeries σ τ 0 + C σ * X ^ 2 * regHSeries σ τ 0 -
            X ^ 2 * regGSeries σ τ 0 - X ^ 2 * regHSeries σ τ 0) + X) := by
  rfl

/-- Explicit numerator for `G(u)` over the common kernel denominator `regKernelDenom σ τ`. -/
noncomputable def regNumG {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  C (X : R⟦X⟧) * X ^ 2 +
    C (C σ * X ^ 3 * regGSeries σ τ 0 - X ^ 3 * regGSeries σ τ 0 +
        C σ * X ^ 3 * regHSeries σ τ 0 - X ^ 3 * regHSeries σ τ 0 +
        C (τ * σ) * X ^ 2 - X ^ 2 - 1) * X +
    C (X ^ 2 * regGSeries σ τ 0 + X ^ 2 * regHSeries σ τ 0 + X)

theorem regNumG_def {R : Type*} [CommRing R] (σ τ : R) :
    regNumG σ τ =
      C (X : R⟦X⟧) * X ^ 2 +
        C (C σ * X ^ 3 * regGSeries σ τ 0 - X ^ 3 * regGSeries σ τ 0 +
            C σ * X ^ 3 * regHSeries σ τ 0 - X ^ 3 * regHSeries σ τ 0 +
            C (τ * σ) * X ^ 2 - X ^ 2 - 1) * X +
        C (X ^ 2 * regGSeries σ τ 0 + X ^ 2 * regHSeries σ τ 0 + X) := by
  rfl

/-- Explicit numerator for `H(u)` over the common kernel denominator `regKernelDenom σ τ`. -/
noncomputable def regNumH {R : Type*} [CommRing R] (σ τ : R) : (R⟦X⟧)⟦X⟧ :=
  -C (X : R⟦X⟧) *
    (C (-X + X * regHSeries σ τ 0 + C τ * X + X * regGSeries σ τ 0) * X +
      C (1 - regGSeries σ τ 0 - regHSeries σ τ 0 +
          X * regGSeries σ τ 0 + X * regHSeries σ τ 0))

theorem regNumH_def {R : Type*} [CommRing R] (σ τ : R) :
    regNumH σ τ =
      -C (X : R⟦X⟧) *
        (C (-X + X * regHSeries σ τ 0 + C τ * X + X * regGSeries σ τ 0) * X +
          C (1 - regGSeries σ τ 0 - regHSeries σ τ 0 +
              X * regGSeries σ τ 0 + X * regHSeries σ τ 0)) := by
  rfl

private theorem regKernelDenom_mul_all {R : Type*} [CommRing R] (σ τ : R) :
    regKernelDenom σ τ * regFGen σ τ = regNumF σ τ ∧
    regKernelDenom σ τ * regGGen σ τ = regNumG σ τ ∧
    regKernelDenom σ τ * regHGen σ τ = regNumH σ τ := by
  have hF := regFGen_eq σ τ
  have hG := regGGen_eq σ τ
  have hH := X_mul_regHGen_eq σ τ
  rw [regKernelDenom_def, regKernelB_def, regNumF_def, regNumG_def, regNumH_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one] at hF hG hH ⊢
  let z : (R⟦X⟧)⟦X⟧ := C (X : R⟦X⟧)
  let u : (R⟦X⟧)⟦X⟧ := X
  let s : (R⟦X⟧)⟦X⟧ := C (C σ)
  let t : (R⟦X⟧)⟦X⟧ := C (C τ)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination
      (z + z * u - u) * hF +
      (z ^ 2 * u - s * z ^ 2 * u - z * u ^ 2) * hG -
      (z ^ 2 * u + s * z * u - s * z ^ 2 * u) * hH
  · linear_combination
      (z ^ 2 - t * z ^ 2 - z * u) * hF +
      (z + z * u ^ 2 - z ^ 2 * u + s * t * z ^ 2 * u - u) * hG -
      (z - z ^ 2 * u + s * z ^ 2 * u) * hH
  · linear_combination
      (t * z ^ 2 - z ^ 2 - t * z) * hF +
      (z ^ 2 * u - t * z ^ 2 * u - z) * hG -
      (1 - z - z * u) * hH

/-- Elimination of `G(u)` and `H(u)` from the bivariate linear system yields
`regKernelDenom σ τ * regFGen σ τ = regNumF σ τ`. -/
theorem regKernelDenom_mul_regFGen {R : Type*} [CommRing R] (σ τ : R) :
    regKernelDenom σ τ * regFGen σ τ = regNumF σ τ :=
  (regKernelDenom_mul_all σ τ).1

/-- Elimination of `F(u)` and `H(u)` from the bivariate linear system yields
`regKernelDenom σ τ * regGGen σ τ = regNumG σ τ`. -/
theorem regKernelDenom_mul_regGGen {R : Type*} [CommRing R] (σ τ : R) :
    regKernelDenom σ τ * regGGen σ τ = regNumG σ τ :=
  (regKernelDenom_mul_all σ τ).2.1

/-- Elimination of `F(u)` and `G(u)` from the bivariate linear system yields
`regKernelDenom σ τ * regHGen σ τ = regNumH σ τ`. -/
theorem regKernelDenom_mul_regHGen {R : Type*} [CommRing R] (σ τ : R) :
    regKernelDenom σ τ * regHGen σ τ = regNumH σ τ :=
  (regKernelDenom_mul_all σ τ).2.2

end Papers.arxiv_2501_13645
