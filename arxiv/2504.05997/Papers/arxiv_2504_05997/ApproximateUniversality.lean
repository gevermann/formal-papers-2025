module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Kurkin, Kevin Shen, Susanne Pielawa,
   Hao Wang, Vedran Dunjko, "Note on the Universality of Parameterized IQP Circuits with Hidden
   Units for Generating Probability Distributions", arXiv:2504.05997,
   https://arxiv.org/abs/2504.05997. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2504_05997.Defs

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Approximate Universality of IQP-QCBMs with Hidden Units (Lemma 1)

This module formalizes Section 3.1 (`Approximate universality`, Lemma 1,
`main.tex:123-179`, `arXiv:2504.05997`):

* `binaryPhaseOfFun`: binary (`{0, π}`) phase assignment `θ_{j,k} = π · (v(j) · k)` associated
  with any function `v : (Fin m → Bool) → (Fin n → Bool)`.
* `iqpHiddenMarginal_binaryPhaseOfFun`: the marginal output distribution on the final `n` qubits
  under `binaryPhaseOfFun v` equals the exact empirical fiber distribution
  `b ↦ |{j ∈ {0,1}^m | v(j) = b}| / 2^m`.
* `lemma1_approx_universality_bound`: non-asymptotic bound showing that for every `p : PMF
  (Fin n → Bool)` and every `m : ℕ`, there exist real `{0, π}`-valued phases `θ` on `m + n`
  qubits with `dist p (iqpHiddenMarginal m n θ) ≤ (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ m)`.
* `lemma1_approx_universality`: the asymptotic statement
  `dist p (iqpHiddenMarginal m n (θ m)) =O[atTop] (fun m ↦ 1 / (2 : ℝ) ^ (m - n))`, together with
  its Pauli-`X` gate-sequence corollary `lemma1_approx_universality_pauliX`.
-/

public section

namespace Papers.arxiv_2504_05997

open Cslib.Quantum Cslib.BitString Cslib.Probability.PMF Matrix Finset Filter Asymptotics

/-- Real `{0, π}` phase assignment `θ_{j,k} = π · (v(j) · k)` associated with a mapping
`v : (Fin m → Bool) → (Fin n → Bool)` (`main.tex:124, 140-156`). -/
noncomputable def binaryPhaseOfFun {m n : ℕ} (v : (Fin m → Bool) → (Fin n → Bool)) :
    (Fin m → Bool) → (Fin n → Bool) → ℝ :=
  fun j k ↦ if v j ⬝ᵥ k then Real.pi else 0

/-- Every phase in `binaryPhaseOfFun v` takes values in `{0, π}`. -/
theorem binaryPhaseOfFun_mem_zero_pi {m n : ℕ} (v : (Fin m → Bool) → (Fin n → Bool))
    (j : Fin m → Bool) (k : Fin n → Bool) :
    binaryPhaseOfFun v j k = 0 ∨ binaryPhaseOfFun v j k = Real.pi := by
  unfold binaryPhaseOfFun
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem exp_I_binaryPhaseOfFun {m n : ℕ} (v : (Fin m → Bool) → (Fin n → Bool))
    (j : Fin m → Bool) (k : Fin n → Bool) :
    Complex.exp (Complex.I * (binaryPhaseOfFun v j k : ℂ)) = (signVal (v j ⬝ᵥ k) : ℂ) := by
  unfold binaryPhaseOfFun
  cases h : v j ⬝ᵥ k
  · simp [signVal_false]
  · simp [signVal_true, mul_comm Complex.I, Complex.exp_pi_mul_I]

private theorem iqpThreeLayer_binaryPhaseOfFun_run_apply {m n : ℕ}
    (v : (Fin m → Bool) → (Fin n → Bool)) (a : Fin m → Bool) (b : Fin n → Bool) :
    ((iqpThreeLayerCircuit (combinePhases (binaryPhaseOfFun v))).run (fun _ ↦ false)).ofLp
        (Fin.append a b) =
      ((((2 : ℝ) ^ m)⁻¹ * ∑ j ∈ Finset.univ.filter fun j ↦ v j = b, signVal (a ⬝ᵥ j) : ℝ) :
        ℂ) := by
  rw [iqpThreeLayerCircuit_run_eq_hadamard_umaState]
  change ∑ z : Fin (m + n) → Bool,
      (hadamardLayer (m + n)).matrix.val (Fin.append a b) z *
        (umaState (combinePhases (binaryPhaseOfFun v))).ofLp z = _
  simp only [hadamardLayer_matrix_apply, umaState_apply]
  rw [← Equiv.sum_comp (bitSplitEquiv m n).symm, Fintype.sum_prod_type]
  simp only [bitSplitEquiv_symm_apply, combinePhases_append, exp_I_binaryPhaseOfFun]
  have hdot : ∀ (j : Fin m → Bool) (k : Fin n → Bool),
      Fin.append a b ⬝ᵥ Fin.append j k = (a ⬝ᵥ j ^^ b ⬝ᵥ k) := by
    intro j k
    change ∑ i : Fin (m + n), Fin.append a b i * Fin.append j k i =
      (∑ i : Fin m, a i * j i) + (∑ l : Fin n, b l * k l)
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun l _ ↦ by simp [Fin.append_right]
  have hscale :
      (((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) =
        (((2 : ℝ) ^ (m + n))⁻¹ : ℝ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hinner : ∀ j : Fin m → Bool,
      ∑ k : Fin n → Bool,
        ((((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) *
            (signVal (Fin.append a b ⬝ᵥ Fin.append j k) : ℂ)) *
          ((((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) * (signVal (v j ⬝ᵥ k) : ℂ)) =
        (((2 : ℝ) ^ (m + n))⁻¹ : ℝ) * (signVal (a ⬝ᵥ j) : ℂ) *
          (if b = v j then ((2 : ℝ) ^ n : ℂ) else 0) := by
    intro j
    have hterm : ∀ k : Fin n → Bool,
        ((((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) *
            (signVal (Fin.append a b ⬝ᵥ Fin.append j k) : ℂ)) *
          ((((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) * (signVal (v j ⬝ᵥ k) : ℂ)) =
          (((2 : ℝ) ^ (m + n))⁻¹ : ℝ) * (signVal (a ⬝ᵥ j) : ℂ) *
            ((signVal (b ⬝ᵥ k) : ℂ) * (signVal (v j ⬝ᵥ k) : ℂ)) := by
      intro k
      rw [hdot, signVal_xor, Complex.ofReal_mul]
      calc
        ((((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) *
            ((signVal (a ⬝ᵥ j) : ℂ) * (signVal (b ⬝ᵥ k) : ℂ))) *
          ((((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) * (signVal (v j ⬝ᵥ k) : ℂ))
          = ((((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (2 ^ (m + n)))⁻¹ : ℝ) : ℂ)) *
            (signVal (a ⬝ᵥ j) : ℂ) *
            ((signVal (b ⬝ᵥ k) : ℂ) * (signVal (v j ⬝ᵥ k) : ℂ)) := by ring
        _ = (((2 : ℝ) ^ (m + n))⁻¹ : ℝ) * (signVal (a ⬝ᵥ j) : ℂ) *
            ((signVal (b ⬝ᵥ k) : ℂ) * (signVal (v j ⬝ᵥ k) : ℂ)) := by rw [hscale]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have horth := sum_signVal_dotProduct_mul_signVal_dotProduct b (v j)
    have hcast :
        (∑ k : Fin n → Bool, (signVal (b ⬝ᵥ k) : ℂ) * (signVal (v j ⬝ᵥ k) : ℂ)) =
          ((∑ k : Fin n → Bool, signVal (b ⬝ᵥ k) * signVal (v j ⬝ᵥ k) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, horth, Fintype.card_fin]
    split_ifs <;> simp
  simp_rw [hinner]
  have h2n : ((2 : ℝ) ^ (m + n))⁻¹ * (2 : ℝ) ^ n = ((2 : ℝ) ^ m)⁻¹ := by
    rw [pow_add, mul_inv]
    have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hne]
  push_cast
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hvb : v j = b
  · simp only [hvb, ↓reduceIte]
    have h2nC : (((2 : ℝ) ^ (m + n))⁻¹ : ℂ) * ((2 : ℝ) ^ n : ℂ) = (((2 : ℝ) ^ m)⁻¹ : ℂ) := by
      exact_mod_cast h2n
    calc
      (((2 : ℝ) ^ (m + n))⁻¹ : ℂ) * (signVal (a ⬝ᵥ j) : ℂ) * ((2 : ℝ) ^ n : ℂ)
        = ((((2 : ℝ) ^ (m + n))⁻¹ : ℂ) * ((2 : ℝ) ^ n : ℂ)) * (signVal (a ⬝ᵥ j) : ℂ) := by ring
      _ = (((2 : ℝ) ^ m)⁻¹ : ℂ) * (signVal (a ⬝ᵥ j) : ℂ) := by rw [h2nC]
  · have hbv : b ≠ v j := Ne.symm hvb
    simp [hvb, hbv]

/-- Marginal output distribution on the final `n` qubits under `binaryPhaseOfFun v`:
`q_θ(b) = |{j ∈ {0,1}^m | v(j) = b}| / 2^m` (`main.tex:146`, Eq. (3)). -/
theorem iqpHiddenMarginal_binaryPhaseOfFun {m n : ℕ} (v : (Fin m → Bool) → (Fin n → Bool))
    (b : Fin n → Bool) :
    iqpHiddenMarginal m n (binaryPhaseOfFun v) b =
      ENNReal.ofReal ((#(Finset.univ.filter fun j ↦ v j = b) : ℝ) / (2 : ℝ) ^ m) := by
  rw [iqpHiddenMarginal_eq_measureDensity_reduced, POVM.measureDensity_apply,
    POVM.densityProb_basis, iqpHiddenReducedDensity_apply]
  congr 1
  rw [Complex.re_sum]
  have hterm : ∀ a : Fin m → Bool,
      (iqpFullDensity m n (binaryPhaseOfFun v) (a, b) (a, b)).re =
        (((2 : ℝ) ^ m)⁻¹) ^ 2 *
          (∑ j : Fin m → Bool, (if v j = b then (1 : ℝ) else 0) * signVal (j ⬝ᵥ a)) ^ 2 := by
    intro a
    simp only [iqpFullDensity_apply, pureState_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re, iqpThreeLayer_binaryPhaseOfFun_run_apply,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [mul_pow]
    congr 2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [dotProduct_comm]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_sq_sum_mul_signVal_dotProduct, Fintype.card_fin]
  have hcard : ∑ j : Fin m → Bool, (if v j = b then (1 : ℝ) else 0) ^ 2 =
      (#(Finset.univ.filter fun j ↦ v j = b) : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> norm_num
  rw [hcard]
  have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h2ne]

private lemma list_sum_map_toList_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  change (Multiset.map f (s.toList : Multiset α)).sum = _
  rw [Finset.coe_toList]
  rfl

private theorem exists_fun_card_filter_eq {m n : ℕ} (c : (Fin n → Bool) → ℕ)
    (hsum : ∑ b : Fin n → Bool, c b = 2 ^ m) :
    ∃ v : (Fin m → Bool) → (Fin n → Bool),
      ∀ b : Fin n → Bool, #(Finset.univ.filter fun j ↦ v j = b) = c b := by
  let L : List (Fin n → Bool) :=
    (Finset.univ.toList).flatMap fun b ↦ List.replicate (c b) b
  have hlen : L.length = 2 ^ m := by
    rw [List.length_flatMap]
    have hmap :
        ((Finset.univ.toList).map fun b ↦ (List.replicate (c b) b).length) =
          (Finset.univ.toList).map c := by
      refine List.map_congr_left fun b _ ↦ List.length_replicate
    rw [hmap, list_sum_map_toList_nat, hsum]
  let e : (Fin m → Bool) ≃ Fin L.length :=
    (equivFin m).trans (finCongr hlen.symm)
  let v : (Fin m → Bool) → (Fin n → Bool) := fun j ↦ L.get (e j)
  refine ⟨v, fun b ↦ ?_⟩
  have hcount : L.count b = c b := by
    rw [List.count_flatMap, list_sum_map_toList_nat]
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hxb
      simp [List.count_replicate, hxb]
    · simp
  have hcard : #(Finset.univ.filter fun j : Fin m → Bool ↦ v j = b) =
      #(Finset.univ.filter fun idx : Fin L.length ↦ L.get idx = b) := by
    refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ hEq
      exact e.injective hEq
    · intro idx hidx
      refine ⟨e.symm idx, ?_, e.apply_symm_apply idx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v, e.apply_symm_apply] at hidx ⊢
      exact hidx
  rw [hcard, ← hcount]
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  have hfin : #(Finset.univ.filter fun idx : Fin L.length ↦ L.get idx = b) =
      ((List.finRange L.length).filter fun idx ↦ decide (L.get idx = b)).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange L.length).filter _)]
    congr 1
    ext idx
    simp
  rw [hfin]
  have hmapL : L = (List.finRange L.length).map L.get := (List.map_get_finRange L).symm
  conv_rhs => rw [hmapL]
  rw [List.filter_map, List.length_map]
  rfl

/-- **Lemma 1 (explicit non-asymptotic bound)** (`main.tex:125-179`): for any probability
distribution `p` over `{0,1}^n` and any `m : ℕ` hidden qubits, there exists a `{0, π}`-valued
phase assignment `θ` on `m + n` qubits whose marginal distribution `q_θ` on the final `n` qubits
satisfies
`dist p q_θ ≤ 2^n / (2 · 2^m) = (1/2) · 2^{-(m - n)}`. -/
theorem lemma1_approx_universality_bound (m n : ℕ) (p : PMF (Fin n → Bool)) :
    ∃ θ : (Fin m → Bool) → (Fin n → Bool) → ℝ,
      (∀ j k, θ j k = 0 ∨ θ j k = Real.pi) ∧
      dist p (iqpHiddenMarginal m n θ) ≤ (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ m) := by
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (equivFin n).symm
  let pReal : Fin (2 ^ n) → ℝ := fun j ↦ (p (e j)).toReal
  have hp_nonneg : ∀ j, 0 ≤ pReal j := fun _ ↦ ENNReal.toReal_nonneg
  have hp_sum : ∑ j : Fin (2 ^ n), pReal j = 1 := by
    have hsum1 : ∑ b : Fin n → Bool, p b = 1 := by
      simpa [tsum_fintype] using p.tsum_coe
    have hne : ∀ b : Fin n → Bool, p b ≠ ⊤ := fun b ↦ p.apply_ne_top b
    have hreal : ∑ b : Fin n → Bool, (p b).toReal = 1 := by
      rw [← ENNReal.toReal_sum fun b _ ↦ hne b, hsum1, ENNReal.toReal_one]
    exact (Equiv.sum_comp e fun b ↦ (p b).toReal).trans hreal
  let fl : Fin (2 ^ n) → ℕ := fun j ↦ Nat.floor ((2 : ℝ) ^ m * pReal j)
  have hfl_le : ∀ j, (fl j : ℝ) ≤ (2 : ℝ) ^ m * pReal j := fun j ↦
    Nat.floor_le (by positivity [hp_nonneg j])
  have hfl_lt : ∀ j, (2 : ℝ) ^ m * pReal j < (fl j : ℝ) + 1 := fun j ↦
    Nat.lt_floor_add_one _
  let S : ℕ := ∑ j : Fin (2 ^ n), fl j
  have hS_le : S ≤ 2 ^ m := by
    have hreal : (S : ℝ) ≤ (2 : ℝ) ^ m := by
      calc
        (S : ℝ) = ∑ j : Fin (2 ^ n), (fl j : ℝ) := by simp [S]
        _ ≤ ∑ j : Fin (2 ^ n), (2 : ℝ) ^ m * pReal j :=
            Finset.sum_le_sum fun j _ ↦ hfl_le j
        _ = (2 : ℝ) ^ m * ∑ j : Fin (2 ^ n), pReal j := (Finset.mul_sum _ _ _).symm
        _ = (2 : ℝ) ^ m := by rw [hp_sum, mul_one]
    exact_mod_cast hreal
  let r : ℕ := 2 ^ m - S
  have hr_le : r ≤ 2 ^ n := by
    have hreal : ((2 ^ m : ℕ) : ℝ) < (S : ℝ) + (2 ^ n : ℕ) := by
      calc
        ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m * ∑ j : Fin (2 ^ n), pReal j := by
            rw [hp_sum, mul_one]; norm_cast
        _ = ∑ j : Fin (2 ^ n), (2 : ℝ) ^ m * pReal j := Finset.mul_sum _ _ _
        _ < ∑ j : Fin (2 ^ n), ((fl j : ℝ) + 1) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hfl_lt j
        _ = (S : ℝ) + (2 ^ n : ℕ) := by
            rw [Finset.sum_add_distrib]
            simp [S]
    have hnat : 2 ^ m < S + 2 ^ n := by exact_mod_cast hreal
    omega
  let cFin : Fin (2 ^ n) → ℕ := fun j ↦ if j.val < r then fl j + 1 else fl j
  have hcFin_sum : ∑ j : Fin (2 ^ n), cFin j = 2 ^ m := by
    have hsplit : ∑ j : Fin (2 ^ n), cFin j =
        S + #(Finset.univ.filter fun j : Fin (2 ^ n) ↦ j.val < r) := by
      calc
        ∑ j : Fin (2 ^ n), cFin j
          = ∑ j : Fin (2 ^ n), (fl j + if j.val < r then 1 else 0) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [cFin]
              split_ifs <;> omega
        _ = S + ∑ j : Fin (2 ^ n), (if j.val < r then 1 else 0) := by
              rw [Finset.sum_add_distrib]
        _ = S + #(Finset.univ.filter fun j : Fin (2 ^ n) ↦ j.val < r) := by
              rw [Finset.card_filter]
    have hcard_lt : #(Finset.univ.filter fun j : Fin (2 ^ n) ↦ j.val < r) = r := by
      trans #(Finset.univ : Finset (Fin r))
      · refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ hEq
          exact Fin.ext (by simpa using congrArg Fin.val hEq)
        · intro k _
          refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hr_le⟩, ?_, rfl⟩
          simp [k.isLt]
      · simp
    rw [hsplit, hcard_lt]
    omega
  let c : (Fin n → Bool) → ℕ := fun b ↦ cFin (e.symm b)
  have hc_sum : ∑ b : Fin n → Bool, c b = 2 ^ m := by
    simpa [c] using (Equiv.sum_comp e.symm cFin).trans hcFin_sum
  obtain ⟨v, hv⟩ := exists_fun_card_filter_eq c hc_sum
  refine ⟨binaryPhaseOfFun v, binaryPhaseOfFun_mem_zero_pi v, ?_⟩
  rw [Cslib.Probability.PMF.dist_eq]
  have hterm_le : ∀ b : Fin n → Bool,
      |(p b).toReal - (iqpHiddenMarginal m n (binaryPhaseOfFun v) b).toReal| ≤
        ((2 : ℝ) ^ m)⁻¹ := by
    intro b
    let j : Fin (2 ^ n) := e.symm b
    have hq : (iqpHiddenMarginal m n (binaryPhaseOfFun v) b).toReal =
      (cFin j : ℝ) / (2 : ℝ) ^ m := by
      rw [iqpHiddenMarginal_binaryPhaseOfFun, hv b, ENNReal.toReal_ofReal (by positivity)]
    have hp_eq : (p b).toReal = pReal j := by
      simp [pReal, j]
    rw [hq, hp_eq]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hlo : (fl j : ℝ) / (2 : ℝ) ^ m ≤ pReal j := by
      rw [div_le_iff₀ h2pos]
      simpa [mul_comm] using hfl_le j
    have hhi : pReal j < ((fl j : ℝ) + 1) / (2 : ℝ) ^ m := by
      rw [lt_div_iff₀ h2pos]
      simpa [mul_comm] using hfl_lt j
    have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := inv_pos.mpr h2pos
    have hsub : ((fl j : ℝ) + 1) / (2 : ℝ) ^ m - (fl j : ℝ) / (2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by
      field_simp [h2pos.ne']
      ring
    simp only [cFin]
    split_ifs with hlt
    · push_cast
      rw [abs_le]
      constructor
      · linarith
      · linarith
    · rw [abs_le]
      constructor
      · linarith
      · linarith
  calc
    (∑ b : Fin n → Bool,
        |(p b).toReal - (iqpHiddenMarginal m n (binaryPhaseOfFun v) b).toReal|) / 2
      ≤ (∑ _b : Fin n → Bool, ((2 : ℝ) ^ m)⁻¹) / 2 := by
          gcongr with b _
          exact hterm_le b
    _ = (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ m) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring

/-- **Lemma 1** (`main.tex:125-131`, *Asymptotic approximate universality of IQP-QCBM with hidden
units*): for any probability distribution `p` over `{0,1}^n`, there exists a family of `{0, π}`
parameter settings `θ_m` on `m + n` qubits whose marginal distribution `q_{θ_m}` on the final `n`
qubits satisfies `dist p q_{θ_m} = O(1 / 2^{m - n})` as `m → ∞`. -/
theorem lemma1_approx_universality (n : ℕ) (p : PMF (Fin n → Bool)) :
    ∃ θ : (m : ℕ) → (Fin m → Bool) → (Fin n → Bool) → ℝ,
      (∀ m j k, θ m j k = 0 ∨ θ m j k = Real.pi) ∧
      (fun m : ℕ ↦ dist p (iqpHiddenMarginal m n (θ m))) =O[atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (m - n)) := by
  classical
  let θ : (m : ℕ) → (Fin m → Bool) → (Fin n → Bool) → ℝ :=
    fun m ↦ Classical.choose (lemma1_approx_universality_bound m n p)
  have hθ : ∀ m, (∀ j k, θ m j k = 0 ∨ θ m j k = Real.pi) ∧
      dist p (iqpHiddenMarginal m n (θ m)) ≤ (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ m) :=
    fun m ↦ Classical.choose_spec (lemma1_approx_universality_bound m n p)
  refine ⟨θ, fun m ↦ (hθ m).1, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  have hdist_nonneg : 0 ≤ dist p (iqpHiddenMarginal m n (θ m)) := dist_nonneg
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - n) * (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  have hpos : 0 < (2 : ℝ) ^ (m - n) := by positivity
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [Real.norm_of_nonneg hdist_nonneg, Real.norm_of_nonneg (by positivity)]
  calc
    dist p (iqpHiddenMarginal m n (θ m))
      ≤ (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ m) := (hθ m).2
    _ = (1 / 2) * (1 / (2 : ℝ) ^ (m - n)) := by
        rw [hpow]
        field_simp [h2n_ne, hpos.ne']

/-- Pauli-`X` circuit form of **Lemma 1** (`main.tex:97-105, 125-131`): the approximating circuits
can be realized directly as sequences of parameterized Pauli-`X` exponential gates
`exp(i θ_j X_j)` on `m + n` qubits. -/
theorem lemma1_approx_universality_pauliX (n : ℕ) (p : PMF (Fin n → Bool)) :
    ∃ gates : (m : ℕ) → List ((Fin (m + n) → Bool) × ℝ),
      (∀ m, ∀ g ∈ gates m, g.1 ≠ 0) ∧
      (fun m : ℕ ↦
        dist p (iqpSubsetMarginal (iqpPauliXCircuit (gates m))
          ⟨Fin.natAdd m, Fin.natAdd_injective n m⟩)) =O[atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (m - n)) := by
  classical
  obtain ⟨θ, _, hbigO⟩ := lemma1_approx_universality n p
  let gates : (m : ℕ) → List ((Fin (m + n) → Bool) × ℝ) := fun m ↦
    Classical.choose (exists_iqpPauliXCircuit_nonempty_measure_eq (combinePhases (θ m)))
  have hgates : ∀ m, (∀ g ∈ gates m, g.1 ≠ 0) ∧
      (iqpPauliXCircuit (gates m)).measure (fun _ ↦ false) =
        (iqpThreeLayerCircuit (combinePhases (θ m))).measure (fun _ ↦ false) :=
    fun m ↦ Classical.choose_spec
      (exists_iqpPauliXCircuit_nonempty_measure_eq (combinePhases (θ m)))
  refine ⟨gates, fun m ↦ (hgates m).1, ?_⟩
  have heq : (fun m : ℕ ↦
      dist p (iqpSubsetMarginal (iqpPauliXCircuit (gates m))
        ⟨Fin.natAdd m, Fin.natAdd_injective n m⟩)) =
      (fun m : ℕ ↦ dist p (iqpHiddenMarginal m n (θ m))) := by
    funext m
    rw [iqpHiddenMarginal_eq_subsetMarginal,
      iqpSubsetMarginal_congr_measure _ (hgates m).2]
  rw [heq]
  exact hbigO

end Papers.arxiv_2504_05997
