module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kawałek and Armin Weiß, "Violating
   Constant Degree Hypothesis Requires Breaking Symmetry", lipics-stacs-2025-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_stacs_2025_58.CircuitConstruction
public import Papers.lipics_stacs_2025_58.Circuits
public import Papers.lipics_stacs_2025_58.Periodicity

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Papers.lipics_stacs_2025_58.Hypergraph
import Papers.lipics_stacs_2025_58.PrimitiveIndex
import Papers.lipics_stacs_2025_58.SymmetryPurification

/-!
# Main Theorems of `lipics-stacs-2025-58`

This file formalizes the core structural and lower-bound theorems of `lipics-stacs-2025-58`
(DOI: `10.4230/LIPIcs.STACS.2025.58`):
- **Theorem 1** (`theorem_1`): Periodicity `p^{k_p} q^{k_q}` for symmetric `MOD_q ∘ MOD_p ∘ AND_d`
  circuits of size `s < 2^{n/9}`.
- **Theorem 21** (`theorem_21_of_lt_sqrt`, `theorem_21_of_exists_large_and`,
  `theorem_21_unconditional`): Exponential lower bounds for `AND_n` when `d ≤ n - √n`.
- **Theorem 3** (`theorem_3`): Lower bound `2^{n/(2dpq)}` for all primes `p, q` and `d ≤ √n`.
- **Corollary 4** (`corollary_4`): Constant Degree Hypothesis holds for symmetric circuits with
  prime `p`.
-/

public section

namespace Papers.lipics_stacs_2025_58

open Finset

section Helpers

private theorem exists_maximal_fullySymmetric {p : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (G : LabeledHypergraph p V) (C₀ : Finset V) (hC₀ : G.IsFullySymmetric C₀) :
    ∃ C : Finset V,
      C₀ ⊆ C ∧
      G.IsFullySymmetric C ∧
      (∀ D : Finset V, G.IsFullySymmetric D → C ⊆ D → D = C) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let fsSets : Finset (Finset V) :=
    Finset.univ.filter fun D : Finset V ↦ C₀ ⊆ D ∧ G.IsFullySymmetric D
  have hne : fsSets.Nonempty := ⟨C₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subset.rfl, hC₀⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image fsSets Finset.card hne
  obtain ⟨_, hsub, hCfs⟩ := Finset.mem_filter.1 hCmem
  refine ⟨C, hsub, hCfs, fun D hD hCD ↦ ?_⟩
  have hDmem : D ∈ fsSets := Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub.trans hCD, hD⟩
  exact (Finset.eq_of_subset_of_card_le hCD (hCmax D hDmem)).symm

private theorem two_pow_mul_factorial_le_descFactorial :
    ∀ k n : ℕ, 2 * k ≤ n → 2 ^ k * Nat.factorial k ≤ n.descFactorial k
  | 0, _, _ => by simp
  | k + 1, n, hk => by
    have hih := two_pow_mul_factorial_le_descFactorial k (n - 1) (by omega)
    have hdesc : n.descFactorial (k + 1) =
        ∏ i ∈ Finset.range (k + 1), (n - i) := Nat.descFactorial_eq_prod_range n (k + 1)
    have hdesc_prev : (n - 1).descFactorial k =
        ∏ i ∈ Finset.range k, (n - 1 - i) := Nat.descFactorial_eq_prod_range (n - 1) k
    have hprod_eq : n.descFactorial (k + 1) = n * (n - 1).descFactorial k := by
      rw [hdesc, Finset.prod_range_succ', Nat.sub_zero, hdesc_prev, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Nat.sub_sub, add_comm 1 i]
    rw [hprod_eq, pow_succ, Nat.factorial_succ]
    calc
      2 ^ k * 2 * ((k + 1) * Nat.factorial k)
          = (2 * (k + 1)) * (2 ^ k * Nat.factorial k) := by ring
      _ ≤ n * (n - 1).descFactorial k := Nat.mul_le_mul hk hih

/-- Lower bound `2 ^ k ≤ n.choose k` whenever `2 * k ≤ n`. -/
theorem two_pow_le_choose {n k : ℕ} (hk : 2 * k ≤ n) : 2 ^ k ≤ n.choose k := by
  have hmul := two_pow_mul_factorial_le_descFactorial k n hk
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial k)] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos k)

/-- Upper bound `n.choose k ≤ n ^ k`. -/
theorem choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := by
  have hmul : n.choose k * Nat.factorial k = n.descFactorial k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hdesc : n.descFactorial k ≤ n ^ k := by
    rw [Nat.descFactorial_eq_prod_range]
    calc
      ∏ i ∈ Finset.range k, (n - i) ≤ ∏ _i ∈ Finset.range k, n :=
          Finset.prod_le_prod fun i _ ↦ Nat.sub_le n i
      _ = n ^ k := by simp
  have h1 : n.choose k ≤ n.choose k * Nat.factorial k :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
  exact h1.trans (hmul.symm ▸ hdesc)

private theorem nat_mul_pow_succ_lt_two_pow (A k : ℕ) :
    ∃ M : ℕ, 4 ≤ M ∧ ∀ m ≥ M, A * (m + 1) ^ k < 2 ^ m := by
  let S : ℕ := max 1 A * Nat.factorial (k + 1) * 2 ^ (k + 1)
  refine ⟨max 4 (2 * k + 2 + S), le_max_left 4 _, fun m hm ↦ ?_⟩
  have hm_big : 2 * k + 2 + S ≤ m := le_trans (le_max_right _ _) hm
  have hmk : 2 * (m - k) ≥ m + 1 := by omega
  have hdesc_ge : (m - k) ^ (k + 1) ≤ m.descFactorial (k + 1) := by
    rw [Nat.descFactorial_eq_prod_range]
    calc
      (m - k) ^ (k + 1) = ∏ _i ∈ Finset.range (k + 1), (m - k) := by simp
      _ ≤ ∏ i ∈ Finset.range (k + 1), (m - i) := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          omega
  have hpow_le : (m + 1) ^ (k + 1) ≤ 2 ^ (k + 1) * m.descFactorial (k + 1) := by
    calc
      (m + 1) ^ (k + 1) ≤ (2 * (m - k)) ^ (k + 1) := Nat.pow_le_pow_left hmk (k + 1)
      _ = 2 ^ (k + 1) * (m - k) ^ (k + 1) := by rw [Nat.mul_pow]
      _ ≤ 2 ^ (k + 1) * m.descFactorial (k + 1) := Nat.mul_le_mul_left _ hdesc_ge
  have hch_le : m.choose (k + 1) ≤ 2 ^ m := by
    have hmem : k + 1 ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have h1 : m.choose (k + 1) ≤ ∑ i ∈ Finset.range (m + 1), m.choose i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    rwa [Nat.sum_range_choose] at h1
  have hdesc_eq : m.descFactorial (k + 1) = Nat.factorial (k + 1) * m.choose (k + 1) :=
    Nat.descFactorial_eq_factorial_mul_choose m (k + 1)
  have hS_lt : S < m + 1 := by dsimp only [S]; omega
  have hmul : 2 ^ (k + 1) * Nat.factorial (k + 1) * (A * (m + 1) ^ k) <
      2 ^ (k + 1) * Nat.factorial (k + 1) * 2 ^ m := by
    calc
      2 ^ (k + 1) * Nat.factorial (k + 1) * (A * (m + 1) ^ k)
          ≤ 2 ^ (k + 1) * Nat.factorial (k + 1) * (max 1 A * (m + 1) ^ k) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_max_right 1 A))
      _ = S * (m + 1) ^ k := by dsimp only [S]; ring
      _ < (m + 1) * (m + 1) ^ k := Nat.mul_lt_mul_of_pos_right hS_lt (pow_pos (by omega) k)
      _ = (m + 1) ^ (k + 1) := by rw [pow_succ']
      _ ≤ 2 ^ (k + 1) * m.descFactorial (k + 1) := hpow_le
      _ = 2 ^ (k + 1) * Nat.factorial (k + 1) * m.choose (k + 1) := by rw [hdesc_eq]; ring
      _ ≤ 2 ^ (k + 1) * Nat.factorial (k + 1) * 2 ^ m := Nat.mul_le_mul_left _ hch_le
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- For any `A ≥ 0` and `k`, `A * (logb 2 n) ^ k < n` for all sufficiently large `n ≥ 4`. -/
theorem real_mul_logb_pow_lt_self (A : ℝ) (_hA : 0 ≤ A) (k : ℕ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, A * (Real.logb 2 (n : ℝ)) ^ k < (n : ℝ) := by
  let A_nat := Nat.ceil A + 1
  obtain ⟨M, _, hM⟩ := nat_mul_pow_succ_lt_two_pow A_nat k
  refine ⟨max 4 (2 ^ M), le_max_left 4 _, fun n hn ↦ ?_⟩
  have h2M : 2 ^ M ≤ n := le_trans (le_max_right 4 _) hn
  have hlog_geM : (M : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hr : (2 : ℝ) ^ (M : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast h2M
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (M : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hl : Real.logb 2 ((2 : ℝ) ^ (M : ℝ)) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hpos hr
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hl
  let m := Nat.floor (Real.logb 2 (n : ℝ))
  have hm_ge : M ≤ m := Nat.le_floor hlog_geM
  have hlog_lt : Real.logb 2 (n : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb 2 (n : ℝ))
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow_lt : A * (Real.logb 2 (n : ℝ)) ^ k ≤ (A_nat : ℝ) * ((m + 1 : ℕ) : ℝ) ^ k := by
    have hA_le : A ≤ (A_nat : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast Nat.le_succ _)
    have hp_le : (Real.logb 2 (n : ℝ)) ^ k ≤ ((m + 1 : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ hlog_nn hlog_lt.le k
    exact mul_le_mul hA_le hp_le (pow_nonneg hlog_nn k) (by exact_mod_cast (Nat.zero_le A_nat))
  have hnat_lt : ((A_nat * (m + 1) ^ k : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ) :=
    by exact_mod_cast hM m hm_ge
  have h2m_le_n : ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hm_le_log : (m : ℝ) ≤ Real.logb 2 (n : ℝ) := Nat.floor_le hlog_nn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    calc
      ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
      _ = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le_log
      _ = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  push_cast at hnat_lt h2m_le_n hpow_lt
  linarith

/-- For `p ≥ 2`, choose `k` with `d < p ^ k ≤ p * max 1 d`. -/
theorem exists_prime_pow_gt (p d : ℕ) (hp : 2 ≤ p) :
    ∃ k : ℕ, d < p ^ k ∧ p ^ k ≤ p * max 1 d := by
  have hnot : ¬ ∀ k : ℕ, p ^ k ≤ d := by
    intro h
    have hlt := (Nat.lt_pow_self (a := p) (n := d) hp).trans_le (h d)
    exact lt_irrefl d hlt
  push Not at hnot
  classical
  let k := Nat.find hnot
  have hk_gt : d < p ^ k := Nat.find_spec hnot
  refine ⟨k, hk_gt, ?_⟩
  by_cases hk0 : k = 0
  · rw [hk0, pow_zero]
    have h1 : 1 ≤ max 1 d := le_max_left 1 d
    nlinarith
  · have hpred : p ^ (k - 1) ≤ d :=
      le_of_not_gt (Nat.find_min hnot (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one))
    have hpow : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), pow_succ']
    rw [hpow]
    exact Nat.mul_le_mul_left p (hpred.trans (le_max_right 1 d))

/-- For `q ≥ 2` and `B ≥ 1`, choose `k` with `B < q ^ k ≤ q * B`. -/
theorem exists_prime_pow_gt_real (q : ℕ) (hq : 2 ≤ q) (B : ℝ) (hB : 1 ≤ B) :
    ∃ k : ℕ, B < (q ^ k : ℝ) ∧ (q ^ k : ℝ) ≤ (q : ℝ) * B := by
  let N : ℕ := Nat.floor B
  have hB_lt : B < (N : ℝ) + 1 := Nat.lt_floor_add_one B
  have hnot : ¬ ∀ k : ℕ, (q ^ k : ℝ) ≤ B := by
    intro h
    have hlt : N + 1 < q ^ (N + 1) := Nat.lt_pow_self hq
    have h1 : (q : ℝ) ^ (N + 1) ≤ B := h (N + 1)
    have h2 : (N : ℝ) + 1 < (q : ℝ) ^ (N + 1) := by
      have hc : ((N + 1 : ℕ) : ℝ) < ((q ^ (N + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      simpa using hc
    linarith
  push Not at hnot
  classical
  let k := Nat.find hnot
  have hk_gt : B < (q ^ k : ℝ) := Nat.find_spec hnot
  refine ⟨k, hk_gt, ?_⟩
  by_cases hk0 : k = 0
  · rw [hk0, pow_zero] at hk_gt
    linarith
  · have hpred : (q ^ (k - 1) : ℝ) ≤ B :=
      le_of_not_gt (Nat.find_min hnot (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one))
    have hpow : (q ^ k : ℝ) = (q : ℝ) * (q ^ (k - 1) : ℝ) := by
      have hnat : q ^ k = q * q ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), pow_succ']
      exact_mod_cast hnat
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hpred (by exact_mod_cast (by omega : 0 ≤ q))

/-- Symmetry forces a `MOD_q ∘ MOD_p ∘ AND_d` circuit with an `AND` gate of fan-in `k` to
have at least `n.choose k` `AND` gates. -/
theorem card_andSupport_powerset_le_numAnd {p q d n : ℕ}
    (C : ModModAndCircuit p q d n) (hC : C.IsSymmetric)
    (g : Fin C.numAnd) :
    n.choose (C.andSupport g).card ≤ C.numAnd := by
  classical
  let k := (C.andSupport g).card
  let img := (Finset.univ : Finset (Fin C.numAnd)).image C.andSupport
  have hpow_sub : (Finset.univ : Finset (Fin n)).powersetCard k ⊆ img := by
    intro S hS
    obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.1 hS
    have hcomp_card : (Finset.univ \ C.andSupport g).card = (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hScard]
    let e1 := Finset.equivOfCardEq hScard.symm
    let e2 := Finset.equivOfCardEq hcomp_card
    let πFun : Fin n → Fin n := fun v ↦
      if hv : v ∈ C.andSupport g then (e1 ⟨v, hv⟩).1
      else (e2 ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩⟩).1
    have hπ_inj : Function.Injective πFun := by
      intro v₁ v₂ heq
      by_cases hv₁ : v₁ ∈ C.andSupport g <;> by_cases hv₂ : v₂ ∈ C.andSupport g
      · simp only [πFun, hv₁, hv₂, dite_true] at heq
        exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
      · have h1 : πFun v₁ ∈ S := by
          simp only [πFun, hv₁, dite_true]
          exact (e1 ⟨v₁, hv₁⟩).2
        have h2 : πFun v₂ ∈ Finset.univ \ S := by
          simp only [πFun, hv₂, dite_false]
          exact (e2 ⟨v₂, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv₂⟩⟩).2
        rw [heq] at h1
        exact absurd h1 (Finset.mem_sdiff.1 h2).2
      · have h1 : πFun v₁ ∈ Finset.univ \ S := by
          simp only [πFun, hv₁, dite_false]
          exact (e2 ⟨v₁, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv₁⟩⟩).2
        have h2 : πFun v₂ ∈ S := by
          simp only [πFun, hv₂, dite_true]
          exact (e1 ⟨v₂, hv₂⟩).2
        rw [← heq] at h2
        exact absurd h2 (Finset.mem_sdiff.1 h1).2
      · simp only [πFun, hv₁, hv₂, dite_false] at heq
        exact congrArg Subtype.val (e2.injective (Subtype.ext heq))
    let π : Equiv.Perm (Fin n) :=
      Equiv.ofBijective πFun ((Fintype.bijective_iff_injective_and_card πFun).2 ⟨hπ_inj, rfl⟩)
    obtain ⟨π₁, _, h1, _, _, _⟩ := hC π
    have hsupp_map : C.andSupport (π₁ g) = S := by
      ext v
      have hv_iff : v ∈ C.andSupport (π₁ g) ↔ π⁻¹ v ∈ C.andSupport g := by
        simp only [ModModAndCircuit.mem_andSupport_iff]
        have heq := h1 g (π⁻¹ v)
        rw [show π (π⁻¹ v) = v by simp] at heq
        rw [heq]
      rw [hv_iff]
      constructor
      · intro hv
        have heq : πFun (π⁻¹ v) = v := by
          change π (π⁻¹ v) = v
          simp
        rw [← heq]
        simp only [πFun, hv, dite_true]
        exact (e1 ⟨π⁻¹ v, hv⟩).2
      · intro hvS
        by_contra hnot
        have hmem : πFun (π⁻¹ v) ∈ Finset.univ \ S := by
          simp only [πFun, hnot, dite_false]
          exact (e2 ⟨π⁻¹ v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩⟩).2
        have heq : πFun (π⁻¹ v) = v := by
          change π (π⁻¹ v) = v
          simp
        rw [heq] at hmem
        exact (Finset.mem_sdiff.1 hmem).2 hvS
    exact Finset.mem_image.2 ⟨π₁ g, Finset.mem_univ _, hsupp_map⟩
  have hle := Finset.card_le_card hpow_sub
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
  exact hle.trans (Finset.card_image_le.trans (by simp))

private theorem and_n_no_circuit_deg_zero {p q n : ℕ} (hn : 1 ≤ n)
    (C : ModModAndCircuit p q 0 n)
    (hC : ∀ x : Fin n → Bool, C.eval x = decide (∀ i : Fin n, x i = true)) : False := by
  have hand_const : ∀ (g : Fin C.numAnd) (x y : Fin n → Bool), C.evalAnd g x = C.evalAnd g y := by
    intro g x y
    have hw0 : ∀ i : Fin n, C.andWires g i = 0 := fun i ↦ by
      have hle : (∑ j : Fin n, C.andWires g j) ≤ 0 := C.and_deg_le g
      have hsum0 : (∑ j : Fin n, C.andWires g j) = 0 := Nat.le_zero.1 hle
      have hmem := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (C.andWires g j))
        (Finset.mem_univ i)
      omega
    simp [ModModAndCircuit.evalAnd_eq, hw0]
  have heval_const : ∀ x y : Fin n → Bool, C.eval x = C.eval y := by
    intro x y
    have hsMod : ∀ j : Fin C.numModP, C.sumModP j x = C.sumModP j y := fun j ↦ by
      simp only [ModModAndCircuit.sumModP_eq]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [hand_const g x y]
    have heMod : ∀ j : Fin C.numModP, C.evalModP j x = C.evalModP j y := fun j ↦ by
      simp [ModModAndCircuit.evalModP_eq, hsMod j]
    have hsOut : C.sumOut x = C.sumOut y := by
      simp only [ModModAndCircuit.sumOut_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heMod j]
    simp [ModModAndCircuit.eval_eq, hsOut]
  have h0 : C.eval (hammingInput n 0) = false := by
    rw [hC]
    simp only [decide_eq_false_iff_not, not_forall]
    exact ⟨⟨0, hn⟩, by simp [hammingInput_eq]⟩
  have h1 : C.eval (hammingInput n n) = true := by
    rw [hC]
    simp [hammingInput_eq]
  exact Bool.noConfusion (h0.symm.trans ((heval_const _ _).trans h1))

private theorem and_n_eval_hamming_iff {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : ∀ x : Fin n → Bool, f x = decide (∀ i : Fin n, x i = true)) :
    ∀ m ≤ n, f (hammingInput n m) = decide (n ≤ m) := by
  intro m hm
  rw [hf (hammingInput n m)]
  congr 1
  apply propext
  rw [evalAnd_hammingInput_iff_symm hm]
  omega

private theorem hasPeriodOn_eval_of_toExpr {p q d n P : ℕ}
    (C : ModModAndCircuit p q d n)
    (hP : HasPeriodOn n (fun m ↦ C.toExpr.eval (hammingInput n m)) P) :
    HasPeriodOn n (fun m ↦ C.eval (hammingInput n m)) P := by
  have hsum : HasPeriodOn n (fun m ↦ C.sumOut (hammingInput n m)) P :=
    HasPeriodOn.congr (fun m _ ↦ C.toExpr_eval (hammingInput n m)) hP
  exact hsum.comp (fun s ↦ decide (s ∈ C.outAcc))

/-- Reduce every positive `AND`-wire multiplicity to `1`, tightening the circuit degree to `d'`
whenever all `AND` supports have cardinality at most `d'`. -/
theorem shrink_circuit_deg {p q d d' n : ℕ} (C : ModModAndCircuit p q d n)
    (hC_deg : ∀ g : Fin C.numAnd, (C.andSupport g).card ≤ d') :
    ∃ C' : ModModAndCircuit p q d' n,
      C'.size = C.size ∧
      (C.IsSymmetric → C'.IsSymmetric) ∧
      (∀ x : Fin n → Bool, C'.eval x = C.eval x) := by
  classical
  let C' : ModModAndCircuit p q d' n :=
    { numAnd := C.numAnd
      numModP := C.numModP
      andWires := fun g i ↦ if 0 < C.andWires g i then 1 else 0
      and_deg_le := fun g ↦ by
        have hsum : (∑ i : Fin n, if 0 < C.andWires g i then 1 else 0) =
            (C.andSupport g).card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
            show (Finset.univ.filter fun i : Fin n ↦ 0 < C.andWires g i) = C.andSupport g by
              ext i; simp [ModModAndCircuit.mem_andSupport_iff]]
        rw [hsum]
        exact hC_deg g
      modPWires := C.modPWires
      modPAcc := C.modPAcc
      outWires := C.outWires
      outAcc := C.outAcc }
  refine ⟨C', rfl, ?_, ?_⟩
  · intro hC π
    obtain ⟨π₁, π₂, h1, h2, h3, h4⟩ := hC π
    refine ⟨π₁, π₂, fun g i ↦ ?_, h2, h3, h4⟩
    change (if 0 < C.andWires (π₁ g) (π i) then 1 else 0) =
      if 0 < C.andWires g i then 1 else 0
    rw [h1 g i]
  · intro x
    have hand_eq : ∀ g : Fin C.numAnd, C'.evalAnd g x = C.evalAnd g x := by
      intro g
      simp only [ModModAndCircuit.evalAnd_eq, C']
      congr 1
      apply propext
      constructor
      · intro h i hi
        exact h i (by simp [hi])
      · intro h i hi
        have hi' : 0 < C.andWires g i := by
          by_contra hnot
          simp [hnot] at hi
        exact h i hi'
    have hmod_eq : ∀ j : Fin C.numModP, C'.evalModP j x = C.evalModP j x := by
      intro j
      simp only [ModModAndCircuit.evalModP_eq, ModModAndCircuit.sumModP_eq, C']
      congr 1
      have hs : (∑ g : Fin C.numAnd, (C.modPWires j g : ZMod p) *
            if C'.evalAnd g x then 1 else 0) =
          ∑ g : Fin C.numAnd, (C.modPWires j g : ZMod p) *
            if C.evalAnd g x then 1 else 0 :=
        Finset.sum_congr rfl fun g _ ↦ by rw [hand_eq g]
      rw [hs]
    have hout_eq : C'.sumOut x = C.sumOut x := by
      simp only [ModModAndCircuit.sumOut_eq, C']
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hmod_eq j]
    simp only [ModModAndCircuit.eval_eq, C', hout_eq]

/-- Embed a `MOD_q ∘ MOD_p ∘ AND_d` circuit into `MOD_q ∘ MOD_p ∘ AND_{d'}` when `d ≤ d'`. -/
theorem relax_circuit_deg {p q d d' n : ℕ} (C : ModModAndCircuit p q d n) (hd : d ≤ d') :
    ∃ C' : ModModAndCircuit p q d' n,
      C'.size = C.size ∧
      (C.IsSymmetric → C'.IsSymmetric) ∧
      (∀ x : Fin n → Bool, C'.eval x = C.eval x) := by
  let C' : ModModAndCircuit p q d' n :=
    { numAnd := C.numAnd
      numModP := C.numModP
      andWires := C.andWires
      and_deg_le := fun g ↦ (C.and_deg_le g).trans hd
      modPWires := C.modPWires
      modPAcc := C.modPAcc
      outWires := C.outWires
      outAcc := C.outAcc }
  exact ⟨C', rfl, id, fun _ ↦ rfl⟩

end Helpers

section Theorem1Section

/-- **Theorem 1**: Let `p` and `q` be primes, `13 ≤ n`, `1 ≤ d ≤ n`. Any function computed by an
`n`-input symmetric `MOD_q ∘ MOD_p ∘ AND_d` circuit `C` of size `s < 2 ^ (n / 9)` has period
`p ^ k_p * q ^ k_q` whenever `d < p ^ k_p` and `Real.logb 2 s + 1 < q ^ k_q`. -/
theorem theorem_1 {p q d n k_p k_q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hn : 13 ≤ n) (hd1 : 1 ≤ d) (_hdn : d ≤ n)
    (C : ModModAndCircuit p q d n) (hC_sym : C.IsSymmetric)
    (hs_lt : (C.size : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 9))
    (hkp : d < p ^ k_p) (hkq : Real.logb 2 C.size + 1 < (q ^ k_q : ℝ)) :
    HasPeriodOn n (fun m ↦ C.eval (hammingInput n m)) (p ^ k_p * q ^ k_q) := by
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨H, c, hH_pc, hH_bd, hH_eval⟩ := sumOut_eq_eval_pseudoClique_of_prime C hC_sym
    have hlog_nn : 0 ≤ Real.logb 2 (C.size : ℝ) := by
      have hs1 : (1 : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast C.one_le_size
      exact Real.logb_nonneg (by norm_num) hs1
    have hqk_gt : (1 : ℝ) < (p ^ k_q : ℝ) := by linarith
    have hqk_nat : 1 < p ^ k_q := by exact_mod_cast hqk_gt
    have hk_q1 : 1 ≤ k_q := by
      by_contra hk0
      have hk0' : k_q = 0 := by omega
      rw [hk0', pow_zero] at hqk_nat
      omega
    have hp_le : p ≤ p ^ k_q := Nat.le_self_pow (by omega) p
    have hbd_lt : (p - 1) * d < p ^ (k_p + k_q) := by
      rw [pow_add, mul_comm (p ^ k_p)]
      have h1 : (p - 1) * d < p * p ^ k_p := by
        have hp1 : p - 1 < p := Nat.sub_lt hp.out.pos zero_lt_one
        have hlt1 : (p - 1) * d < p * d := Nat.mul_lt_mul_of_pos_right hp1 hd1
        exact hlt1.trans_le (Nat.mul_le_mul_left p hkp.le)
      exact h1.trans_le (Nat.mul_le_mul_right _ hp_le)
    have hper := pseudoClique_hasPeriodOn H hH_pc hH_bd hbd_lt c
    have hsum : HasPeriodOn n (fun m ↦ C.sumOut (hammingInput n m)) (p ^ (k_p + k_q)) :=
      HasPeriodOn.congr (fun m _ ↦ (hH_eval (hammingInput n m)).symm) hper
    rw [pow_add] at hsum
    exact hsum.comp (fun s ↦ decide (s ∈ C.outAcc))
  · have hP_pos : 1 ≤ p ^ k_p * q ^ k_q :=
      Nat.mul_pos (pow_pos hp.out.pos k_p) (pow_pos hq.out.pos k_q)
    have hsym_expr := C.toExpr_isSymmetric hC_sym
    obtain ⟨S, β, hS_sub, hdecomp⟩ := C.toExpr.fact_7 hsym_expr
    have hs1 : (1 : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast C.one_le_size
    have hlog_nn : 0 ≤ Real.logb 2 (C.size : ℝ) := Real.logb_nonneg (by norm_num) hs1
    have hqk_gt : (1 : ℝ) < (q ^ k_q : ℝ) := by linarith
    have hterm_per : ∀ gr ∈ S,
        HasPeriodOn n (fun m ↦ (Expr.symClosure gr.1 gr.2 : Expr p q (Fin n)).eval
          (hammingInput n m)) (p ^ k_p * q ^ k_q) := by
      intro gr hgr
      have hmem : gr ∈ C.toExpr.support := hS_sub hgr
      have hGbd : gr.1.IsBounded d := C.toExpr_support_isBounded hmem
      have hidx_lt : gr.1.autGroup.index < C.size :=
        (C.toExpr_orbit_card_le_numModP hC_sym hmem).trans_lt C.numModP_lt_size
      have hcore : ∃ (C₁ : Finset (Fin n)),
          gr.1.IsFullySymmetric C₁ ∧
          (∀ D, gr.1.IsFullySymmetric D → C₁ ⊆ D → D = C₁) ∧
          n < 2 * C₁.card ∧
          n - C₁.card < q ^ k_q := by
        by_cases hn72 : n ≤ 72
        · have hres := gr.1.exists_isFullySymmetric_ge_pred_or_lt_index_of_lt_two_rpow
            (s := C.size) (by simpa using hn) (by simpa using hn72) (by simpa using hs_lt)
          rcases hres with ⟨C₀, hC₀_fs, hC₀_card⟩ | hidx_gt
          · obtain ⟨C₁, hsub, hC₁_fs, hmax⟩ := exists_maximal_fullySymmetric gr.1 C₀ hC₀_fs
            have hle1 : C₀.card ≤ C₁.card := Finset.card_le_card hsub
            have hcard1 : n - 1 ≤ C₁.card := by
              have : Fintype.card (Fin n) - 1 ≤ C₀.card := hC₀_card
              rw [Fintype.card_fin] at this
              omega
            have hqk_nat : 1 < q ^ k_q := by exact_mod_cast hqk_gt
            exact ⟨C₁, hC₁_fs, hmax, by omega, by omega⟩
          · exact absurd (hidx_lt.trans hidx_gt) (lt_irrefl _)
        · have hn73 : 73 ≤ n := by omega
          let t := Nat.floor (Real.logb 2 (C.size : ℝ)) + 1
          have hlog_lt_t : Real.logb 2 (C.size : ℝ) < (t : ℝ) := by
            dsimp only [t]
            simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb 2 (C.size : ℝ))
          have hs_pos : (0 : ℝ) < (C.size : ℝ) := by linarith
          have hs_lt_pow : C.size < 2 ^ t := by
            have hrpow : (C.size : ℝ) < (2 : ℝ) ^ (t : ℕ) := by
              calc
                (C.size : ℝ) = (2 : ℝ) ^ (Real.logb 2 (C.size : ℝ)) :=
                    (Real.rpow_logb (by norm_num) (by norm_num) hs_pos).symm
                _ < (2 : ℝ) ^ (t : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog_lt_t
                _ = (2 : ℝ) ^ (t : ℕ) := Real.rpow_natCast 2 t
            exact_mod_cast hrpow
          have hlog_lt_n9 : Real.logb 2 (C.size : ℝ) < (n : ℝ) / 9 := by
            have hrpow : (2 : ℝ) ^ (Real.logb 2 (C.size : ℝ)) < (2 : ℝ) ^ ((n : ℝ) / 9) := by
              rwa [Real.rpow_logb (by norm_num) (by norm_num) hs_pos]
            exact (Real.rpow_lt_rpow_left_iff (by norm_num)).1 hrpow
          have ht_le_real : (t : ℝ) ≤ (n : ℝ) / 9 + 1 := by
            have hfl : (Nat.floor (Real.logb 2 (C.size : ℝ)) : ℝ) ≤ Real.logb 2 (C.size : ℝ) :=
              Nat.floor_le hlog_nn
            dsimp only [t]
            push_cast
            linarith
          have ht8 : 8 * t < n := by
            have hn_real : (73 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn73
            have h8_real : (8 : ℝ) * (t : ℝ) < (n : ℝ) := by nlinarith
            exact_mod_cast h8_real
          have hres := gr.1.exists_isFullySymmetric_or_lt_index
            (by simpa using ht8) (by simpa using hn)
          rcases hres with ⟨C₀, hC₀_fs, hC₀_card⟩ | hidx_gt
          · obtain ⟨C₁, hsub, hC₁_fs, hmax⟩ := exists_maximal_fullySymmetric gr.1 C₀ hC₀_fs
            have hle1 : C₀.card ≤ C₁.card := Finset.card_le_card hsub
            have hcard1 : n - t ≤ C₁.card := by
              have : Fintype.card (Fin n) - t ≤ C₀.card := hC₀_card
              rw [Fintype.card_fin] at this
              omega
            have ht_lt_q : t < q ^ k_q := by
              have hfl : (Nat.floor (Real.logb 2 (C.size : ℝ)) : ℝ) ≤
                  Real.logb 2 (C.size : ℝ) := Nat.floor_le hlog_nn
              have htreal : (t : ℝ) < (q ^ k_q : ℝ) := by
                dsimp only [t]
                push_cast
                linarith
              exact_mod_cast htreal
            exact ⟨C₁, hC₁_fs, hmax, by omega, by omega⟩
          · exact absurd (hidx_lt.trans (hs_lt_pow.trans hidx_gt)) (lt_irrefl _)
      obtain ⟨C₁, hC₁_fs, hmax, hbig, hkq'⟩ := hcore
      obtain ⟨S', β', hS'_good, hS'_eval⟩ :=
        lemma_14 hpq gr.1 hC₁_fs hmax (by simpa using hbig) hGbd gr.2
      have hsp_per : ∀ hr ∈ S',
          HasPeriodOn n (fun m ↦ β' hr *
            (Expr.symClosure hr.1 hr.2 : Expr p q (Fin n)).eval (hammingInput n m))
            (p ^ k_p * q ^ k_q) := by
        intro hr hhr
        have hsp_hr := theorem_16_of_isSymmetryPurified hpq hr.1 (hS'_good hr hhr).2
          hbig (hS'_good hr hhr).1 hkp hkq' hr.2
        exact (HasPeriodOn.const n (β' hr) hP_pos).mul hsp_hr
      have hsum_per := HasPeriodOn.finset_sum S' (fun hr m ↦ β' hr *
        (Expr.symClosure hr.1 hr.2 : Expr p q (Fin n)).eval (hammingInput n m)) hP_pos hsp_per
      exact HasPeriodOn.congr (fun m _ ↦ (hS'_eval (hammingInput n m)).symm) hsum_per
    have hsum_expr :
        HasPeriodOn n (fun m ↦ C.toExpr.eval (hammingInput n m)) (p ^ k_p * q ^ k_q) := by
      have hlin := HasPeriodOn.finset_sum S
        (fun gr m ↦ β gr *
          (Expr.symClosure gr.1 gr.2 : Expr p q (Fin n)).eval (hammingInput n m))
        hP_pos (fun gr hgr ↦ (HasPeriodOn.const n (β gr) hP_pos).mul (hterm_per gr hgr))
      refine HasPeriodOn.congr (fun m _ ↦ ?_) hlin
      conv_rhs => rw [hdecomp]
      rw [Expr.eval_finset_sum]
      refine Finset.sum_congr rfl fun gr _ ↦ ?_
      rw [Expr.eval_smul]
    exact hasPeriodOn_eval_of_toExpr C hsum_expr

end Theorem1Section

section Theorem21And3Section

/-- **Theorem 21 (low-degree regime)**: For distinct primes `p ≠ q`, `n ≥ max 13 (4 p^2 q^2)`, and
`1 ≤ d < √n`, every symmetric `MOD_q ∘ MOD_p ∘ AND_d` circuit computing `AND_n` has size at least
`2 ^ (n / (2 * d * p * q))`. -/
theorem theorem_21_of_lt_sqrt {p q d n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (hn13 : 13 ≤ n) (hn4 : 4 * p ^ 2 * q ^ 2 ≤ n)
    (hd_lt : (d : ℝ) < Real.sqrt n)
    (C : ModModAndCircuit p q d n) (hC_sym : C.IsSymmetric)
    (hC_and : ∀ x : Fin n → Bool, C.eval x = decide (∀ i : Fin n, x i = true)) :
    (2 : ℝ) ^ ((n : ℝ) / (2 * d * p * q)) ≤ (C.size : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact False.elim (and_n_no_circuit_deg_zero (by omega) C hC_and)
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  by_contra hlt
  push Not at hlt
  have hpq6 : 6 ≤ p * q := by
    have hp2 : 2 ≤ p := hp.out.two_le
    have hq2 : 2 ≤ q := hq.out.two_le
    rcases eq_or_lt_of_le hp2 with rfl | hp3
    · have hq3 : 3 ≤ q := by omega
      nlinarith
    · nlinarith
  have h12_le : 12 ≤ 2 * d * p * q := by
    calc
      12 = 2 * 1 * 6 := by norm_num
      _ ≤ 2 * d * (p * q) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd1) hpq6
      _ = 2 * d * p * q := by ring
  have hexp_lt : (n : ℝ) / (2 * (d : ℝ) * p * q) < (n : ℝ) / 9 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hden : (9 : ℝ) < 2 * (d : ℝ) * p * q := by exact_mod_cast (by omega : 9 < 2 * d * p * q)
    exact div_lt_div_of_pos_left hn_pos (by positivity) hden
  have hs_lt : (C.size : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 9) :=
    hlt.trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt)
  have hdn : d ≤ n := by
    have hsq : Real.sqrt n ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have : (d : ℝ) < (n : ℝ) := hd_lt.trans_le hsq
    exact_mod_cast this.le
  obtain ⟨k_p, hkp_gt, hkp_le⟩ := exists_prime_pow_gt p d hp.out.two_le
  have hs1 : (1 : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast C.one_le_size
  have hs_pos : (0 : ℝ) < (C.size : ℝ) := by linarith
  have hlog_lt : Real.logb 2 (C.size : ℝ) < (n : ℝ) / (2 * (d : ℝ) * p * q) := by
    have hrpow : (2 : ℝ) ^ (Real.logb 2 (C.size : ℝ)) <
        (2 : ℝ) ^ ((n : ℝ) / (2 * (d : ℝ) * p * q)) := by
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hs_pos]
    exact (Real.rpow_lt_rpow_left_iff (by norm_num)).1 hrpow
  let B : ℝ := (n : ℝ) / (2 * (d : ℝ) * p * q) + 1
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    have hnn : 0 ≤ (n : ℝ) / (2 * (d : ℝ) * p * q) := by positivity
    linarith
  obtain ⟨k_q, hkq_gt, hkq_le⟩ := exists_prime_pow_gt_real q hq.out.two_le B hB1
  have hkq_log : Real.logb 2 (C.size : ℝ) + 1 < (q ^ k_q : ℝ) := by
    have : Real.logb 2 (C.size : ℝ) + 1 < B := by dsimp only [B]; linarith
    exact this.trans hkq_gt
  have hper := theorem_1 (p := p) (q := q) (d := d) (n := n) (k_p := k_p) (k_q := k_q)
    hn13 hd1 hdn C hC_sym hs_lt hkp_gt hkq_log
  have hper_and : HasPeriodOn n (fun m ↦ decide (n ≤ m)) (p ^ k_p * q ^ k_q) :=
    HasPeriodOn.congr (fun m hm ↦ and_n_eval_hamming_iff hC_and m hm) hper
  have hdpq_lt : (d : ℝ) * p * q < (n : ℝ) / 2 := by
    have h4 : (2 : ℝ) * p * q ≤ Real.sqrt n := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (2 * p * q) ^ 2 ≤ n := by nlinarith [hn4]
      exact_mod_cast this
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.out.pos
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    calc
      (d : ℝ) * p * q < Real.sqrt n * (p * q) := by
          rw [mul_assoc]
          exact mul_lt_mul_of_pos_right hd_lt (mul_pos hp_pos hq_pos)
      _ ≤ Real.sqrt n * (Real.sqrt n / 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg n)
      _ = (Real.sqrt n) ^ 2 / 2 := by ring
      _ = (n : ℝ) / 2 := by rw [Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ n))]
  have hprod_lt : p ^ k_p * q ^ k_q < n := by
    have hkp_real : (p ^ k_p : ℝ) ≤ (d : ℝ) * p := by
      have : p ^ k_p ≤ p * d := by simpa [max_eq_right hd1] using hkp_le
      have hcast : ((p ^ k_p : ℕ) : ℝ) ≤ ((p * d : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.out.ne_zero
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd0
    have hprod_real : ((p ^ k_p * q ^ k_q : ℕ) : ℝ) < (n : ℝ) := by
      calc
        ((p ^ k_p * q ^ k_q : ℕ) : ℝ)
            = (p ^ k_p : ℝ) * (q ^ k_q : ℝ) := by push_cast; ring
        _ ≤ ((d : ℝ) * p) * ((q : ℝ) * B) := by
            refine mul_le_mul hkp_real hkq_le (by positivity) (by positivity)
        _ = (d : ℝ) * p * q * ((n : ℝ) / (2 * (d : ℝ) * p * q) + 1) := by
            dsimp only [B]; ring
        _ = (n : ℝ) / 2 + (d : ℝ) * p * q := by field_simp [hp_ne, hq_ne, hd_ne]
        _ < (n : ℝ) := by linarith
    exact_mod_cast hprod_real
  exact and_n_no_period (by omega) hprod_lt hper_and

/-- **Theorem 21 (large-fan-in / conditional regime)**: For primes `p, q`, `n ≥ max 13 (4 p^2 q^2)`,
`d ≤ n - √n`, and any symmetric `MOD_q ∘ MOD_p ∘ AND_d` circuit `C` that contains at least one
`AND` gate with fan-in `k` satisfying `√n ≤ k ≤ n - √n`, the circuit size is at least
`2 ^ max (n / (2 * d * p * q)) √n`. -/
theorem theorem_21_of_exists_large_and {p q d n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hn4 : 4 * p ^ 2 * q ^ 2 ≤ n)
    (C : ModModAndCircuit p q d n) (hC_sym : C.IsSymmetric)
    (hgate : ∃ g : Fin C.numAnd,
      Real.sqrt n ≤ ((C.andSupport g).card : ℝ) ∧
        ((C.andSupport g).card : ℝ) ≤ (n : ℝ) - Real.sqrt n) :
    (2 : ℝ) ^ max ((n : ℝ) / (2 * d * p * q)) (Real.sqrt n) ≤ (C.size : ℝ) := by
  obtain ⟨g, hlo, hhi⟩ := hgate
  let k := (C.andSupport g).card
  have hk_sqrt : Real.sqrt n ≤ (k : ℝ) := hlo
  have hnk_sqrt : Real.sqrt n ≤ ((n - k : ℕ) : ℝ) := by
    have hk_le_n : k ≤ n := (Finset.card_le_univ (C.andSupport g)).trans_eq (Fintype.card_fin n)
    have : (k : ℝ) ≤ (n : ℝ) - Real.sqrt n := hhi
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_n
    linarith
  have hchoose_ge : (2 : ℝ) ^ Real.sqrt n ≤ (n.choose k : ℝ) := by
    by_cases h2k : 2 * k ≤ n
    · have h2pow : 2 ^ k ≤ n.choose k := two_pow_le_choose h2k
      have hr1 : (2 : ℝ) ^ Real.sqrt n ≤ (2 : ℝ) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_sqrt
      have hr2 : (2 : ℝ) ^ (k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast (Real.rpow_natCast 2 k)
      have hr3 : ((2 ^ k : ℕ) : ℝ) ≤ (n.choose k : ℝ) := by exact_mod_cast h2pow
      linarith
    · have hk_le_n : k ≤ n := (Finset.card_le_univ (C.andSupport g)).trans_eq (Fintype.card_fin n)
      have h2nk : 2 * (n - k) ≤ n := by omega
      have h2pow : 2 ^ (n - k) ≤ n.choose (n - k) := two_pow_le_choose h2nk
      rw [Nat.choose_symm hk_le_n] at h2pow
      have hr1 : (2 : ℝ) ^ Real.sqrt n ≤ (2 : ℝ) ^ ((n - k : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hnk_sqrt
      have hr2 : (2 : ℝ) ^ ((n - k : ℕ) : ℝ) = ((2 ^ (n - k) : ℕ) : ℝ) := by
        exact_mod_cast (Real.rpow_natCast 2 (n - k))
      have hr3 : ((2 ^ (n - k) : ℕ) : ℝ) ≤ (n.choose k : ℝ) := by exact_mod_cast h2pow
      linarith
  have hnum_ge : n.choose k ≤ C.numAnd := card_andSupport_powerset_le_numAnd C hC_sym g
  have hC_ge_sqrt : (2 : ℝ) ^ Real.sqrt n ≤ (C.size : ℝ) := by
    have hcast : (n.choose k : ℝ) ≤ (C.size : ℝ) :=
      by exact_mod_cast (hnum_ge.trans C.numAnd_le_size)
    exact hchoose_ge.trans hcast
  have hd_ge_sqrt : Real.sqrt n ≤ (d : ℝ) := by
    have hkle : k ≤ d := by
      have h1 : (C.andSupport g).card ≤ ∑ i : Fin n, C.andWires g i := by
        have hsum : (∑ i ∈ C.andSupport g, 1) ≤ ∑ i ∈ C.andSupport g, C.andWires g i :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.1 hi).2
        have hle2 : ∑ i ∈ C.andSupport g, C.andWires g i ≤ ∑ i : Fin n, C.andWires g i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        simpa using hsum.trans hle2
      exact h1.trans (C.and_deg_le g)
    have hcast : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkle
    exact hk_sqrt.trans hcast
  have hfrac_le : (n : ℝ) / (2 * (d : ℝ) * p * q) ≤ Real.sqrt n := by
    have h16 : 16 ≤ 4 * p ^ 2 * q ^ 2 := by
      have hp2 := hp.out.two_le
      have hq2 := hq.out.two_le
      have hp4 : 4 ≤ p ^ 2 := by nlinarith
      have hq4 : 4 ≤ q ^ 2 := by nlinarith
      nlinarith
    have hdpq_pos : 0 < 2 * (d : ℝ) * p * q := by
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.out.pos
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hd_pos : 0 < (d : ℝ) := (Real.sqrt_pos.2 hn_pos).trans_le hd_ge_sqrt
      positivity
    rw [div_le_iff₀ hdpq_pos]
    have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
      (Real.mul_self_sqrt (by exact_mod_cast (by omega : 0 ≤ n))).symm
    have h2 : (2 : ℝ) ≤ 2 * (p : ℝ) * (q : ℝ) := by
      have : (2 : ℕ) ≤ 2 * p * q := by nlinarith [hp.out.two_le, hq.out.two_le]
      exact_mod_cast this
    have h2d : Real.sqrt n ≤ 2 * (d : ℝ) * p * q := by
      have hpq1 : (1 : ℝ) ≤ (p : ℝ) * (q : ℝ) := by linarith
      calc
        Real.sqrt n ≤ (d : ℝ) := hd_ge_sqrt
        _ ≤ (2 * (p : ℝ) * q) * (d : ℝ) := le_mul_of_one_le_left (by positivity) (by linarith)
        _ = 2 * (d : ℝ) * p * q := by ring
    calc
      (n : ℝ) = Real.sqrt n * Real.sqrt n := hsq
      _ ≤ Real.sqrt n * (2 * (d : ℝ) * p * q) :=
          mul_le_mul_of_nonneg_left h2d (Real.sqrt_nonneg n)
  rwa [max_eq_right hfrac_le]

/-- **Theorem 21 (unconditional variant for all `d ≤ n - √n`)**: For distinct primes `p ≠ q`,
`n ≥ max 13 (4 p^2 q^2)`, and `d ≤ n - √n`, every symmetric `MOD_q ∘ MOD_p ∘ AND_d` circuit
computing `AND_n` satisfies `C.size ≥ 2 ^ (n / (2 d p q))` when `d < √n` and
`C.size ≥ 2 ^ (√n / (2 p q))` when `√n ≤ d`. -/
theorem theorem_21_unconditional {p q d n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (hn13 : 13 ≤ n) (hn4 : 4 * p ^ 2 * q ^ 2 ≤ n)
    (hd_hi : (d : ℝ) ≤ (n : ℝ) - Real.sqrt n)
    (C : ModModAndCircuit p q d n) (hC_sym : C.IsSymmetric)
    (hC_and : ∀ x : Fin n → Bool, C.eval x = decide (∀ i : Fin n, x i = true)) :
    (2 : ℝ) ^ (if (d : ℝ) < Real.sqrt n then (n : ℝ) / (2 * d * p * q)
      else Real.sqrt n / (2 * p * q)) ≤ (C.size : ℝ) := by
  by_cases hd_lt : (d : ℝ) < Real.sqrt n
  · simp only [hd_lt, ↓reduceIte]
    exact theorem_21_of_lt_sqrt hpq hn13 hn4 hd_lt C hC_sym hC_and
  · simp only [hd_lt, ↓reduceIte]
    by_cases hgate : ∃ g : Fin C.numAnd, Real.sqrt n ≤ ((C.andSupport g).card : ℝ)
    · obtain ⟨g, hg⟩ := hgate
      have hg_hi : ((C.andSupport g).card : ℝ) ≤ (n : ℝ) - Real.sqrt n := by
        have h1 : (C.andSupport g).card ≤ d := by
          have hs : (C.andSupport g).card ≤ ∑ i : Fin n, C.andWires g i := by
            have hsum : (∑ i ∈ C.andSupport g, 1) ≤ ∑ i ∈ C.andSupport g, C.andWires g i :=
              Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.1 hi).2
            have hle2 : ∑ i ∈ C.andSupport g, C.andWires g i ≤ ∑ i : Fin n, C.andWires g i :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
            simpa using hsum.trans hle2
          exact hs.trans (C.and_deg_le g)
        have : ((C.andSupport g).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast h1
        exact this.trans hd_hi
      have hbig := theorem_21_of_exists_large_and hn4 C hC_sym ⟨g, hg, hg_hi⟩
      have hle_sqrt : Real.sqrt n / (2 * (p : ℝ) * q) ≤
          max ((n : ℝ) / (2 * (d : ℝ) * p * q)) (Real.sqrt n) := by
        have h1 : Real.sqrt n / (2 * (p : ℝ) * q) ≤ Real.sqrt n := by
          have hpq2 : (2 : ℝ) ≤ 2 * (p : ℝ) * q := by
            have : 2 ≤ 2 * p * q := by nlinarith [hp.out.two_le, hq.out.two_le]
            exact_mod_cast this
          exact div_le_self (Real.sqrt_nonneg n) (by linarith)
        exact h1.trans (le_max_right _ _)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_sqrt).trans hbig
    · push Not at hgate
      let d' := Nat.ceil (Real.sqrt n) - 1
      have hceil_ge4 : 4 ≤ Nat.ceil (Real.sqrt n) := by
        have hsq3 : (3 : ℝ) < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by
          exact_mod_cast (by omega : 9 < n))
        by_contra hle
        have h3 : Nat.ceil (Real.sqrt n) ≤ 3 := by omega
        have h3r : Real.sqrt n ≤ 3 :=
          (Nat.le_ceil (Real.sqrt n)).trans (by exact_mod_cast h3)
        linarith
      have hd'_lt : (d' : ℝ) < Real.sqrt n := by
        have hlt_ceil : (Nat.ceil (Real.sqrt n) : ℝ) - 1 < Real.sqrt n := by
          have := Nat.ceil_lt_add_one (Real.sqrt_nonneg n)
          linarith
        have hcast : (d' : ℝ) = (Nat.ceil (Real.sqrt n) : ℝ) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ Nat.ceil (Real.sqrt n))
        linarith
      have hdeg_le : ∀ g : Fin C.numAnd, (C.andSupport g).card ≤ d' := by
        intro g
        have hlt_nat : (C.andSupport g).card < Nat.ceil (Real.sqrt n) := by
          have : ((C.andSupport g).card : ℝ) < Real.sqrt n := hgate g
          have : ((C.andSupport g).card : ℝ) < (Nat.ceil (Real.sqrt n) : ℝ) :=
            this.trans_le (Nat.le_ceil _)
          exact_mod_cast this
        omega
      obtain ⟨C', hsz', hsym', hev'⟩ := shrink_circuit_deg C hdeg_le
      have hlow := theorem_21_of_lt_sqrt hpq hn13 hn4 hd'_lt C' (hsym' hC_sym)
        (fun x ↦ (hev' x).trans (hC_and x))
      rw [hsz'] at hlow
      have hexp : Real.sqrt n / (2 * (p : ℝ) * q) ≤ (n : ℝ) / (2 * (d' : ℝ) * p * q) := by
        have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (by omega : 0 < d')
        have hpq_pos : (0 : ℝ) < 2 * (p : ℝ) * q := by
          have : 0 < 2 * p * q := by nlinarith [hp.out.pos, hq.out.pos]
          exact_mod_cast this
        have h1 : (n : ℝ) / (2 * (d' : ℝ) * p * q) =
            ((n : ℝ) / d') / (2 * (p : ℝ) * q) := by ring
        rw [h1]
        refine div_le_div_of_nonneg_right ?_ hpq_pos.le
        rw [le_div_iff₀ hd'_pos]
        have hsq : Real.sqrt n * (d' : ℝ) ≤ Real.sqrt n * Real.sqrt n :=
          mul_le_mul_of_nonneg_left hd'_lt.le (Real.sqrt_nonneg n)
        rwa [Real.mul_self_sqrt (by exact_mod_cast (by omega : 0 ≤ n))] at hsq
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hlow

/-- **Theorem 3**: For any primes `p` and `q` (including `p = q`), `n ≥ max 13 (4 * p^2 * q^2)`,
and `d ≤ √n`, every symmetric `MOD_q ∘ MOD_p ∘ AND_d` circuit computing `AND_n` has size at least
`2 ^ (n / (2 * d * p * q))`. -/
theorem theorem_3 {p q d n : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hn13 : 13 ≤ n) (hn4 : 4 * p ^ 2 * q ^ 2 ≤ n)
    (hd_le : (d : ℝ) ≤ Real.sqrt n)
    (C : ModModAndCircuit p q d n) (hC_sym : C.IsSymmetric)
    (hC_and : ∀ x : Fin n → Bool, C.eval x = decide (∀ i : Fin n, x i = true)) :
    (2 : ℝ) ^ ((n : ℝ) / (2 * d * p * q)) ≤ (C.size : ℝ) := by
  by_cases hpq : p = q
  · subst hpq
    exfalso
    obtain ⟨H, c, hH_pc, hH_bd, hH_eval⟩ := sumOut_eq_eval_pseudoClique_of_prime C hC_sym
    obtain ⟨K, hK_gt, hK_le⟩ := exists_prime_pow_gt p ((p - 1) * d) hp.out.two_le
    have hper_sum : HasPeriodOn n (fun m ↦ C.sumOut (hammingInput n m)) (p ^ K) :=
      HasPeriodOn.congr (fun m _ ↦ (hH_eval (hammingInput n m)).symm)
        (pseudoClique_hasPeriodOn H hH_pc hH_bd hK_gt c)
    have hper_eval : HasPeriodOn n (fun m ↦ C.eval (hammingInput n m)) (p ^ K) :=
      hper_sum.comp (fun s ↦ decide (s ∈ C.outAcc))
    have hper_and : HasPeriodOn n (fun m ↦ decide (n ≤ m)) (p ^ K) :=
      HasPeriodOn.congr (fun m hm ↦ and_n_eval_hamming_iff hC_and m hm) hper_eval
    have hK_lt_n : p ^ K < n := by
      have h4p4 : 4 * p ^ 4 ≤ n := by
        have : 4 * p ^ 4 = 4 * p ^ 2 * p ^ 2 := by ring
        linarith [hn4]
      have h2p2_le : (2 * p ^ 2 : ℝ) ≤ Real.sqrt n := by
        refine Real.le_sqrt_of_sq_le ?_
        have hsq : (2 * p ^ 2) ^ 2 = 4 * p ^ 4 := by ring
        have hle : (2 * p ^ 2) ^ 2 ≤ n := hsq.symm ▸ h4p4
        exact_mod_cast hle
      have hpK_real : (p ^ K : ℝ) < (n : ℝ) := by
        by_cases h0 : (p - 1) * d = 0
        · have hpK1 : p ^ K ≤ p := by simpa [h0] using hK_le
          have hp_lt_n : p < n := by
            have : p < 4 * p ^ 4 := by nlinarith [pow_pos hp.out.pos 3]
            omega
          exact_mod_cast hpK1.trans_lt hp_lt_n
        · have h1 : 1 ≤ (p - 1) * d := Nat.one_le_iff_ne_zero.2 h0
          have hpK_le2 : p ^ K ≤ p * ((p - 1) * d) := by
            simpa [max_eq_right h1] using hK_le
          have hreal2 : (p ^ K : ℝ) ≤ (p : ℝ) * (((p : ℝ) - 1) * (d : ℝ)) := by
            have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hp.out.pos
            have hcast : ((p ^ K : ℕ) : ℝ) ≤ ((p * ((p - 1) * d) : ℕ) : ℝ) :=
              by exact_mod_cast hpK_le2
            push_cast [this] at hcast
            exact hcast
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
          have hd_pos : 0 < (d : ℝ) := by
            by_cases hd0 : d = 0
            · simp [hd0] at h0
            · exact_mod_cast Nat.pos_of_ne_zero hd0
          calc
            (p ^ K : ℝ) ≤ (p : ℝ) * (((p : ℝ) - 1) * (d : ℝ)) := hreal2
            _ < (p : ℝ) * ((p : ℝ) * Real.sqrt n) := by nlinarith
            _ = ((p : ℝ) ^ 2) * Real.sqrt n := by ring
            _ ≤ (Real.sqrt n / 2) * Real.sqrt n := by
                exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg n)
            _ = (n : ℝ) / 2 := by
                rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by exact_mod_cast (by omega : 0 ≤ n))]
            _ < (n : ℝ) := by
                have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
                linarith
      exact_mod_cast hpK_real
    exact and_n_no_period (by omega) hK_lt_n hper_and
  · by_cases hd_lt : (d : ℝ) < Real.sqrt n
    · exact theorem_21_of_lt_sqrt hpq hn13 hn4 hd_lt C hC_sym hC_and
    · have hd_eq : (d : ℝ) = Real.sqrt n := le_antisymm hd_le (le_of_not_gt hd_lt)
      have hd_hi : (d : ℝ) ≤ (n : ℝ) - Real.sqrt n := by
        have h16 : 16 ≤ 4 * p ^ 2 * q ^ 2 := by
          have hp2 := hp.out.two_le
          have hq2 := hq.out.two_le
          have hp4 : 4 ≤ p ^ 2 := by nlinarith
          have hq4 : 4 ≤ q ^ 2 := by nlinarith
          nlinarith
        have hsq4 : 4 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 16 ≤ n))
        have hsq_sq : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
          (Real.mul_self_sqrt (by exact_mod_cast (by omega : 0 ≤ n))).symm
        nlinarith
      have hunc := theorem_21_unconditional hpq hn13 hn4 hd_hi C hC_sym hC_and
      simp only [hd_lt, ↓reduceIte] at hunc
      have hexp : (n : ℝ) / (2 * (d : ℝ) * p * q) = Real.sqrt n / (2 * (p : ℝ) * q) := by
        have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
        have hsq_ne := hsq_pos.ne'
        have hn_sq : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
          (Real.mul_self_sqrt (by exact_mod_cast (by omega : 0 ≤ n))).symm
        calc
          (n : ℝ) / (2 * (d : ℝ) * p * q)
              = (Real.sqrt n * Real.sqrt n) / (2 * Real.sqrt n * p * q) := by
                conv_lhs => rw [hd_eq]; lhs; rw [hn_sq]
          _ = Real.sqrt n / (2 * (p : ℝ) * q) := by field_simp [hsq_ne]
      rwa [hexp]

/-- **Corollary 4**: For constant `d` and primes `p, q`, every symmetric
`MOD_q ∘ MOD_p ∘ AND_d` circuit computing `AND_n` has size `2 ^ Ω(n)`. -/
theorem corollary_4 {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ n ≥ N₀, ∀ (C : ModModAndCircuit p q d n),
        C.IsSymmetric →
        (∀ x : Fin n → Bool, C.eval x = decide (∀ i : Fin n, x i = true)) →
        (2 : ℝ) ^ (c * n) ≤ (C.size : ℝ) := by
  let D := max 1 d
  refine ⟨1 / (2 * D * p * q : ℝ), max 13 (max (d ^ 2) (4 * p ^ 2 * q ^ 2)), ?_, ?_⟩
  · have : 0 < 2 * D * p * q := by
      have hD : 1 ≤ D := le_max_left 1 d
      have hp1 : 1 ≤ p := hp.out.pos
      have hq1 : 1 ≤ q := hq.out.pos
      positivity
    exact div_pos zero_lt_one (by exact_mod_cast this)
  · intro n hn C hC_sym hC_and
    have hn13 : 13 ≤ n := le_trans (le_max_left _ _) hn
    have hnd2 : d ^ 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn4 : 4 * p ^ 2 * q ^ 2 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hd_sqrt : (d : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hnd2)
    have hth3 := theorem_3 hn13 hn4 hd_sqrt C hC_sym hC_and
    by_cases hd0 : d = 0
    · subst hd0
      exact False.elim (and_n_no_circuit_deg_zero (by omega) C hC_and)
    · have hD : D = d := max_eq_right (Nat.one_le_iff_ne_zero.2 hd0)
      have heq : 1 / (2 * (D : ℝ) * p * q) * (n : ℝ) = (n : ℝ) / (2 * d * p * q) := by
        rw [hD]; ring
      rwa [heq]

end Theorem21And3Section

end Papers.lipics_stacs_2025_58
