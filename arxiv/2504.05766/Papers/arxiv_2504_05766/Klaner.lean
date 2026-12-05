module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Leppälä, "On raw moments of the
   binomial distribution", arXiv:2504.05766, https://arxiv.org/abs/2504.05766. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import PaperLib.Order.Monotone.UnimodalSequence
public import Papers.arxiv_2504_05766.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Klaner's Log-Concavity Inequality and Unimodality of Stirling Weights

This module formalizes Lemma 2 of Kalle Leppälä, *On raw moments of the binomial distribution*
(`arXiv:2504.05766`, `moments.tex:106-153`), proving Klaner's ratio inequality for Stirling numbers
of the second kind and deducing log-concavity and unimodality for `S(k, j)`, `S(k, j) (n)_j`, and
`stirlingWeight k n p j = S(k, j) (n)_j p^j` on `1 ≤ j ≤ min k n`. All proofs use only standard
Lean axioms.
-/

namespace Papers.arxiv_2504_05766

public section

private lemma klaner_ineq_nat_all (k : ℕ) :
    ∀ j : ℕ, (j + 1) * (Nat.stirlingSecond k (j - 1) * Nat.stirlingSecond k (j + 1)) ≤
      j * Nat.stirlingSecond k j ^ 2 := by
  induction k with
  | zero =>
    intro j
    simp [Nat.stirlingSecond_zero_succ]
  | succ k ih =>
    intro j
    rcases j with _ | _ | m
    · simp [Nat.stirlingSecond_succ_zero]
    · simp [Nat.stirlingSecond_succ_zero]
    · set a := Nat.stirlingSecond k m
      set b := Nat.stirlingSecond k (m + 1)
      set c := Nat.stirlingSecond k (m + 2)
      set d := Nat.stirlingSecond k (m + 3)
      have hS1 : Nat.stirlingSecond (k + 1) (m + 1) = (m + 1) * b + a :=
        Nat.stirlingSecond_succ_succ k m
      have hS2 : Nat.stirlingSecond (k + 1) (m + 2) = (m + 2) * c + b :=
        Nat.stirlingSecond_succ_succ k (m + 1)
      have hS3 : Nat.stirlingSecond (k + 1) (m + 3) = (m + 3) * d + c :=
        Nat.stirlingSecond_succ_succ k (m + 2)
      have h1 : (m + 2) * (a * c) ≤ (m + 1) * b ^ 2 := by
        simpa [a, b, c] using ih (m + 1)
      have h2 : (m + 3) * (b * d) ≤ (m + 2) * c ^ 2 := by
        simpa [b, c, d] using ih (m + 2)
      have h3 : (m + 3) * (a * d) ≤ (m + 1) * (b * c) := by
        by_cases hbc : b * c = 0
        · have hd : d = 0 := by
            have hklt : k < m + 3 := by
              by_contra hle
              push Not at hle
              have hbpos : 0 < b := stirlingSecond_pos (by omega) (by omega)
              have hcpos : 0 < c := stirlingSecond_pos (by omega) (by omega)
              exact (Nat.mul_ne_zero hbpos.ne' hcpos.ne') hbc
            exact Nat.stirlingSecond_eq_zero_of_lt hklt
          simp [hd]
        · have hmul : (m + 2) * (b * c) * ((m + 3) * (a * d)) ≤
              (m + 2) * (b * c) * ((m + 1) * (b * c)) := by
            calc
              (m + 2) * (b * c) * ((m + 3) * (a * d))
                  = ((m + 2) * (a * c)) * ((m + 3) * (b * d)) := by ring
              _ ≤ ((m + 1) * b ^ 2) * ((m + 2) * c ^ 2) := Nat.mul_le_mul h1 h2
              _ = (m + 2) * (b * c) * ((m + 1) * (b * c)) := by ring
          exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hbc))
      have hkey : (m + 2) * ((m + 3) * (((m + 1) * b + a) * ((m + 3) * d + c))) ≤
          (m + 2) * ((m + 2) * ((m + 2) * c + b) ^ 2) := by
        have hsq : (m + 1) * (m + 3) ≤ (m + 2) * (m + 2) := by nlinarith
        calc
          (m + 2) * ((m + 3) * (((m + 1) * b + a) * ((m + 3) * d + c)))
              = (m + 3) * ((m + 2) * (a * c))
                + (m + 2) * (m + 3) * ((m + 3) * (a * d))
                + (m + 2) * (m + 3) * (m + 1) * (b * c)
                + (m + 2) * (m + 1) * (m + 3) * ((m + 3) * (b * d)) := by ring
          _ ≤ (m + 3) * ((m + 1) * b ^ 2)
                + (m + 2) * (m + 3) * ((m + 1) * (b * c))
                + (m + 2) * (m + 3) * (m + 1) * (b * c)
                + (m + 2) * (m + 1) * (m + 3) * ((m + 2) * c ^ 2) := by
            gcongr
          _ = (m + 1) * (m + 3) * ((m + 2) * c + b) ^ 2 := by ring
          _ ≤ (m + 2) * (m + 2) * ((m + 2) * c + b) ^ 2 := Nat.mul_le_mul_right _ hsq
          _ = (m + 2) * ((m + 2) * ((m + 2) * c + b) ^ 2) := by ring
      have hgoal : (m + 3) * (((m + 1) * b + a) * ((m + 3) * d + c)) ≤
          (m + 2) * ((m + 2) * c + b) ^ 2 :=
        Nat.le_of_mul_le_mul_left hkey (by omega)
      simpa only [Nat.add_sub_cancel, hS1, hS2, hS3] using hgoal

/-- Cleared-denominator natural-number form of Klaner's inequality for Stirling numbers of the
second kind: `(j + 1) S(k, j - 1) S(k, j + 1) ≤ j S(k, j)^2`. -/
theorem klaner_ineq_nat (k j : ℕ) :
    (j + 1) * (Nat.stirlingSecond k (j - 1) * Nat.stirlingSecond k (j + 1)) ≤
      j * Nat.stirlingSecond k j ^ 2 :=
  klaner_ineq_nat_all k j

/-- Klaner's inequality for Stirling numbers of the second kind:
`(j + 1) S(k, j + 1) / S(k, j) ≤ j S(k, j) / S(k, j - 1)` for `2 ≤ j ≤ k - 1`. -/
theorem klaner_ineq {k j : ℕ} (hj : 2 ≤ j) (hjk : j + 1 ≤ k) :
    (j + 1 : ℝ) * (Nat.stirlingSecond k (j + 1) : ℝ) / (Nat.stirlingSecond k j : ℝ) ≤
      (j : ℝ) * (Nat.stirlingSecond k j : ℝ) / (Nat.stirlingSecond k (j - 1) : ℝ) := by
  have hS1 : (0 : ℝ) < (Nat.stirlingSecond k (j - 1) : ℝ) :=
    Nat.cast_pos.mpr (stirlingSecond_pos (by omega) (by omega))
  have hS2 : (0 : ℝ) < (Nat.stirlingSecond k j : ℝ) :=
    Nat.cast_pos.mpr (stirlingSecond_pos (by omega) (by omega))
  rw [div_le_div_iff₀ hS2 hS1]
  have hnat : ((j + 1) * (Nat.stirlingSecond k (j - 1) * Nat.stirlingSecond k (j + 1)) : ℝ) ≤
      (j * Nat.stirlingSecond k j ^ 2 : ℝ) := by
    exact_mod_cast klaner_ineq_nat k j
  nlinarith

private lemma stirlingSecond_log_concave_nat (k j : ℕ) :
    Nat.stirlingSecond k (j - 1) * Nat.stirlingSecond k (j + 1) ≤
      Nat.stirlingSecond k j ^ 2 := by
  rcases j with _ | j
  · rcases k with _ | k
    · simp [Nat.stirlingSecond_zero_succ]
    · simp [Nat.stirlingSecond_succ_zero]
  · have hkl : (j + 2) * (Nat.stirlingSecond k j * Nat.stirlingSecond k (j + 2)) ≤
        (j + 1) * Nat.stirlingSecond k (j + 1) ^ 2 := by
      simpa only [Nat.add_sub_cancel] using klaner_ineq_nat_all k (j + 1)
    have hle : (j + 1) * (Nat.stirlingSecond k j * Nat.stirlingSecond k (j + 2)) ≤
        (j + 1) * Nat.stirlingSecond k (j + 1) ^ 2 :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hkl
    simpa only [Nat.add_sub_cancel] using Nat.le_of_mul_le_mul_left hle (by omega)

private lemma descFactorial_log_concave_nat (n j : ℕ) (hj : 1 ≤ j) :
    n.descFactorial (j - 1) * n.descFactorial (j + 1) ≤ n.descFactorial j ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h1 : n.descFactorial (m + 1) = (n - m) * n.descFactorial m :=
    Nat.descFactorial_succ n m
  have h2 : n.descFactorial (m + 2) = (n - (m + 1)) * n.descFactorial (m + 1) :=
    Nat.descFactorial_succ n (m + 1)
  have hsub : n - (m + 1) ≤ n - m := by omega
  change n.descFactorial m * n.descFactorial (m + 2) ≤ n.descFactorial (m + 1) ^ 2
  calc
    n.descFactorial m * n.descFactorial (m + 2)
        = (n - (m + 1)) * (n.descFactorial m * n.descFactorial (m + 1)) := by rw [h2]; ring
    _ ≤ (n - m) * (n.descFactorial m * n.descFactorial (m + 1)) :=
      Nat.mul_le_mul_right _ hsub
    _ = ((n - m) * n.descFactorial m) * n.descFactorial (m + 1) := by ring
    _ = n.descFactorial (m + 1) ^ 2 := by rw [← h1, sq]

/-- The sequence `j ↦ S(k, j)` on `1 ≤ j ≤ min k n` is log-concave. -/
theorem stirlingSecond_isLogConcaveFin (k n : ℕ) :
    IsLogConcaveFin (fun i : Fin (min k n) ↦ (Nat.stirlingSecond k (i.1 + 1) : ℝ)) := by
  intro i hi
  have hnat := stirlingSecond_log_concave_nat k (i + 2)
  have hcast : ((Nat.stirlingSecond k (i + 1) * Nat.stirlingSecond k (i + 3) : ℕ) : ℝ) ≤
      ((Nat.stirlingSecond k (i + 2) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa [Nat.add_assoc] using hcast

/-- The sequence `j ↦ S(k, j)` on `1 ≤ j ≤ min k n` is unimodal for `1 ≤ k, n`. -/
theorem stirlingSecond_isUnimodalFin {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsUnimodalFin (fun i : Fin (min k n) ↦ (Nat.stirlingSecond k (i.1 + 1) : ℝ)) := by
  have hpos : ∀ i : Fin (min k n), 0 < (Nat.stirlingSecond k (i.1 + 1) : ℝ) := fun i ↦
    Nat.cast_pos.mpr (stirlingSecond_pos (by omega) (by omega))
  exact (stirlingSecond_isLogConcaveFin k n).isUnimodalFin (by omega)
    (fun i ↦ (hpos i).le) (hasNoInternalZerosFin_of_pos hpos)

/-- The sequence `j ↦ S(k, j) (n)_j` on `1 ≤ j ≤ min k n` is log-concave. -/
theorem stirlingSecond_mul_descFactorial_isLogConcaveFin (k n : ℕ) :
    IsLogConcaveFin (fun i : Fin (min k n) ↦
      (Nat.stirlingSecond k (i.1 + 1) : ℝ) * (n.descFactorial (i.1 + 1) : ℝ)) := by
  intro i hi
  have hS := stirlingSecond_log_concave_nat k (i + 2)
  have hD := descFactorial_log_concave_nat n (i + 2) (by omega)
  have hmul : (Nat.stirlingSecond k (i + 1) * Nat.stirlingSecond k (i + 3)) *
        (n.descFactorial (i + 1) * n.descFactorial (i + 3)) ≤
      Nat.stirlingSecond k (i + 2) ^ 2 * n.descFactorial (i + 2) ^ 2 :=
    Nat.mul_le_mul hS hD
  have hcast : (((Nat.stirlingSecond k (i + 1) * Nat.stirlingSecond k (i + 3)) *
        (n.descFactorial (i + 1) * n.descFactorial (i + 3)) : ℕ) : ℝ) ≤
      ((Nat.stirlingSecond k (i + 2) ^ 2 * n.descFactorial (i + 2) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hmul
  push_cast at hcast
  dsimp only
  linarith [hcast]

/-- The sequence `j ↦ S(k, j) (n)_j` on `1 ≤ j ≤ min k n` is unimodal for `1 ≤ k, n`. -/
theorem stirlingSecond_mul_descFactorial_isUnimodalFin {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsUnimodalFin (fun i : Fin (min k n) ↦
      (Nat.stirlingSecond k (i.1 + 1) : ℝ) * (n.descFactorial (i.1 + 1) : ℝ)) := by
  have hpos : ∀ i : Fin (min k n),
      0 < (Nat.stirlingSecond k (i.1 + 1) : ℝ) * (n.descFactorial (i.1 + 1) : ℝ) := by
    intro i
    have hS : 0 < Nat.stirlingSecond k (i.1 + 1) := stirlingSecond_pos (by omega) (by omega)
    have hD : 0 < n.descFactorial (i.1 + 1) := Nat.descFactorial_pos.mpr (by omega)
    positivity
  exact (stirlingSecond_mul_descFactorial_isLogConcaveFin k n).isUnimodalFin (by omega)
    (fun i ↦ (hpos i).le) (hasNoInternalZerosFin_of_pos hpos)

/-- The Stirling weight sequence `j ↦ S(k, j) (n)_j p^j` on `1 ≤ j ≤ min k n` is log-concave
for `0 ≤ p`. -/
theorem stirlingWeight_isLogConcaveFin (k n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    IsLogConcaveFin (fun i : Fin (min k n) ↦ stirlingWeight k n p (i.1 + 1)) := by
  intro i hi
  have hbase := stirlingSecond_mul_descFactorial_isLogConcaveFin k n i hi
  dsimp only at hbase ⊢
  rw [stirlingWeight_def, stirlingWeight_def, stirlingWeight_def]
  have hp1 : 0 ≤ p ^ (i + 1 + 1) := pow_nonneg hp _
  have hp2 : 0 ≤ (p ^ (i + 1 + 1)) ^ 2 := by rw [sq]; exact mul_nonneg hp1 hp1
  have hmul := mul_le_mul_of_nonneg_right hbase hp2
  calc
    (Nat.stirlingSecond k (i + 1) : ℝ) * (n.descFactorial (i + 1) : ℝ) * p ^ (i + 1) *
        ((Nat.stirlingSecond k (i + 2 + 1) : ℝ) * (n.descFactorial (i + 2 + 1) : ℝ) *
          p ^ (i + 2 + 1))
        = (Nat.stirlingSecond k (i + 1) : ℝ) * (n.descFactorial (i + 1) : ℝ) *
            ((Nat.stirlingSecond k (i + 2 + 1) : ℝ) * (n.descFactorial (i + 2 + 1) : ℝ)) *
            (p ^ (i + 1 + 1)) ^ 2 := by ring
    _ ≤ ((Nat.stirlingSecond k (i + 1 + 1) : ℝ) * (n.descFactorial (i + 1 + 1) : ℝ)) ^ 2 *
          (p ^ (i + 1 + 1)) ^ 2 := hmul
    _ = ((Nat.stirlingSecond k (i + 1 + 1) : ℝ) * (n.descFactorial (i + 1 + 1) : ℝ) *
          p ^ (i + 1 + 1)) ^ 2 := by ring

/-- The Stirling weight sequence `j ↦ S(k, j) (n)_j p^j` on `1 ≤ j ≤ min k n` is unimodal
for `1 ≤ k`, `1 ≤ n`, and `0 < p`. -/
theorem stirlingWeight_isUnimodalFin {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {p : ℝ}
    (hp : 0 < p) :
    IsUnimodalFin (fun i : Fin (min k n) ↦ stirlingWeight k n p (i.1 + 1)) := by
  have hpos : ∀ i : Fin (min k n), 0 < stirlingWeight k n p (i.1 + 1) := fun i ↦
    stirlingWeight_pos (by omega) (by omega) (by omega) hp
  exact (stirlingWeight_isLogConcaveFin k n hp.le).isUnimodalFin (by omega)
    (fun i ↦ (hpos i).le) (hasNoInternalZerosFin_of_pos hpos)

/-- If the Stirling weight sequence has a strict local peak `w(b) > max(w(a), w(c))` with
`1 ≤ a < b < c ≤ min k n`, then its global maximum on `[1, min k n]` is attained at some index
`m ∈ [a, c]`. -/
theorem stirlingWeight_le_max_interior_of_local_peak {k n a b c : ℕ} {p : ℝ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hp : 0 < p)
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ min k n)
    (hleft : stirlingWeight k n p a < stirlingWeight k n p b)
    (hright : stirlingWeight k n p c < stirlingWeight k n p b) :
    ∀ j : ℕ, 1 ≤ j → j ≤ min k n →
      ∃ m : ℕ, a ≤ m ∧ m ≤ c ∧ stirlingWeight k n p j ≤ stirlingWeight k n p m := by
  have huni := stirlingWeight_isUnimodalFin (k := k) (n := n) hk hn hp
  obtain ⟨mIdx, hm⟩ := isUnimodalFin_iff.mp huni
  set aIdx : Fin (min k n) := ⟨a - 1, by omega⟩
  set bIdx : Fin (min k n) := ⟨b - 1, by omega⟩
  set cIdx : Fin (min k n) := ⟨c - 1, by omega⟩
  have hma : aIdx ≤ mIdx := by
    by_contra hlt
    push Not at hlt
    have habIdx : aIdx ≤ bIdx := Fin.mk_le_mk.mpr (by omega)
    have hanti : stirlingWeight k n p (bIdx.1 + 1) ≤ stirlingWeight k n p (aIdx.1 + 1) :=
      hm.anti_right hlt.le habIdx
    have haeq : aIdx.1 + 1 = a := by simp only [aIdx]; omega
    have hbeq : bIdx.1 + 1 = b := by simp only [bIdx]; omega
    rw [haeq, hbeq] at hanti
    linarith
  have hmc : mIdx ≤ cIdx := by
    by_contra hlt
    push Not at hlt
    have hbcIdx : bIdx ≤ cIdx := Fin.mk_le_mk.mpr (by omega)
    have hmono : stirlingWeight k n p (bIdx.1 + 1) ≤ stirlingWeight k n p (cIdx.1 + 1) :=
      hm.mono_left hbcIdx hlt.le
    have hbeq : bIdx.1 + 1 = b := by simp only [bIdx]; omega
    have hceq : cIdx.1 + 1 = c := by simp only [cIdx]; omega
    rw [hbeq, hceq] at hmono
    linarith
  intro j hj1 hjn
  refine ⟨mIdx.1 + 1, ?_, ?_, ?_⟩
  · have : a - 1 ≤ mIdx.1 := hma
    omega
  · have : mIdx.1 ≤ c - 1 := hmc
    omega
  · set jIdx : Fin (min k n) := ⟨j - 1, by omega⟩
    have hle := hm.le_mode jIdx
    have hjeq : jIdx.1 + 1 = j := by simp only [jIdx]; omega
    simpa only [hjeq] using hle

end

end Papers.arxiv_2504_05766
