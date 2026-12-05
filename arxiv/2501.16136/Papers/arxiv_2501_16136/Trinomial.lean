module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Quantum binary field
   multiplication with subquadratic Toffoli gate count and low space-time cost",
   arXiv:2501.16136, https://arxiv.org/abs/2501.16136. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16136.LogPhase
public import Papers.arxiv_2501_16136.Ladder

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic-Depth Multiplication for Trinomials (Section 4.1)

This module formalizes Section 4.1 of Vivien Vandaele, *"Quantum binary field multiplication with
subquadratic Toffoli gate count and low space-time cost"* (`arXiv:2501.16136`):

* Closed form and recurrence for the reduction matrix `Q` of any trinomial `P(x) = x^n + x^k + 1`
  (`1 ≤ k < n`) over `GF(2)` (Equations `eq:trinomials`–`main.tex:513`).
* Pure-CNOT logarithmic-depth reduction circuit `trinomialReductionCnotCircuit` realizing
  `|c, 0^n⟩ ↦ |c, (Qᵀ c, 0)⟩` in depth `≤ 2 * Nat.clog 2 n + 2` via `(n - k)` parallel
  `prefixSumLadder` instances.
* Full logarithmic-depth binary-field multipliers `trinomialLogDepthMultiplier` (`{H, CNOT, CCZ}`)
  and `trinomialLogDepthMultiplierToffoli` (`{H, CNOT, Toffoli}`) on
  `logDepthQubits n = 4 * n + 4 * 3 ^ Nat.clog 2 n - 2 ^ Nat.clog 2 n ≤ 7 * 3 ^ Nat.clog 2 n`
  qubits with depth `≤ 10 * Nat.clog 2 n + 7 = O(log₂ n)`, Toffoli/CCZ count `3 ^ Nat.clog 2 n`,
  and space-time cost `O(n^{log₂ 3} log₂ n)` (Table 1).
* Exact verification of the `9 × 8` reduction matrix for `P(x) = x^9 + x^7 + 1`
  (`main.tex:519-533`) and a concrete `GF(2^4)` witness for `P(x) = x^4 + x + 1`.

## Main definitions

* `logDepthQubits`: total qubit count `4 * n + 4 * 3 ^ Nat.clog 2 n - 2 ^ Nat.clog 2 n` of the
  Section 4 multipliers (`= O(n^{log₂ 3})`).
* `trinomialPoly`: binary trinomial `X ^ n + X ^ k + 1` over `ZMod 2`.
* `trinomialReductionCnotCircuit`: pure-CNOT circuit of depth `≤ 2 * Nat.clog 2 n + 2` computing
  `reductionTransposeVec n (trinomialPoly n k)`.
* `trinomialLogDepthMultiplier`, `trinomialLogDepthMultiplierToffoli`: Section 4.1 multipliers.

## Main results

* `trinomialPoly_modByMonic_base`, `trinomialPoly_modByMonic_step`,
  `reductionTransposeVec_trinomial`: exact reduction matrix and transpose action.
* `eval_trinomialLogDepthMultiplier_ket`, `depth_trinomialLogDepthMultiplier_le`,
  `cczCount_trinomialLogDepthMultiplier`: exact multiplication semantics and complexity bounds.
* `isBigO_logDepth_qubits`, `isBigO_trinomialLogDepth_depth`,
  `isBigO_trinomialLogDepth_spacetime`: Table 1 `Asymptotics.IsBigO` bounds.
* `reductionMat_trinomial_9_7`, `gf4_trinomial_witness`: worked paper examples.

## References

* V. Vandaele, *Quantum binary field multiplication with subquadratic Toffoli gate count and low
  space-time cost*, `arXiv:2501.16136`, Section 4.1 and Table 1.
-/

namespace Papers.arxiv_2501_16136

open Cslib.Quantum Cslib.BitString Matrix Polynomial Finset Filter Asymptotics

public section

/-! ### Shared Section 4 Qubit Count and Asymptotics -/

/-- Total qubit count of the Section 4 logarithmic-depth multipliers
(`= 4 * n + 4 * 3 ^ Nat.clog 2 n - 2 ^ Nat.clog 2 n ≤ 7 * 3 ^ Nat.clog 2 n`). -/
abbrev logDepthQubits (n : ℕ) : ℕ :=
  multQubits n (logPhaseAncillas (Nat.clog 2 n))

theorem logDepthQubits_eq (n : ℕ) :
    logDepthQubits n = 4 * n + 4 * 3 ^ Nat.clog 2 n - 2 ^ Nat.clog 2 n := by
  unfold logDepthQubits
  rw [multQubits_eq, logPhaseAncillas_eq]
  have h2 : 2 ^ Nat.clog 2 n ≤ 3 ^ Nat.clog 2 n := Nat.pow_le_pow_left (by omega) _
  omega

theorem logDepthQubits_le (n : ℕ) :
    logDepthQubits n ≤ 7 * 3 ^ Nat.clog 2 n := by
  rw [logDepthQubits_eq]
  have h1 : n ≤ 2 ^ Nat.clog 2 n := le_pow_clog_two n
  have h2 : 2 ^ Nat.clog 2 n ≤ 3 ^ Nat.clog 2 n := Nat.pow_le_pow_left (by omega) _
  omega

/-- Table 1 (Section 4): total qubit count `logDepthQubits n = O(n^{log₂ 3})`. -/
theorem isBigO_logDepth_qubits :
    (fun n : ℕ ↦ (logDepthQubits n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ Real.logb 2 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨21, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hq : (logDepthQubits n : ℝ) ≤ 7 * (3 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast logDepthQubits_le n
  have h3 := three_pow_clog_two_le hn
  push_cast at h3
  rw [Real.logb, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  linarith

/-! ### Section 4.1 Trinomial Algebra -/

/-- Binary trinomial `P(x) = x^n + x^k + 1` over `ZMod 2` (`main.tex:490`). -/
noncomputable def trinomialPoly (n k : ℕ) : Polynomial (ZMod 2) :=
  X ^ n + X ^ k + 1

private theorem poly_zmod2_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext m
  simp only [coeff_add, coeff_zero]
  exact zmod2_add_self _

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff (ZMod 2) k) f s

private theorem reductionMat_eq_coeff {n : ℕ} {P : (ZMod 2)[X]} (hPm : P.Monic)
    (hPd : P.natDegree = n) (r : Fin n) (j : Fin (n - 1)) :
    reductionMat n P r j = (X ^ (n + (j : ℕ)) %ₘ P).coeff r := by
  have h := congr_arg (fun p ↦ p.coeff r.1) (reductionMat_spec hPm hPd j)
  rw [vecToPoly_coeff, dite_eq_left r.2] at h
  exact h

theorem trinomialPoly_monic {n k : ℕ} (hk : k < n) : (trinomialPoly n k).Monic := by
  unfold trinomialPoly
  rw [add_assoc]
  apply (monic_X_pow n).add_of_left
  have hdeg : (X ^ k + (1 : Polynomial (ZMod 2))).degree ≤ (k : WithBot ℕ) :=
    le_trans (degree_add_le _ _) (max_le (by rw [degree_X_pow])
      (by rw [degree_one]; exact WithBot.coe_le_coe.mpr (Nat.zero_le k)))
  exact lt_of_le_of_lt hdeg (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hk)

theorem trinomialPoly_natDegree {n k : ℕ} (hk : k < n) :
    (trinomialPoly n k).natDegree = n := by
  unfold trinomialPoly
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · have hle : (X ^ k + (1 : Polynomial (ZMod 2))).natDegree ≤ k :=
      le_trans (natDegree_add_le _ _) (max_le (by simp) (by simp))
    simpa [natDegree_X_pow] using lt_of_le_of_lt hle hk

/-- Equation `eq:trinomials` (`main.tex:496`): `X^(n + j) %ₘ P = (X^(k + j) + X^j) %ₘ P`. -/
theorem trinomialPoly_modByMonic_eq {n k : ℕ} (hk : k < n) (j : ℕ) :
    (X ^ (n + j) : Polynomial (ZMod 2)) %ₘ trinomialPoly n k =
      (X ^ (k + j) + X ^ j) %ₘ trinomialPoly n k := by
  have hm := trinomialPoly_monic hk
  have hdecomp : (X ^ (n + j) : Polynomial (ZMod 2)) =
      (X ^ (k + j) + X ^ j) + trinomialPoly n k * X ^ j := by
    unfold trinomialPoly
    have h1 : (X ^ n + X ^ k + 1 : Polynomial (ZMod 2)) * X ^ j =
        X ^ (n + j) + (X ^ (k + j) + X ^ j) := by
      simp only [add_mul, one_mul, ← pow_add, add_assoc]
    rw [h1, ← add_assoc, add_comm (X ^ (k + j) + X ^ j) (X ^ (n + j)), add_assoc,
      poly_zmod2_add_self, add_zero]
  have hzero : (trinomialPoly n k * X ^ j) %ₘ trinomialPoly n k = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_right _ _)
  rw [hdecomp, Polynomial.add_modByMonic, hzero, add_zero]

/-- Base case (`main.tex:501`): for `j < n - k`, `X^(n + j) %ₘ P = X^(k + j) + X^j`. -/
theorem trinomialPoly_modByMonic_base {n k : ℕ} (hk : k < n) {j : ℕ} (hj : j < n - k) :
    (X ^ (n + j) : Polynomial (ZMod 2)) %ₘ trinomialPoly n k = X ^ (k + j) + X ^ j := by
  rw [trinomialPoly_modByMonic_eq hk j]
  have hm := trinomialPoly_monic hk
  rw [Polynomial.modByMonic_eq_self_iff hm]
  have hdegP : (trinomialPoly n k).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, trinomialPoly_natDegree hk]
  rw [hdegP]
  have hle : (X ^ (k + j) + X ^ j : Polynomial (ZMod 2)).degree ≤ ((k + j : ℕ) : WithBot ℕ) :=
    le_trans (degree_add_le _ _) (max_le (by rw [degree_X_pow])
      (by rw [degree_X_pow]; exact WithBot.coe_le_coe.mpr (Nat.le_add_left j k)))
  exact lt_of_le_of_lt hle (by exact_mod_cast (show k + j < n by omega))

/-- Recursive relation (`main.tex:506-513`): for `n - k ≤ j < n`, column `j` equals column
`j - (n - k)` plus `X^j`. -/
theorem trinomialPoly_modByMonic_step {n k : ℕ} (hk : k < n) {j : ℕ}
    (hjlo : n - k ≤ j) (hjhi : j < n) :
    (X ^ (n + j) : Polynomial (ZMod 2)) %ₘ trinomialPoly n k =
      ((X ^ (n + (j - (n - k))) : Polynomial (ZMod 2)) %ₘ trinomialPoly n k) + X ^ j := by
  have hm := trinomialPoly_monic hk
  have hkj : k + j = n + (j - (n - k)) := by omega
  rw [trinomialPoly_modByMonic_eq hk j, hkj, Polynomial.add_modByMonic]
  congr 1
  rw [Polynomial.modByMonic_eq_self_iff hm,
    Polynomial.degree_eq_natDegree hm.ne_zero, trinomialPoly_natDegree hk, degree_X_pow]
  exact WithBot.coe_lt_coe.mpr hjhi

/-- Closed form for `X^(n + j) %ₘ trinomialPoly n k` (`0 ≤ j < n`) along residue chains mod
`s = n - k`. -/
theorem trinomialPoly_modByMonic_closed {n k : ℕ} (hk : k < n) :
    ∀ {j : ℕ}, j < n →
      (X ^ (n + j) : Polynomial (ZMod 2)) %ₘ trinomialPoly n k =
        X ^ (k + j % (n - k)) +
          ∑ t ∈ Finset.range (j / (n - k) + 1), X ^ (j % (n - k) + t * (n - k)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    set s := n - k
    have hs : 0 < s := by omega
    by_cases hlt : j < s
    · rw [trinomialPoly_modByMonic_base hk hlt, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
      simp
    · have hge : s ≤ j := by omega
      rw [trinomialPoly_modByMonic_step hk hge hj, ih (j - s) (by omega) (by omega)]
      have hmod : (j - s) % s = j % s := by
        have h := Nat.add_mod_right (j - s) s
        rw [Nat.sub_add_cancel hge] at h
        exact h.symm
      have hdiv : (j - s) / s + 1 = j / s := by
        have h := Nat.add_div_right (j - s) hs
        rw [Nat.sub_add_cancel hge] at h
        exact h.symm
      have hlast : j % s + j / s * s = j := by
        have := Nat.div_add_mod j s
        linarith
      rw [hmod, hdiv, Finset.sum_range_succ, hlast, add_assoc]

/-- Exact transpose action of the reduction matrix for `trinomialPoly n k` (`1 ≤ k < n`): for
`j < n - 1` and `s = n - k`, `(Qᵀ c)_j = c_{k + j % s} + ∑_{t=0}^{j / s} c_{j % s + t * s}`. -/
theorem reductionTransposeVec_trinomial {n k : ℕ} (hk : k < n) (c : Fin n → ZMod 2) (j : Fin n) :
    reductionTransposeVec n (trinomialPoly n k) c j =
      if (j : ℕ) < n - 1 then
        c ⟨k + (j : ℕ) % (n - k), by have := Nat.mod_lt (j : ℕ) (show 0 < n - k by omega); omega⟩ +
          ∑ t ∈ Finset.range ((j : ℕ) / (n - k) + 1),
            if hidx : (j : ℕ) % (n - k) + t * (n - k) < n then
              c ⟨(j : ℕ) % (n - k) + t * (n - k), hidx⟩
            else 0
      else 0 := by
  rw [reductionTransposeVec_eq_mulVec, Matrix.mulVec, dotProduct]
  by_cases hj : (j : ℕ) < n - 1
  · rw [ite_eq_left hj]
    have hcoeff : ∀ r : Fin n,
        reductionTransposeMat n (trinomialPoly n k) j r =
          (if (r : ℕ) = k + (j : ℕ) % (n - k) then (1 : ZMod 2) else 0) +
            ∑ t ∈ Finset.range ((j : ℕ) / (n - k) + 1),
              if (r : ℕ) = (j : ℕ) % (n - k) + t * (n - k) then (1 : ZMod 2) else 0 := by
      intro r
      rw [reductionTransposeMat_apply_lt (trinomialPoly n k) j r hj,
        reductionMat_eq_coeff (trinomialPoly_monic hk) (trinomialPoly_natDegree hk),
        trinomialPoly_modByMonic_closed hk (by omega)]
      simp only [coeff_add, coeff_X_pow, coeff_finset_sum]
    simp_rw [hcoeff, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · have hklt : k + (j : ℕ) % (n - k) < n := by
        have := Nat.mod_lt (j : ℕ) (show 0 < n - k by omega); omega
      rw [Finset.sum_eq_single ⟨k + (j : ℕ) % (n - k), hklt⟩]
      · simp
      · intro r _ hr
        have hne : (r : ℕ) ≠ k + (j : ℕ) % (n - k) := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      have hidx : (j : ℕ) % (n - k) + t * (n - k) < n := by
        have h1 : (j : ℕ) % (n - k) + (j : ℕ) / (n - k) * (n - k) = (j : ℕ) := by
          have := Nat.div_add_mod (j : ℕ) (n - k); linarith
        have h2 : t * (n - k) ≤ (j : ℕ) / (n - k) * (n - k) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [dite_eq_left hidx, Finset.sum_eq_single ⟨(j : ℕ) % (n - k) + t * (n - k), hidx⟩]
      · simp
      · intro r _ hr
        have hne : (r : ℕ) ≠ (j : ℕ) % (n - k) + t * (n - k) := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · simp
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [reductionTransposeMat_apply_ge (trinomialPoly n k) j r hj, zero_mul]

/-! ### Section 4.1 Pure-CNOT Logarithmic-Depth Reduction Circuit -/

private def trinomialChainLen (n k : ℕ) (i : Fin (n - k)) : ℕ :=
  (n - 2 - i.1) / (n - k) + 1

private theorem trinomialChainLen_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (i : Fin (n - k)) : trinomialChainLen n k i ≤ n := by
  unfold trinomialChainLen
  have h1 : (n - 2 - i.1) / (n - k) ≤ n - 2 - i.1 := Nat.div_le_self _ _
  omega

private def trinomialChainEmb {n k W : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (eC' : Fin n ↪ Fin W) (i : Fin (n - k)) : Fin (trinomialChainLen n k i) ↪ Fin W :=
  ⟨fun t ↦ eC' ⟨i.1 + t.1 * (n - k), by
    have ht : t.1 ≤ (n - 2 - i.1) / (n - k) := by
      have := t.2; unfold trinomialChainLen at this; omega
    have hmul : t.1 * (n - k) ≤ n - 2 - i.1 :=
      le_trans (Nat.mul_le_mul_right _ ht) (Nat.div_mul_le_self _ _)
    omega⟩,
   fun t₁ t₂ h ↦ Fin.ext (by
     have h' := congr_arg Fin.val (eC'.injective h)
     dsimp at h'
     have hs : 0 < n - k := by omega
     nlinarith)⟩

private def trinomialLadderItems {n k W : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (eC' : Fin n ↪ Fin W) :
    List (Σ m : ℕ, (Fin m ↪ Fin W) × LayeredCircuit m × ((Fin m → Bool) → Fin m → Bool)) :=
  (List.finRange (n - k)).map fun i ↦
    ⟨trinomialChainLen n k i, trinomialChainEmb hk1 hkn eC' i,
      prefixSumLadder (trinomialChainLen n k i), prefixSumVec⟩

private theorem trinomialLadderItems_disjoint {n k W : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (eC' : Fin n ↪ Fin W) :
    (trinomialLadderItems hk1 hkn eC').Pairwise
      (fun a b ↦ ∀ t₁ t₂, a.2.1 t₁ ≠ b.2.1 t₂) := by
  unfold trinomialLadderItems
  rw [List.pairwise_map]
  refine (List.nodup_finRange (n - k)).imp ?_
  intro i₁ i₂ hne t₁ t₂ heq
  have hval := congr_arg Fin.val (eC'.injective heq)
  dsimp [trinomialChainEmb] at hval
  have hmod1 : (i₁.1 + t₁.1 * (n - k)) % (n - k) = i₁.1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₁.2]
  have hmod2 : (i₂.1 + t₂.1 * (n - k)) % (n - k) = i₂.1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₂.2]
  have hmod := congr_arg (· % (n - k)) hval
  rw [hmod1, hmod2] at hmod
  exact hne (Fin.ext hmod)

/-- **Section 4.1 logarithmic-depth pure-CNOT reduction circuit** for a trinomial
`P(x) = x^n + x^k + 1` (`1 ≤ k < n`): implements `|c, 0^n⟩ ↦ |c, (Qᵀ c, 0)⟩` in depth
`≤ 2 * Nat.clog 2 n + 2` using `(n - k)` parallel `prefixSumLadder` instances. -/
def trinomialReductionCnotCircuit {n k W : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (eC eC' : Fin n ↪ Fin W) (hdisj : ∀ i j, eC i ≠ eC' j) : LayeredCircuit W :=
  let eCInit : Fin (n - 1) ↪ Fin W :=
    ⟨fun j ↦ eC ⟨j, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := congr_arg Fin.val (eC.injective h); dsimp at this; exact this)⟩
  let eC'Init : Fin (n - 1) ↪ Fin W :=
    ⟨fun j ↦ eC' ⟨j, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := congr_arg Fin.val (eC'.injective h); dsimp at this; exact this)⟩
  let layer1 := regCnotLayer eCInit eC'Init (fun i j ↦ hdisj _ _)
  let eCHi : Fin (n - k) ↪ Fin W :=
    ⟨fun i ↦ eC ⟨k + i, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := congr_arg Fin.val (eC.injective h); dsimp at this; omega)⟩
  let eC'Lo : Fin (n - k) ↪ Fin W :=
    ⟨fun i ↦ eC' ⟨i, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := congr_arg Fin.val (eC'.injective h); dsimp at this; exact this)⟩
  let layer2 := regCnotLayer eCHi eC'Lo (fun i j ↦ hdisj _ _)
  let items := trinomialLadderItems hk1 hkn eC'
  have hpw : (items.map fun it ↦ it.2.2.1.mapWires it.2.1).Pairwise
      (fun C₁ C₂ ↦ Disjoint C₁.wires C₂.wires) := by
    rw [List.pairwise_map]
    exact (trinomialLadderItems_disjoint hk1 hkn eC').imp fun h ↦
      disjoint_wires_mapWires _ _ _ _ h
  let stage3 := LayeredCircuit.parallelList (items.map fun it ↦ it.2.2.1.mapWires it.2.1) hpw
  (LayeredCircuit.ofLayer layer1).append ((LayeredCircuit.ofLayer layer2).append stage3)

theorem isCnotOnly_trinomialReductionCnotCircuit {n k W : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (eC eC' : Fin n ↪ Fin W) (hdisj : ∀ i j, eC i ≠ eC' j) :
    (trinomialReductionCnotCircuit hk1 hkn eC eC' hdisj).IsCnotOnly := by
  unfold trinomialReductionCnotCircuit
  refine LayeredCircuit.isCnotOnly_append
    (LayeredCircuit.isCnotOnly_ofLayer (isCnotOnly_regCnotLayer _ _ _))
    (LayeredCircuit.isCnotOnly_append
      (LayeredCircuit.isCnotOnly_ofLayer (isCnotOnly_regCnotLayer _ _ _))
      (LayeredCircuit.isCnotOnly_parallelList _ _ ?_))
  intro C hC
  rw [List.mem_map] at hC
  rcases hC with ⟨it, hit, rfl⟩
  simp only [trinomialLadderItems, List.mem_map] at hit
  rcases hit with ⟨i, _, rfl⟩
  exact LayeredCircuit.isCnotOnly_mapWires _ (isCnotOnly_prefixSumLadder _)

theorem depth_trinomialReductionCnotCircuit_le {n k W : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (eC eC' : Fin n ↪ Fin W) (hdisj : ∀ i j, eC i ≠ eC' j) :
    (trinomialReductionCnotCircuit hk1 hkn eC eC' hdisj).depth ≤ 2 * Nat.clog 2 n + 2 := by
  unfold trinomialReductionCnotCircuit
  simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_ofLayer]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left
    (LayeredCircuit.depth_parallelList_le (d := 2 * Nat.clog 2 n) _ _ fun C hC ↦ ?_) 1) 1)
    (by omega)
  rw [List.mem_map] at hC
  rcases hC with ⟨it, hit, rfl⟩
  simp only [trinomialLadderItems, List.mem_map] at hit
  rcases hit with ⟨i, _, rfl⟩
  rw [LayeredCircuit.depth_mapWires]
  exact le_trans (depth_prefixSumLadder_le _)
    (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 (trinomialChainLen_le hk1 hkn i)))

/-- Exact computational-basis semantics of `trinomialReductionCnotCircuit`: when the target
register `eC'` starts in `|0^n⟩`, maps `|x⟩` to writing `bitEquiv ∘ reductionTransposeVec` into
`eC'` while leaving every other wire untouched. -/
theorem eval_trinomialReductionCnotCircuit_ket {n k W : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (eC eC' : Fin n ↪ Fin W) (hdisj : ∀ i j, eC i ≠ eC' j)
    (x : Fin W → Bool) (hzero : ∀ j : Fin n, x (eC' j) = false) :
    (trinomialReductionCnotCircuit hk1 hkn eC eC' hdisj).eval (ket x) =
      ket (glue eC'
        (bitEquiv ∘ reductionTransposeVec n (trinomialPoly n k) (bitEquiv.symm ∘ x ∘ eC)) x) := by
  unfold trinomialReductionCnotCircuit
  simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_ofLayer, eval_regCnotLayer_ket]
  let eCInit : Fin (n - 1) ↪ Fin W :=
    ⟨fun j ↦ eC ⟨j, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := congr_arg Fin.val (eC.injective h); dsimp at this; exact this)⟩
  let eC'Init : Fin (n - 1) ↪ Fin W :=
    ⟨fun j ↦ eC' ⟨j, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := congr_arg Fin.val (eC'.injective h); dsimp at this; exact this)⟩
  let eCHi : Fin (n - k) ↪ Fin W :=
    ⟨fun i ↦ eC ⟨k + i, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := congr_arg Fin.val (eC.injective h); dsimp at this; omega)⟩
  let eC'Lo : Fin (n - k) ↪ Fin W :=
    ⟨fun i ↦ eC' ⟨i, by omega⟩, fun _ _ h ↦ Fin.ext (by
      have := congr_arg Fin.val (eC'.injective h); dsimp at this; exact this)⟩
  let y1 : Fin W → Bool :=
    glue eC'Init (fun j ↦ x (eC'Init j) ^^ x (eCInit j)) x
  let y2 : Fin W → Bool :=
    glue eC'Lo (fun i ↦ y1 (eC'Lo i) ^^ y1 (eCHi i)) y1
  have hy1_C' : ∀ r : Fin n, y1 (eC' r) =
      if hr : (r : ℕ) < n - 1 then x (eC r) else false := by
    intro r
    dsimp only [y1]
    by_cases hr : (r : ℕ) < n - 1
    · rw [dite_eq_left hr]
      have hre : eC' r = eC'Init ⟨r, hr⟩ := rfl
      rw [hre, glue_apply_emb]
      change (x (eC' r) ^^ x (eC r)) = x (eC r)
      rw [hzero r, Bool.false_xor]
    · rw [dite_eq_right hr]
      have hnot : ∀ j : Fin (n - 1), eC'Init j ≠ eC' r := fun j hj ↦ by
        have hv := congr_arg Fin.val (eC'.injective hj); dsimp [eC'Init] at hv; omega
      rw [glue_of_not _ _ _ hnot, hzero r]
  have hy1_other : ∀ w : Fin W, (∀ r : Fin n, eC' r ≠ w) → y1 w = x w := fun w hw ↦
    glue_of_not _ _ _ fun j hj ↦ hw ⟨j, by omega⟩ hj
  have hy2_C' : ∀ r : Fin n, y2 (eC' r) =
      if h1 : (r : ℕ) < n - k then
        (x (eC r) ^^ x (eC ⟨k + r, by omega⟩))
      else if h2 : (r : ℕ) < n - 1 then x (eC r) else false := by
    intro r
    dsimp only [y2]
    by_cases h1 : (r : ℕ) < n - k
    · rw [dite_eq_left h1]
      have hre : eC' r = eC'Lo ⟨r, h1⟩ := rfl
      rw [hre, glue_apply_emb]
      change (y1 (eC' r) ^^ y1 (eC ⟨k + r, by omega⟩)) = _
      rw [hy1_C' r, dite_eq_left (by omega), hy1_other _ (fun s h ↦ hdisj _ _ h.symm)]
    · rw [dite_eq_right h1]
      have hnot : ∀ i : Fin (n - k), eC'Lo i ≠ eC' r := fun i hi ↦ by
        have hv := congr_arg Fin.val (eC'.injective hi); dsimp [eC'Lo] at hv; omega
      rw [glue_of_not _ _ _ hnot, hy1_C' r]
  have hy2_other : ∀ w : Fin W, (∀ r : Fin n, eC' r ≠ w) → y2 w = x w := fun w hw ↦ by
    have hnot : ∀ i : Fin (n - k), eC'Lo i ≠ w := fun i hi ↦ hw ⟨i, by omega⟩ hi
    exact (glue_of_not _ _ _ hnot).trans (hy1_other w hw)
  have hsem : ∀ it ∈ trinomialLadderItems hk1 hkn eC',
      ∀ z, it.2.2.1.eval (ket z) = ket (it.2.2.2 z) := by
    intro it hit z
    simp only [trinomialLadderItems, List.mem_map] at hit
    rcases hit with ⟨i, _, rfl⟩
    exact eval_prefixSumLadder_ket _ z
  rw [eval_parallelList_mapWires_ket (trinomialLadderItems hk1 hkn eC') hsem _ y2]
  congr 1
  funext w
  by_cases hmem : ∃ r : Fin n, eC' r = w
  · rcases hmem with ⟨r, rfl⟩
    rw [glue_apply_emb]
    by_cases hr : (r : ℕ) < n - 1
    · let i : Fin (n - k) := ⟨(r : ℕ) % (n - k), Nat.mod_lt _ (by omega)⟩
      have hi : i.1 < n - k := i.2
      let t0 : Fin (trinomialChainLen n k i) := ⟨0, Nat.succ_pos _⟩
      let q : Fin (trinomialChainLen n k i) :=
        ⟨(r : ℕ) / (n - k), by
          unfold trinomialChainLen
          have h1 : (r : ℕ) % (n - k) + (r : ℕ) / (n - k) * (n - k) = (r : ℕ) := by
            have := Nat.div_add_mod (r : ℕ) (n - k); linarith
          have h2 : (r : ℕ) / (n - k) ≤ (n - 2 - (r : ℕ) % (n - k)) / (n - k) := by
            rw [Nat.le_div_iff_mul_le (by omega)]; omega
          dsimp [i]; omega⟩
      have hre : eC' r = trinomialChainEmb hk1 hkn eC' i q := by
        change eC' r = eC' ⟨i.1 + q.1 * (n - k), _⟩
        congr 1; apply Fin.ext; dsimp [i, q]
        have := Nat.div_add_mod (r : ℕ) (n - k); linarith
      let mapped : List (Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool)) :=
        (trinomialLadderItems hk1 hkn eC').map fun it ↦ ⟨it.1, it.2.1, it.2.2.2⟩
      have hdisjM : mapped.Pairwise (fun a b ↦ ∀ t₁ t₂, a.2.1 t₁ ≠ b.2.1 t₂) := by
        unfold mapped
        rw [List.pairwise_map]
        exact trinomialLadderItems_disjoint hk1 hkn eC'
      have hit : (⟨trinomialChainLen n k i, trinomialChainEmb hk1 hkn eC' i, prefixSumVec⟩ :
          Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool)) ∈ mapped := by
        unfold mapped trinomialLadderItems
        rw [List.mem_map]
        exact ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩
      rw [hre, applyDisjointList_apply_mem mapped hdisjM y2 hit q]
      dsimp only
      rw [Function.comp_apply, prefixSumVec_apply]
      simp only [Function.comp_apply]
      congr 1
      rw [reductionTransposeVec_trinomial hkn _ r, ite_eq_left hr]
      have hterm0 : bitEquiv.symm (y2 (trinomialChainEmb hk1 hkn eC' i t0)) =
          bitEquiv.symm (x (eC ⟨i.1, by omega⟩)) +
            bitEquiv.symm (x (eC ⟨k + i.1, by omega⟩)) := by
        change bitEquiv.symm (y2 (eC' ⟨i.1 + 0 * (n - k), _⟩)) = _
        rw [hy2_C', dite_eq_left (by dsimp; omega), bitEquiv_symm_xor]
        congr 1 <;> (congr 3; apply Fin.ext; dsimp; omega)
      have htermPos : ∀ (t : Fin (trinomialChainLen n k i)), 0 < (t : ℕ) →
          bitEquiv.symm (y2 (trinomialChainEmb hk1 hkn eC' i t)) =
            bitEquiv.symm (x (eC ⟨i.1 + t.1 * (n - k), by
              have ht := t.2; unfold trinomialChainLen at ht
              have hmul : t.1 * (n - k) ≤ n - 2 - i.1 :=
                le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self _ _)
              omega⟩)) := by
        intro t ht
        change bitEquiv.symm (y2 (eC' ⟨i.1 + t.1 * (n - k), _⟩)) = _
        have hlt : i.1 + t.1 * (n - k) < n - 1 := by
          have ht2 := t.2; unfold trinomialChainLen at ht2
          have hmul : t.1 * (n - k) ≤ n - 2 - i.1 :=
            le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self _ _)
          omega
        have hge : ¬ i.1 + t.1 * (n - k) < n - k := by
          have : 1 * (n - k) ≤ t.1 * (n - k) := Nat.mul_le_mul_right _ ht
          omega
        rw [hy2_C', dite_eq_right hge, dite_eq_left hlt]
      have hsplit : ∀ t : Fin (trinomialChainLen n k i),
          (if t ≤ q then bitEquiv.symm (y2 (trinomialChainEmb hk1 hkn eC' i t)) else 0) =
            (if t = t0 then bitEquiv.symm (x (eC ⟨k + i.1, by omega⟩)) else 0) +
            (if t ≤ q then
              bitEquiv.symm (x (eC ⟨i.1 + t.1 * (n - k), by
                have ht2 := t.2; unfold trinomialChainLen at ht2
                have hmul : t.1 * (n - k) ≤ n - 2 - i.1 :=
                  le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self _ _)
                omega⟩))
             else 0) := by
        intro t
        by_cases ht0 : t = t0
        · subst ht0
          have h0q : t0 ≤ q := Nat.zero_le _
          simp only [h0q, ↓reduceIte, hterm0]
          have hidx0 : (⟨i.1 + 0 * (n - k), by omega⟩ : Fin n) = ⟨i.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          change bitEquiv.symm (x (eC ⟨i.1, by omega⟩)) +
              bitEquiv.symm (x (eC ⟨k + i.1, by omega⟩)) =
            bitEquiv.symm (x (eC ⟨k + i.1, by omega⟩)) +
              bitEquiv.symm (x (eC ⟨i.1 + 0 * (n - k), by omega⟩))
          rw [hidx0, add_comm]
        · have htpos : 0 < (t : ℕ) := by
            have hne : (t : ℕ) ≠ 0 := fun h ↦ ht0 (Fin.ext h)
            omega
          simp only [ht0, ↓reduceIte, zero_add]
          by_cases htq : t ≤ q
          · simp only [htq, ↓reduceIte, htermPos t htpos]
          · simp [htq]
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single t0]
        · simp [i]
        · intro b _ hb; simp [hb]
        · simp
      · rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (t : Fin (trinomialChainLen n k i)) _ ↦ (t : ℕ)) ?_ ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_filter] at ht
          rw [Finset.mem_range]
          have hle : (t : ℕ) ≤ (q : ℕ) := ht.2
          dsimp [q] at hle
          omega
        · intro t₁ _ t₂ _ h
          exact Fin.ext h
        · intro t ht
          rw [Finset.mem_range] at ht
          have hlt : t < trinomialChainLen n k i := by
            have hq := q.2; dsimp [q] at hq; omega
          refine ⟨⟨t, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          change t ≤ (q : ℕ); dsimp [q]; omega
        · intro t ht
          rw [Finset.mem_filter] at ht
          have ht2 := t.2; unfold trinomialChainLen at ht2
          have hmul : (t : ℕ) * (n - k) ≤ n - 2 - i.1 :=
            le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self _ _)
          have hidx : (r : ℕ) % (n - k) + (t : ℕ) * (n - k) < n := by
            have hmod : (r : ℕ) % (n - k) < n - k := Nat.mod_lt _ (by omega)
            dsimp [i] at hmul
            omega
          rw [dite_eq_left hidx]
          rfl
    · have hnot : ∀ it ∈ (trinomialLadderItems hk1 hkn eC').map
          (fun it ↦ (⟨it.1, it.2.1, it.2.2.2⟩ :
            Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool))),
          ∀ t, it.2.1 t ≠ eC' r := by
        intro it hit t heq
        simp only [trinomialLadderItems, List.mem_map] at hit
        rcases hit with ⟨_, ⟨i, _, rfl⟩, rfl⟩
        have hval := congr_arg Fin.val (eC'.injective heq)
        dsimp [trinomialChainEmb] at hval
        have ht2 : (t : ℕ) < (n - 2 - i.1) / (n - k) + 1 := t.2
        have hmul : (t : ℕ) * (n - k) ≤ n - 2 - i.1 :=
          le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self _ _)
        omega
      rw [applyDisjointList_apply_not_mem _ y2 hnot, hy2_C' r,
        dite_eq_right (by omega), dite_eq_right hr]
      simp [reductionTransposeVec_trinomial hkn _ r, hr, bitEquiv_zero]
  · push Not at hmem
    rw [glue_of_not _ _ _ hmem]
    have hnot : ∀ it ∈ (trinomialLadderItems hk1 hkn eC').map
        (fun it ↦ (⟨it.1, it.2.1, it.2.2.2⟩ :
          Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool))),
        ∀ t, it.2.1 t ≠ w := by
      intro it hit t heq
      simp only [trinomialLadderItems, List.mem_map] at hit
      rcases hit with ⟨_, ⟨i, _, rfl⟩, rfl⟩
      exact hmem _ heq
    rw [applyDisjointList_apply_not_mem _ y2 hnot, hy2_other w hmem]

/-! ### Section 4.1 Full Logarithmic-Depth Trinomial Multiplier -/

/-- **Section 4.1 logarithmic-depth binary-field multiplier** (`{H, CNOT, CCZ}`) for any trinomial
`P(x) = x^n + x^k + 1` (`1 ≤ k < n`), using `logDepthQubits n ≤ 7 * 3 ^ Nat.clog 2 n` qubits,
depth `≤ 10 * Nat.clog 2 n + 7 = O(log₂ n)`, and exact CCZ count `3 ^ Nat.clog 2 n`. -/
def trinomialLogDepthMultiplier (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    LayeredCircuit (logDepthQubits n) :=
  let c := Nat.clog 2 n
  have hn : 0 < n := by omega
  let eC := multEmbC n (logPhaseAncillas c)
  let eC' := multEmbC' n (logPhaseAncillas c)
  let hdisj : ∀ i j, eC i ≠ eC' j := fun i j h ↦ by
    have hv := congr_arg Fin.val h
    simp only [eC, eC', val_multEmbC, val_multEmbC'] at hv
    omega
  let Qcirc := trinomialReductionCnotCircuit hk1 hkn eC eC' hdisj
  buildMultiplierFromPhase hn (logPhaseAncillas c) Qcirc (logDepthPhaseCircuit c)

theorem isHadamardCnotCcz_trinomialLogDepthMultiplier (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    (trinomialLogDepthMultiplier n k hk1 hkn).IsHadamardCnotCcz :=
  isHadamardCnotCcz_buildMultiplierFromPhase (by omega) _ _ _
    (isCnotOnly_trinomialReductionCnotCircuit hk1 hkn _ _ _)
    (isCnotCcz_logDepthPhaseCircuit _)

theorem cczCount_trinomialLogDepthMultiplier (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    (trinomialLogDepthMultiplier n k hk1 hkn).cczCount = 3 ^ Nat.clog 2 n := by
  unfold trinomialLogDepthMultiplier
  rw [cczCount_buildMultiplierFromPhase (by omega) _ _ _
    (isCnotOnly_trinomialReductionCnotCircuit hk1 hkn _ _ _), cczCount_logDepthPhaseCircuit]

theorem depth_trinomialLogDepthMultiplier_le (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    (trinomialLogDepthMultiplier n k hk1 hkn).depth ≤ 10 * Nat.clog 2 n + 7 := by
  unfold trinomialLogDepthMultiplier
  rw [depth_buildMultiplierFromPhase, depth_logDepthPhaseCircuit]
  have hQ := depth_trinomialReductionCnotCircuit_le hk1 hkn
    (multEmbC n (logPhaseAncillas (Nat.clog 2 n)))
    (multEmbC' n (logPhaseAncillas (Nat.clog 2 n)))
    (fun i j h ↦ by
      have hv := congr_arg Fin.val h
      simp only [val_multEmbC, val_multEmbC'] at hv; omega)
  omega

/-- Exact multiplication semantics of `trinomialLogDepthMultiplier`: computes
`|a, b, y, 0^{anc}⟩ ↦ |a, b, y ⊕ (a · b mod (x^n + x^k + 1)), 0^{anc}⟩` while restoring all
ancillary qubits to `0`. -/
theorem eval_trinomialLogDepthMultiplier_ket (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (a b y : Fin n → Bool) :
    (trinomialLogDepthMultiplier n k hk1 hkn).eval
        (ket (multInitState n (logPhaseAncillas (Nat.clog 2 n)) a b y)) =
      ket (multInitState n (logPhaseAncillas (Nat.clog 2 n)) a b
        (fun i ↦ y i ^^
          bitEquiv
            (vecMulMod n (trinomialPoly n k) (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b) i))) := by
  have hn : 0 < n := by omega
  unfold trinomialLogDepthMultiplier
  refine eval_buildMultiplierFromPhase_ket hn (logPhaseAncillas (Nat.clog 2 n))
    (trinomialPoly_monic hkn) (trinomialPoly_natDegree hkn) _ _ ?_
    (eval_logDepthPhaseCircuit_ket (Nat.clog 2 n)) a b y
  intro a' b' z
  have hzero : ∀ j : Fin n,
      multInitState n (logPhaseAncillas (Nat.clog 2 n)) a' b' z
        (multEmbC' n (logPhaseAncillas (Nat.clog 2 n)) j) = false :=
    fun j ↦ multInitState_embC' n (logPhaseAncillas (Nat.clog 2 n)) a' b' z j
  rw [eval_trinomialReductionCnotCircuit_ket hk1 hkn _ _ _ _ hzero]
  congr 1
  have hcomp : multInitState n (logPhaseAncillas (Nat.clog 2 n)) a' b' z ∘
      multEmbC n (logPhaseAncillas (Nat.clog 2 n)) = z := by
    funext i; exact multInitState_embC n (logPhaseAncillas (Nat.clog 2 n)) a' b' z i
  rw [hcomp, glue_multEmbC'_initState]

/-- `{H, CNOT, Toffoli}` variant of `trinomialLogDepthMultiplier`, achieving exact Toffoli count
`3 ^ Nat.clog 2 n` and depth `≤ 30 * Nat.clog 2 n + 21 = O(log₂ n)`. -/
def trinomialLogDepthMultiplierToffoli (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    LayeredCircuit (logDepthQubits n) :=
  (trinomialLogDepthMultiplier n k hk1 hkn).cczToToffoli

theorem isHadamardCnotToffoli_trinomialLogDepthMultiplierToffoli
    (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    (trinomialLogDepthMultiplierToffoli n k hk1 hkn).IsHadamardCnotToffoli :=
  LayeredCircuit.isHadamardCnotToffoli_cczToToffoli _

theorem toffoliCount_trinomialLogDepthMultiplierToffoli (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    (trinomialLogDepthMultiplierToffoli n k hk1 hkn).toffoliCount = 3 ^ Nat.clog 2 n := by
  unfold trinomialLogDepthMultiplierToffoli
  rw [LayeredCircuit.toffoliCount_cczToToffoli _
    (LayeredCircuit.toffoliCount_eq_zero_of_isHadamardCnotCcz
      (isHadamardCnotCcz_trinomialLogDepthMultiplier n k hk1 hkn)),
    cczCount_trinomialLogDepthMultiplier]

theorem depth_trinomialLogDepthMultiplierToffoli_le (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    (trinomialLogDepthMultiplierToffoli n k hk1 hkn).depth ≤ 30 * Nat.clog 2 n + 21 := by
  have h1 := LayeredCircuit.depth_cczToToffoli_le (trinomialLogDepthMultiplier n k hk1 hkn)
  have h2 := depth_trinomialLogDepthMultiplier_le n k hk1 hkn
  unfold trinomialLogDepthMultiplierToffoli
  omega

theorem eval_trinomialLogDepthMultiplierToffoli_ket (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (a b y : Fin n → Bool) :
    (trinomialLogDepthMultiplierToffoli n k hk1 hkn).eval
        (ket (multInitState n (logPhaseAncillas (Nat.clog 2 n)) a b y)) =
      ket (multInitState n (logPhaseAncillas (Nat.clog 2 n)) a b
        (fun i ↦ y i ^^
          bitEquiv (vecMulMod n (trinomialPoly n k)
            (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b) i))) := by
  unfold trinomialLogDepthMultiplierToffoli
  rw [LayeredCircuit.eval_cczToToffoli]
  exact eval_trinomialLogDepthMultiplier_ket n k hk1 hkn a b y

/-! ### Table 1 Asymptotic Bounds for Section 4.1 -/

/-- Table 1 (Section 4.1): for any trinomial family `k(n)` with `1 ≤ k(n) < n`, the circuit depth
of `trinomialLogDepthMultiplier n (k n)` is `O(log₂ n)`. -/
theorem isBigO_trinomialLogDepth_depth (kf : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, 1 ≤ kf n ∧ kf n < n) :
    (fun n : ℕ ↦
      if h : 1 ≤ kf n ∧ kf n < n then ((trinomialLogDepthMultiplier n (kf n) h.1 h.2).depth : ℝ)
      else 0) =O[atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨27, ?_⟩
  filter_upwards [hk, eventually_ge_atTop 2] with n hkn hn2
  rw [dite_eq_left hkn]
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_cast
  have hclog : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := clog_two_le_logb_add_one (by omega)
  have hd : ((trinomialLogDepthMultiplier n (kf n) hkn.1 hkn.2).depth : ℝ) ≤
      10 * (Nat.clog 2 n : ℝ) + 7 := by
    exact_mod_cast depth_trinomialLogDepthMultiplier_le n (kf n) hkn.1 hkn.2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  linarith

/-- Table 1 (Section 4.1): space-time cost `qubits × depth = O(n^{log₂ 3} log₂ n)`. -/
theorem isBigO_trinomialLogDepth_spacetime (kf : ℕ → ℕ)
    (hk : ∀ᶠ n in atTop, 1 ≤ kf n ∧ kf n < n) :
    (fun n : ℕ ↦
      (logDepthQubits n : ℝ) *
        if h : 1 ≤ kf n ∧ kf n < n then ((trinomialLogDepthMultiplier n (kf n) h.1 h.2).depth : ℝ)
        else 0) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ Real.logb 2 3 * Real.logb 2 (n : ℝ)) :=
  isBigO_logDepth_qubits.mul (isBigO_trinomialLogDepth_depth kf hk)

/-! ### Worked Examples: `x^9 + x^7 + 1` (`main.tex:519-533`) and `GF(2^4)` Witness -/

/-- Exact verification of the `9 × 8` reduction matrix `Q` for `P(x) = x^9 + x^7 + 1` printed in
Section 4.1 (`main.tex:519-533`). -/
theorem reductionMat_trinomial_9_7 :
    reductionMat 9 (trinomialPoly 9 7) =
      !![1, 0, 1, 0, 1, 0, 1, 0;
         0, 1, 0, 1, 0, 1, 0, 1;
         0, 0, 1, 0, 1, 0, 1, 0;
         0, 0, 0, 1, 0, 1, 0, 1;
         0, 0, 0, 0, 1, 0, 1, 0;
         0, 0, 0, 0, 0, 1, 0, 1;
         0, 0, 0, 0, 0, 0, 1, 0;
         1, 0, 1, 0, 1, 0, 1, 1;
         0, 1, 0, 1, 0, 1, 0, 1] := by
  ext r j
  rw [reductionMat_eq_coeff (trinomialPoly_monic (by omega : 7 < 9))
      (trinomialPoly_natDegree (by omega : 7 < 9)),
    trinomialPoly_modByMonic_closed (by omega : 7 < 9) (by omega)]
  fin_cases r <;> fin_cases j <;>
    simp [Finset.sum_range_succ, coeff_X_pow, coeff_X, coeff_one]

/-- Irreducibility of `trinomialPoly 4 1 = x^4 + x + 1` over `GF(2)`. -/
theorem irreducible_trinomial_4_1 : Irreducible (trinomialPoly 4 1) := by
  have hp : trinomialPoly 4 1 = X ^ 4 + X + 1 := by unfold trinomialPoly; simp
  have hdegP : (trinomialPoly 4 1).natDegree = 4 := trinomialPoly_natDegree (by omega)
  have hneP : trinomialPoly 4 1 ≠ 0 := (trinomialPoly_monic (by omega)).ne_zero
  have heval0 : (trinomialPoly 4 1).eval 0 = 1 := by rw [hp]; simp
  have heval1 : (trinomialPoly 4 1).eval 1 = 1 := by
    rw [hp]; simp only [eval_add, eval_pow, eval_X, eval_one]; decide
  have hnotunit : ¬ IsUnit (trinomialPoly 4 1) := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨hnotunit, fun a b hab ↦ ?_⟩
  by_contra h
  push Not at h
  have ha0 : a ≠ 0 := fun h0 ↦ hneP (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 ↦ hneP (by rw [hab, h0, mul_zero])
  have hda : 1 ≤ a.natDegree := by
    by_contra hlt
    have hd0 : a.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at ha0 h
    have hc0 : a.coeff 0 ≠ 0 := fun hz ↦ ha0 (by simp [hz])
    exact h.1 (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hdb : 1 ≤ b.natDegree := by
    by_contra hlt
    have hd0 : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hb0 h
    have hc0 : b.coeff 0 ≠ 0 := fun hz ↦ hb0 (by simp [hz])
    exact h.2 (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hsum : a.natDegree + b.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdegP]
  have hex : ∃ q : Polynomial (ZMod 2), q ∣ trinomialPoly 4 1 ∧
      1 ≤ q.natDegree ∧ q.natDegree ≤ 2 := by
    by_cases hle : a.natDegree ≤ 2
    · exact ⟨a, ⟨b, hab⟩, hda, hle⟩
    · exact ⟨b, ⟨a, by rw [hab, mul_comm]⟩, hdb, by omega⟩
  rcases hex with ⟨q, ⟨r, hqr⟩, hq1, hq2⟩
  have hq0 : q ≠ 0 := fun hz ↦ hneP (by rw [hqr, hz, zero_mul])
  have hqlead : q.leadingCoeff = 1 := by
    have hne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) q.leadingCoeff with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hqe0 : q.eval 0 = 1 := by
    have hmul : q.eval 0 * r.eval 0 = 1 := by rw [← Polynomial.eval_mul, ← hqr, heval0]
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (q.eval 0) with h0 | h1
    · rw [h0, zero_mul] at hmul; exact absurd hmul (by decide)
    · exact h1
  have hqe1 : q.eval 1 = 1 := by
    have hmul : q.eval 1 * r.eval 1 = 1 := by rw [← Polynomial.eval_mul, ← hqr, heval1]
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (q.eval 1) with h0 | h1
    · rw [h0, zero_mul] at hmul; exact absurd hmul (by decide)
    · exact h1
  have hq_exp : q = ∑ i ∈ Finset.range (q.natDegree + 1), C (q.coeff i) * X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow q
  have hcoeff0 : q.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, hqe0]
  have hdeg_cases : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hdeg_cases with hd1 | hd2
  · have hq1_eq : q = X + 1 := by
      conv_lhs => rw [hq_exp, hd1, Finset.sum_range_succ, Finset.sum_range_one]
      have hl : q.coeff 1 = 1 := by simpa [Polynomial.leadingCoeff, hd1] using hqlead
      simp only [pow_zero, mul_one, pow_one, hcoeff0, hl, map_one, one_mul]
      ring
    rw [hq1_eq] at hqe1
    simp only [eval_add, eval_X, eval_one] at hqe1
    exact absurd hqe1 (by decide)
  · have hl : q.coeff 2 = 1 := by simpa [Polynomial.leadingCoeff, hd2] using hqlead
    have hq2_eq : q = X ^ 2 + C (q.coeff 1) * X + 1 := by
      conv_lhs =>
        rw [hq_exp, hd2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, mul_one, pow_one, hcoeff0, hl, map_one, one_mul]
      ring
    have hc1 : q.coeff 1 = 1 := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (q.coeff 1) with h0 | h1
      · rw [hq2_eq, h0] at hqe1
        simp only [map_zero, zero_mul, add_zero, eval_add, eval_pow, eval_X, eval_one] at hqe1
        exact absurd hqe1 (by decide)
      · exact h1
    have hq_eq : q = trinomialPoly 2 1 := by
      rw [hq2_eq, hc1]; unfold trinomialPoly; simp
    have hmod0 : trinomialPoly 4 1 %ₘ trinomialPoly 2 1 = 0 := by
      rw [← hq_eq, hqr]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (hq_eq ▸ trinomialPoly_monic (by omega))).mpr
        (dvd_mul_right _ _)
    have hdiv : trinomialPoly 4 1 = 1 + trinomialPoly 2 1 * (X ^ 2 + X) := by
      rw [hp]; unfold trinomialPoly
      calc (X ^ 4 + X + 1 : Polynomial (ZMod 2)) =
            1 + (X ^ 4 + (X ^ 3 + X ^ 3) + (X ^ 2 + X ^ 2) + X) := by
              rw [poly_zmod2_add_self, poly_zmod2_add_self]; ring
        _ = 1 + (X ^ 2 + X ^ 1 + 1) * (X ^ 2 + X) := by ring
    have hm2 := trinomialPoly_monic (n := 2) (k := 1) (by omega)
    have hrem : trinomialPoly 4 1 %ₘ trinomialPoly 2 1 = 1 := by
      have hz : (trinomialPoly 2 1 * (X ^ 2 + X)) %ₘ trinomialPoly 2 1 = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hm2).mpr (dvd_mul_right _ _)
      rw [hdiv, Polynomial.add_modByMonic, hz, add_zero,
        Polynomial.modByMonic_eq_self_iff hm2,
        Polynomial.degree_eq_natDegree hm2.ne_zero, trinomialPoly_natDegree (by omega), degree_one]
      exact WithBot.coe_lt_coe.mpr (by omega)
    rw [hrem] at hmod0
    exact one_ne_zero hmod0

/-- Joint non-degenerate `GF(2^4)` witness for Section 4.1 on the irreducible trinomial
`P(x) = x^4 + x + 1 = trinomialPoly 4 1` (`48` qubits, `9` CCZ/Toffoli gates, depth `≤ 27`). -/
theorem gf4_trinomial_witness :
    Irreducible (trinomialPoly 4 1) ∧
    logDepthQubits 4 = 48 ∧
    (trinomialLogDepthMultiplier 4 1 (by omega) (by omega)).cczCount = 9 ∧
    (trinomialLogDepthMultiplier 4 1 (by omega) (by omega)).depth ≤ 27 ∧
    (trinomialLogDepthMultiplier 4 1 (by omega) (by omega)).eval
      (ket (multInitState 4 (logPhaseAncillas (Nat.clog 2 4))
        ![false, true, false, false] ![false, false, false, true]
        ![false, false, false, false])) =
      ket (multInitState 4 (logPhaseAncillas (Nat.clog 2 4))
        ![false, true, false, false] ![false, false, false, true]
        ![true, true, false, false]) := by
  refine ⟨irreducible_trinomial_4_1, by rw [logDepthQubits_eq]; decide,
    by rw [cczCount_trinomialLogDepthMultiplier]; decide,
    le_trans (depth_trinomialLogDepthMultiplier_le 4 1 (by omega) (by omega)) (by decide), ?_⟩
  rw [eval_trinomialLogDepthMultiplier_ket]
  congr 1; congr 1
  funext i
  have hmul : vecMulMod 4 (trinomialPoly 4 1) (bitEquiv.symm ∘ ![false, true, false, false])
      (bitEquiv.symm ∘ ![false, false, false, true]) = ![1, 1, 0, 0] := by
    have ha : vecToPoly (bitEquiv.symm ∘ ![false, true, false, false]) = X := by
      ext m; rw [vecToPoly_coeff]
      by_cases hm : m < 4
      · rw [dite_eq_left hm]
        have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;>
          simp [coeff_X, bitEquiv_symm_false, bitEquiv_symm_true]
      · rw [dite_eq_right hm, coeff_X, ite_eq_right (by omega)]
    have hb : vecToPoly (bitEquiv.symm ∘ ![false, false, false, true]) = X ^ 3 := by
      ext m; rw [vecToPoly_coeff]
      by_cases hm : m < 4
      · rw [dite_eq_left hm]
        have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;>
          simp [coeff_X_pow, bitEquiv_symm_false, bitEquiv_symm_true]
      · rw [dite_eq_right hm, coeff_X_pow, ite_eq_right (by omega)]
    rw [vecMulMod_eq_vecD_add_reductionMat_mulVec_vecE (trinomialPoly_monic (by omega))
      (trinomialPoly_natDegree (by omega))]
    funext r
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, vecD_apply, vecE_apply, ha, hb]
    have hprod : (X : (ZMod 2)[X]) * X ^ 3 = X ^ 4 := by ring
    rw [hprod, coeff_X_pow, ite_eq_right (by omega : (r : ℕ) ≠ 4), zero_add]
    rw [Finset.sum_eq_single (0 : Fin 3)]
    · simp only [Fin.val_zero, add_zero, coeff_X_pow, ↓reduceIte, mul_one]
      rw [reductionMat_eq_coeff (trinomialPoly_monic (by omega : 1 < 4))
          (trinomialPoly_natDegree (by omega : 1 < 4)),
        Fin.val_zero, trinomialPoly_modByMonic_base (by omega : 1 < 4) (by omega : 0 < 4 - 1)]
      fin_cases r <;> simp [coeff_X, coeff_one]
    · intro j _ hj
      have hne : 4 + (j : ℕ) ≠ 4 := fun h ↦ hj (Fin.ext (by simp; omega))
      simp only [coeff_X_pow, ite_eq_right hne, mul_zero]
    · simp
  rw [hmul]
  fin_cases i <;> simp [bitEquiv_zero, bitEquiv_one]

end

end Papers.arxiv_2501_16136
