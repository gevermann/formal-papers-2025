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

public import Papers.arxiv_2501_16136.Trinomial

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic-Depth Multiplication for Equally Spaced Polynomials (Section 4.2)

This module formalizes Section 4.2 of Vivien Vandaele, *"Quantum binary field multiplication with
subquadratic Toffoli gate count and low space-time cost"* (`arXiv:2501.16136`):

* Closed form for the reduction matrix `Q` of any equally spaced polynomial (ESP)
  `P(x) = ∑_{i=0}^n x^{ik}` of degree `n * k` (`1 ≤ n`, `1 ≤ k`) over `GF(2)`
  (Equations `main.tex:543`–`562`).
* Pure-CNOT logarithmic-depth reduction circuit `equallySpacedReductionCnotCircuit` realizing
  `|c, 0^{nk}⟩ ↦ |c, (Qᵀ c, 0)⟩` in depth `≤ 4 * Nat.clog 2 n + 3 ≤ 4 * Nat.clog 2 (n * k) + 3`
  via `k` parallel `prefixSumLadder` instances followed by `k` parallel `adjacentXorLadder`
  instances (matching the `2k` ladders of `main.tex:586`).
* Full logarithmic-depth multipliers `equallySpacedLogDepthMultiplier` (`{H, CNOT, CCZ}`) and
  `equallySpacedLogDepthMultiplierToffoli` (`{H, CNOT, Toffoli}`) on
  `logDepthQubits (n * k) = 4 * (n * k) + 4 * 3 ^ Nat.clog 2 (n * k) - 2 ^ Nat.clog 2 (n * k)`
  qubits (`≤ 7 * 3 ^ Nat.clog 2 (n * k) = O((nk)^{log₂ 3})`) with depth
  `≤ 14 * Nat.clog 2 (n * k) + 9 = O(log₂(nk))`, Toffoli/CCZ count `3 ^ Nat.clog 2 (n * k)`, and
  space-time cost `O((nk)^{log₂ 3} log₂(nk))`.
* Exact verification of the `8 × 7` reduction matrix for `n = 4, k = 2` (`main.tex:567-581`)
  together with a witness that `x^8 + x^6 + x^4 + x^2 + 1 = (x^4 + x^3 + x^2 + x + 1)^2` is
  reducible over `GF(2)` (`not_irreducible_esp_4_2`), plus a genuine irreducible ESP field witness
  `equallySpacedPoly 2 3 = x^6 + x^3 + 1` over `GF(2^6)` (`irreducible_esp_2_3`,
  `gf64_esp_witness`).

## Main definitions

* `equallySpacedPoly`: equally spaced polynomial `∑_{i=0}^n X^{ik}` over `ZMod 2`.
* `equallySpacedReductionCnotCircuit`: pure-CNOT circuit of depth `≤ 4 * Nat.clog 2 n + 3`
  computing `reductionTransposeVec (n * k) (equallySpacedPoly n k)`.
* `equallySpacedLogDepthMultiplier`, `equallySpacedLogDepthMultiplierToffoli`: Section 4.2
  logarithmic-depth multipliers.

## Main results

* `equallySpacedPoly_modByMonic_lt`, `equallySpacedPoly_modByMonic_ge`,
  `reductionTransposeVec_equallySpaced`: exact reduction matrix and transpose action.
* `eval_equallySpacedLogDepthMultiplier_ket`, `depth_equallySpacedLogDepthMultiplier_le`,
  `cczCount_equallySpacedLogDepthMultiplier`: exact semantics and finite-`n` complexity bounds.
* `isBigO_equallySpacedLogDepth_depth`, `isBigO_equallySpacedLogDepth_qubits`,
  `isBigO_equallySpacedLogDepth_spacetime`: Table 1 `Asymptotics.IsBigO` bounds.
* `reductionMat_esp_4_2`, `esp_4_2_eq_sq`, `not_irreducible_esp_4_2`, `irreducible_esp_2_3`,
  `gf64_esp_witness`: paper example and irreducibility witnesses.

## References

* V. Vandaele, *Quantum binary field multiplication with subquadratic Toffoli gate count and low
  space-time cost*, `arXiv:2501.16136`, Section 4.2 and Table 1.
-/

namespace Papers.arxiv_2501_16136

open Cslib.Quantum Cslib.BitString Matrix Polynomial Finset Filter Asymptotics

public section

/-! ### Section 4.2 Equally Spaced Polynomial Algebra -/

/-- Equally spaced polynomial `P(x) = ∑_{i=0}^n x^{i k}` of degree `n * k` over `ZMod 2`
(`main.tex:543`). -/
noncomputable def equallySpacedPoly (n k : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (n + 1), X ^ (i * k)

private theorem esp_poly_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext m
  simp only [coeff_add, coeff_zero]
  exact zmod2_add_self _

private theorem esp_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff (ZMod 2) k) f s

private theorem degree_sum_X_pow_lt {n k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range n, (X ^ (i * k) : Polynomial (ZMod 2))).degree <
      ((n * k : ℕ) : WithBot ℕ) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, degree_zero, zero_mul]
    exact WithBot.bot_lt_coe 0
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_lt_of_le ih (WithBot.coe_le_coe.mpr (Nat.mul_le_mul_right k (Nat.le_succ m)))
    · rw [degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by nlinarith)

theorem equallySpacedPoly_monic {n k : ℕ} (hk : 1 ≤ k) : (equallySpacedPoly n k).Monic := by
  unfold equallySpacedPoly
  rw [Finset.sum_range_succ]
  apply (monic_X_pow (n * k)).add_of_right
  simpa [degree_X_pow] using degree_sum_X_pow_lt (n := n) hk

theorem equallySpacedPoly_natDegree {n k : ℕ} (hk : 1 ≤ k) :
    (equallySpacedPoly n k).natDegree = n * k := by
  unfold equallySpacedPoly
  rw [Finset.sum_range_succ, natDegree_add_eq_right_of_degree_lt]
  · simp
  · simpa [degree_X_pow] using degree_sum_X_pow_lt (n := n) hk

/-- Characteristic-2 telescoping identity: `(X^k + 1) * ∑_{i=0}^n X^{ik} = X^{(n+1)k} + 1`. -/
theorem equallySpacedPoly_mul_X_pow_add_one (n k : ℕ) :
    (X ^ k + 1) * equallySpacedPoly n k = X ^ ((n + 1) * k) + 1 := by
  unfold equallySpacedPoly
  rw [add_mul, one_mul, Finset.mul_sum]
  have hpow : ∀ i : ℕ, (X ^ k : Polynomial (ZMod 2)) * X ^ (i * k) = X ^ ((i + 1) * k) := by
    intro i; rw [← pow_add, show k + i * k = (i + 1) * k by ring]
  simp_rw [hpow]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [zero_mul, pow_zero]
  set S := ∑ i ∈ Finset.range n, (X ^ ((i + 1) * k) : Polynomial (ZMod 2))
  calc
    (S + X ^ ((n + 1) * k)) + (S + 1) = (S + S) + (X ^ ((n + 1) * k) + 1) := by ring
    _ = X ^ ((n + 1) * k) + 1 := by rw [esp_poly_add_self, zero_add]

private theorem esp_reductionMat_eq_coeff {n : ℕ} {P : (ZMod 2)[X]} (hPm : P.Monic)
    (hPd : P.natDegree = n) (r : Fin n) (j : Fin (n - 1)) :
    reductionMat n P r j = (X ^ (n + (j : ℕ)) %ₘ P).coeff r := by
  have h := congr_arg (fun p ↦ p.coeff r.1) (reductionMat_spec hPm hPd j)
  rw [vecToPoly_coeff, dite_eq_left r.2] at h
  exact h

/-- First `k` columns (`main.tex:549`): for `0 ≤ j < k`,
`X^{nk + j} %ₘ P = ∑_{i=0}^{n-1} X^{ik + j}`. -/
theorem equallySpacedPoly_modByMonic_lt {n k j : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    (X ^ (n * k + j) : Polynomial (ZMod 2)) %ₘ equallySpacedPoly n k =
      ∑ i ∈ Finset.range n, X ^ (i * k + j) := by
  have hm := equallySpacedPoly_monic (n := n) hk
  have hdecomp : (X ^ (n * k + j) : Polynomial (ZMod 2)) =
      (∑ i ∈ Finset.range n, X ^ (i * k + j)) + equallySpacedPoly n k * X ^ j := by
    unfold equallySpacedPoly
    rw [Finset.sum_range_succ, add_mul, Finset.sum_mul]
    simp_rw [← pow_add]
    set S := ∑ i ∈ Finset.range n, (X ^ (i * k + j) : Polynomial (ZMod 2))
    calc
      (X ^ (n * k + j) : Polynomial (ZMod 2)) = (S + S) + X ^ (n * k + j) := by
        rw [esp_poly_add_self, zero_add]
      _ = S + (S + X ^ (n * k + j)) := by ring
  have hzero : (equallySpacedPoly n k * X ^ j) %ₘ equallySpacedPoly n k = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_right _ _)
  rw [hdecomp, Polynomial.add_modByMonic, hzero, add_zero,
    Polynomial.modByMonic_eq_self_iff hm,
    Polynomial.degree_eq_natDegree hm.ne_zero, equallySpacedPoly_natDegree hk]
  have hdeg : ∀ m ≤ n,
      (∑ i ∈ Finset.range m, (X ^ (i * k + j) : Polynomial (ZMod 2))).degree <
        ((n * k : ℕ) : WithBot ℕ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, degree_zero]
      exact WithBot.bot_lt_coe _
    | succ t iht =>
      intro ht
      rw [Finset.sum_range_succ]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt (iht (by omega)) ?_)
      rw [degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by nlinarith)
  exact hdeg n le_rfl

/-- Remaining `(n - 1) * k - 1` columns (`main.tex:555-560`): for `k ≤ j < n * k`,
`X^{nk + j} %ₘ P = X^{j - k}`. -/
theorem equallySpacedPoly_modByMonic_ge {n k j : ℕ} (hk : 1 ≤ k) (hlo : k ≤ j) (hhi : j < n * k) :
    (X ^ (n * k + j) : Polynomial (ZMod 2)) %ₘ equallySpacedPoly n k = X ^ (j - k) := by
  have hm := equallySpacedPoly_monic (n := n) hk
  have hdecomp : (X ^ (n * k + j) : Polynomial (ZMod 2)) =
      X ^ (j - k) + equallySpacedPoly n k * ((X ^ k + 1) * X ^ (j - k)) := by
    have hmul : equallySpacedPoly n k * ((X ^ k + 1) * X ^ (j - k)) =
        ((X ^ k + 1) * equallySpacedPoly n k) * X ^ (j - k) := by ring
    rw [hmul, equallySpacedPoly_mul_X_pow_add_one, add_mul, one_mul, ← pow_add,
      show (n + 1) * k + (j - k) = n * k + j by rw [Nat.add_mul, one_mul]; omega]
    calc
      (X ^ (n * k + j) : Polynomial (ZMod 2)) =
          X ^ (n * k + j) + (X ^ (j - k) + X ^ (j - k)) := by rw [esp_poly_add_self, add_zero]
      _ = X ^ (j - k) + (X ^ (n * k + j) + X ^ (j - k)) := by ring
  have hzero :
      (equallySpacedPoly n k * ((X ^ k + 1) * X ^ (j - k))) %ₘ equallySpacedPoly n k = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr (dvd_mul_right _ _)
  rw [hdecomp, Polynomial.add_modByMonic, hzero, add_zero,
    Polynomial.modByMonic_eq_self_iff hm,
    Polynomial.degree_eq_natDegree hm.ne_zero, equallySpacedPoly_natDegree hk, degree_X_pow]
  exact_mod_cast (show j - k < n * k by omega)

/-- Exact transpose action of the reduction matrix for `equallySpacedPoly n k` (`1 ≤ n`, `1 ≤ k`):
for `j < n * k - 1`, `(Qᵀ c)_j = ∑_{i=0}^{n-1} c_{i*k + j}` when `j < k` and `c_{j - k}` when
`k ≤ j`; for `j = n * k - 1`, `(Qᵀ c)_j = 0`. -/
theorem reductionTransposeVec_equallySpaced {n k : ℕ} (hk : 1 ≤ k)
    (c : Fin (n * k) → ZMod 2) (j : Fin (n * k)) :
    reductionTransposeVec (n * k) (equallySpacedPoly n k) c j =
      if (j : ℕ) < n * k - 1 then
        if (j : ℕ) < k then
          ∑ i ∈ Finset.range n,
            if hidx : i * k + (j : ℕ) < n * k then c ⟨i * k + (j : ℕ), hidx⟩ else 0
        else
          c ⟨(j : ℕ) - k, by omega⟩
      else 0 := by
  rw [reductionTransposeVec_eq_mulVec, Matrix.mulVec, dotProduct]
  by_cases hj : (j : ℕ) < n * k - 1
  · rw [ite_eq_left hj]
    by_cases hjk : (j : ℕ) < k
    · rw [ite_eq_left hjk]
      have hcoeff : ∀ r : Fin (n * k),
          reductionTransposeMat (n * k) (equallySpacedPoly n k) j r =
            ∑ i ∈ Finset.range n, if (r : ℕ) = i * k + (j : ℕ) then (1 : ZMod 2) else 0 := by
        intro r
        rw [reductionTransposeMat_apply_lt (equallySpacedPoly n k) j r hj,
          esp_reductionMat_eq_coeff (equallySpacedPoly_monic hk) (equallySpacedPoly_natDegree hk),
          equallySpacedPoly_modByMonic_lt hk hjk, esp_coeff_finset_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [coeff_X_pow]
      simp_rw [hcoeff, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hidx : i * k + (j : ℕ) < n * k := by nlinarith
      rw [dite_eq_left hidx, Finset.sum_eq_single ⟨i * k + (j : ℕ), hidx⟩]
      · simp
      · intro r _ hr
        have hne : (r : ℕ) ≠ i * k + (j : ℕ) := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · simp
    · rw [ite_eq_right hjk]
      have hcoeff : ∀ r : Fin (n * k),
          reductionTransposeMat (n * k) (equallySpacedPoly n k) j r =
            if (r : ℕ) = (j : ℕ) - k then (1 : ZMod 2) else 0 := by
        intro r
        rw [reductionTransposeMat_apply_lt (equallySpacedPoly n k) j r hj,
          esp_reductionMat_eq_coeff (equallySpacedPoly_monic hk) (equallySpacedPoly_natDegree hk),
          equallySpacedPoly_modByMonic_ge hk (by omega) j.2]
        simp [coeff_X_pow]
      simp_rw [hcoeff]
      rw [Finset.sum_eq_single ⟨(j : ℕ) - k, by omega⟩]
      · simp
      · intro r _ hr
        have hne : (r : ℕ) ≠ (j : ℕ) - k := fun h ↦ hr (Fin.ext h)
        simp [hne]
      · simp
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [reductionTransposeMat_apply_ge (equallySpacedPoly n k) j r hj, zero_mul]

/-! ### Section 4.2 Pure-CNOT Logarithmic-Depth Reduction Circuit -/

private def espFullChainEmb {n k W : ℕ} (eC' : Fin (n * k) ↪ Fin W) (r : Fin k) :
    Fin n ↪ Fin W :=
  ⟨fun t ↦ eC' ⟨(n - 1 - t.1) * k + r.1, by
    have h1 : n - 1 - t.1 ≤ n - 1 := Nat.sub_le _ _
    have h2 : (n - 1 - t.1) * k ≤ (n - 1) * k := Nat.mul_le_mul_right k h1
    have h3 : (n - 1) * k + k = n * k := by
      have hn : 1 ≤ n := by omega
      calc (n - 1) * k + k = (n - 1 + 1) * k := by ring
        _ = n * k := by rw [Nat.sub_add_cancel hn]
    omega⟩,
   fun t₁ t₂ h ↦ Fin.ext (by
     have hv := congr_arg Fin.val (eC'.injective h)
     dsimp at hv
     have hk : 0 < k := by omega
     have hsub : n - 1 - t₁.1 = n - 1 - t₂.1 := by nlinarith
     omega)⟩

private def espTailChainEmb {n k W : ℕ} (eC' : Fin (n * k) ↪ Fin W) (r : Fin k) :
    Fin (n - 1) ↪ Fin W :=
  ⟨fun t ↦ espFullChainEmb eC' r ⟨t.1, by omega⟩,
   fun t₁ t₂ h ↦ Fin.ext (by
     have := congr_arg Fin.val ((espFullChainEmb eC' r).injective h)
     dsimp at this; exact this)⟩

private def espFullItems {n k W : ℕ} (eC' : Fin (n * k) ↪ Fin W) :
    List (Σ m : ℕ, (Fin m ↪ Fin W) × LayeredCircuit m × ((Fin m → Bool) → Fin m → Bool)) :=
  (List.finRange k).map fun r ↦
    ⟨n, espFullChainEmb eC' r, prefixSumLadder n, prefixSumVec⟩

private def espTailItems {n k W : ℕ} (eC' : Fin (n * k) ↪ Fin W) :
    List (Σ m : ℕ, (Fin m ↪ Fin W) × LayeredCircuit m × ((Fin m → Bool) → Fin m → Bool)) :=
  (List.finRange k).map fun r ↦
    ⟨n - 1, espTailChainEmb eC' r, adjacentXorLadder (n - 1), adjacentXorVec⟩

private theorem espFullItems_disjoint {n k W : ℕ} (eC' : Fin (n * k) ↪ Fin W) :
    (espFullItems eC').Pairwise (fun a b ↦ ∀ t₁ t₂, a.2.1 t₁ ≠ b.2.1 t₂) := by
  unfold espFullItems
  rw [List.pairwise_map]
  refine (List.nodup_finRange k).imp ?_
  intro r₁ r₂ hne t₁ t₂ heq
  have hv := congr_arg Fin.val (eC'.injective heq)
  dsimp [espFullChainEmb] at hv
  have hm1 : ((n - 1 - t₁.1) * k + r₁.1) % k = r₁.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r₁.2]
  have hm2 : ((n - 1 - t₂.1) * k + r₂.1) % k = r₂.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r₂.2]
  have hm := congr_arg (· % k) hv
  rw [hm1, hm2] at hm
  exact hne (Fin.ext hm)

private theorem espTailItems_disjoint {n k W : ℕ} (eC' : Fin (n * k) ↪ Fin W) :
    (espTailItems eC').Pairwise (fun a b ↦ ∀ t₁ t₂, a.2.1 t₁ ≠ b.2.1 t₂) := by
  unfold espTailItems
  rw [List.pairwise_map]
  refine (List.nodup_finRange k).imp ?_
  intro r₁ r₂ hne t₁ t₂ heq
  have hv := congr_arg Fin.val (eC'.injective heq)
  dsimp [espTailChainEmb, espFullChainEmb] at hv
  have hm1 : ((n - 1 - t₁.1) * k + r₁.1) % k = r₁.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r₁.2]
  have hm2 : ((n - 1 - t₂.1) * k + r₂.1) % k = r₂.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r₂.2]
  have hm := congr_arg (· % k) hv
  rw [hm1, hm2] at hm
  exact hne (Fin.ext hm)

/-- **Section 4.2 logarithmic-depth pure-CNOT reduction circuit** for an equally spaced polynomial
`P(x) = ∑_{i=0}^n x^{ik}` (`1 ≤ n`, `1 ≤ k`): implements `|c, 0^{nk}⟩ ↦ |c, (Qᵀ c, 0)⟩` in depth
`≤ 4 * Nat.clog 2 n + 3 ≤ 4 * Nat.clog 2 (n * k) + 3` using `k` parallel `prefixSumLadder n`
instances and `k` parallel `adjacentXorLadder (n - 1)` instances (`2k` ladders, `main.tex:586`). -/
def equallySpacedReductionCnotCircuit {n k W : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (eC eC' : Fin (n * k) ↪ Fin W) (hdisj : ∀ i j, eC i ≠ eC' j) : LayeredCircuit W :=
  if h2 : 2 ≤ n then
    let stage1 := LayeredCircuit.ofLayer (regCnotLayer eC eC' hdisj)
    let full := espFullItems eC'
    have hpwFull : (full.map fun it ↦ it.2.2.1.mapWires it.2.1).Pairwise
        (fun C₁ C₂ ↦ Disjoint C₁.wires C₂.wires) := by
      rw [List.pairwise_map]
      exact (espFullItems_disjoint eC').imp fun h ↦ disjoint_wires_mapWires _ _ _ _ h
    let stage2 := LayeredCircuit.parallelList (full.map fun it ↦ it.2.2.1.mapWires it.2.1) hpwFull
    let tail := espTailItems eC'
    have hpwTail : (tail.map fun it ↦ it.2.2.1.mapWires it.2.1).Pairwise
        (fun C₁ C₂ ↦ Disjoint C₁.wires C₂.wires) := by
      rw [List.pairwise_map]
      exact (espTailItems_disjoint eC').imp fun h ↦ disjoint_wires_mapWires _ _ _ _ h
    let stage3 := LayeredCircuit.parallelList (tail.map fun it ↦ it.2.2.1.mapWires it.2.1) hpwTail
    have hklt : k ≤ n * k := Nat.le_mul_of_pos_left k hn
    let eCClr : Fin (n * k - k) ↪ Fin W :=
      ⟨fun u ↦ eC ⟨k + u, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congr_arg Fin.val (eC.injective h); dsimp at this; omega)⟩
    let eC'Clr : Fin (n * k - k) ↪ Fin W :=
      ⟨fun u ↦ eC' ⟨k + u, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congr_arg Fin.val (eC'.injective h); dsimp at this; omega)⟩
    let stage4 := LayeredCircuit.ofLayer (regCnotLayer eCClr eC'Clr (fun _ _ ↦ hdisj _ _))
    let eCShift : Fin (n * k - 1 - k) ↪ Fin W :=
      ⟨fun u ↦ eC ⟨u, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congr_arg Fin.val (eC.injective h); dsimp at this; exact this)⟩
    let eC'Shift : Fin (n * k - 1 - k) ↪ Fin W :=
      ⟨fun u ↦ eC' ⟨k + u, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congr_arg Fin.val (eC'.injective h); dsimp at this; omega)⟩
    let stage5 := LayeredCircuit.ofLayer (regCnotLayer eCShift eC'Shift (fun _ _ ↦ hdisj _ _))
    stage1.append (stage2.append (stage3.append (stage4.append stage5)))
  else
    let eCInit : Fin (n * k - 1) ↪ Fin W :=
      ⟨fun j ↦ eC ⟨j, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congr_arg Fin.val (eC.injective h); dsimp at this; exact this)⟩
    let eC'Init : Fin (n * k - 1) ↪ Fin W :=
      ⟨fun j ↦ eC' ⟨j, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congr_arg Fin.val (eC'.injective h); dsimp at this; exact this)⟩
    LayeredCircuit.ofLayer (regCnotLayer eCInit eC'Init (fun _ _ ↦ hdisj _ _))

theorem isCnotOnly_equallySpacedReductionCnotCircuit {n k W : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (eC eC' : Fin (n * k) ↪ Fin W) (hdisj : ∀ i j, eC i ≠ eC' j) :
    (equallySpacedReductionCnotCircuit hn hk eC eC' hdisj).IsCnotOnly := by
  unfold equallySpacedReductionCnotCircuit
  split_ifs with h2
  · refine LayeredCircuit.isCnotOnly_append
      (LayeredCircuit.isCnotOnly_ofLayer (isCnotOnly_regCnotLayer _ _ _))
      (LayeredCircuit.isCnotOnly_append
        (LayeredCircuit.isCnotOnly_parallelList _ _ ?_)
        (LayeredCircuit.isCnotOnly_append
          (LayeredCircuit.isCnotOnly_parallelList _ _ ?_)
          (LayeredCircuit.isCnotOnly_append
            (LayeredCircuit.isCnotOnly_ofLayer (isCnotOnly_regCnotLayer _ _ _))
            (LayeredCircuit.isCnotOnly_ofLayer (isCnotOnly_regCnotLayer _ _ _)))))
    · intro C hC
      rw [List.mem_map] at hC
      rcases hC with ⟨it, hit, rfl⟩
      simp only [espFullItems, List.mem_map] at hit
      rcases hit with ⟨r, _, rfl⟩
      exact LayeredCircuit.isCnotOnly_mapWires _ (isCnotOnly_prefixSumLadder n)
    · intro C hC
      rw [List.mem_map] at hC
      rcases hC with ⟨it, hit, rfl⟩
      simp only [espTailItems, List.mem_map] at hit
      rcases hit with ⟨r, _, rfl⟩
      exact LayeredCircuit.isCnotOnly_mapWires _ (isCnotOnly_adjacentXorLadder (n - 1))
  · exact LayeredCircuit.isCnotOnly_ofLayer (isCnotOnly_regCnotLayer _ _ _)

theorem depth_equallySpacedReductionCnotCircuit_le {n k W : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (eC eC' : Fin (n * k) ↪ Fin W) (hdisj : ∀ i j, eC i ≠ eC' j) :
    (equallySpacedReductionCnotCircuit hn hk eC eC' hdisj).depth ≤ 4 * Nat.clog 2 n + 3 := by
  unfold equallySpacedReductionCnotCircuit
  split_ifs with h2
  · simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_ofLayer]
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add
      (LayeredCircuit.depth_parallelList_le (d := 2 * Nat.clog 2 n) _ _ fun C hC ↦ ?_)
      (Nat.add_le_add_right
        (LayeredCircuit.depth_parallelList_le (d := 2 * Nat.clog 2 n) _ _ fun C hC ↦ ?_)
        (1 + 1))) 1) (by omega)
    · rw [List.mem_map] at hC
      rcases hC with ⟨it, hit, rfl⟩
      simp only [espFullItems, List.mem_map] at hit
      rcases hit with ⟨r, _, rfl⟩
      rw [LayeredCircuit.depth_mapWires]
      exact depth_prefixSumLadder_le n
    · rw [List.mem_map] at hC
      rcases hC with ⟨it, hit, rfl⟩
      simp only [espTailItems, List.mem_map] at hit
      rcases hit with ⟨r, _, rfl⟩
      rw [LayeredCircuit.depth_mapWires]
      exact le_trans (depth_adjacentXorLadder_le (n - 1))
        (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 (Nat.sub_le n 1)))
  · simp only [LayeredCircuit.depth_ofLayer]
    omega

/-- Exact computational-basis semantics of `equallySpacedReductionCnotCircuit`: when `eC'` starts
in `|0^{nk}⟩`, writes `bitEquiv ∘ reductionTransposeVec (n * k) (equallySpacedPoly n k)` into
`eC'` while leaving every other wire untouched. -/
theorem eval_equallySpacedReductionCnotCircuit_ket {n k W : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (eC eC' : Fin (n * k) ↪ Fin W) (hdisj : ∀ i j, eC i ≠ eC' j)
    (x : Fin W → Bool) (hzero : ∀ j : Fin (n * k), x (eC' j) = false) :
    (equallySpacedReductionCnotCircuit hn hk eC eC' hdisj).eval (ket x) =
      ket (glue eC'
        (bitEquiv ∘ reductionTransposeVec (n * k) (equallySpacedPoly n k)
          (bitEquiv.symm ∘ x ∘ eC)) x) := by
  unfold equallySpacedReductionCnotCircuit
  by_cases h2 : 2 ≤ n
  · rw [dite_eq_left h2]
    simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_ofLayer, eval_regCnotLayer_ket]
    have hsemFull : ∀ it ∈ espFullItems eC', ∀ z, it.2.2.1.eval (ket z) = ket (it.2.2.2 z) := by
      intro it hit z
      simp only [espFullItems, List.mem_map] at hit
      rcases hit with ⟨r, _, rfl⟩
      exact eval_prefixSumLadder_ket n z
    have hsemTail : ∀ it ∈ espTailItems eC', ∀ z, it.2.2.1.eval (ket z) = ket (it.2.2.2 z) := by
      intro it hit z
      simp only [espTailItems, List.mem_map] at hit
      rcases hit with ⟨r, _, rfl⟩
      exact eval_adjacentXorLadder_ket z
    let y1 : Fin W → Bool := glue eC' (fun j ↦ x (eC' j) ^^ x (eC j)) x
    have hy1_C' : ∀ j : Fin (n * k), y1 (eC' j) = x (eC j) := fun j ↦ by
      dsimp only [y1]; rw [glue_apply_emb, hzero j, Bool.false_xor]
    have hy1_other : ∀ w : Fin W, (∀ j : Fin (n * k), eC' j ≠ w) → y1 w = x w :=
      fun w hw ↦ glue_of_not _ _ _ hw
    rw [eval_parallelList_mapWires_ket (espFullItems eC') hsemFull _ y1]
    let fullM : List (Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool)) :=
      (espFullItems eC').map fun it ↦ ⟨it.1, it.2.1, it.2.2.2⟩
    let y2 : Fin W → Bool := applyDisjointList fullM y1
    have hdisjFullM : fullM.Pairwise (fun a b ↦ ∀ t₁ t₂, a.2.1 t₁ ≠ b.2.1 t₂) := by
      unfold fullM; rw [List.pairwise_map]; exact espFullItems_disjoint eC'
    have hy2_chain : ∀ (r : Fin k) (t : Fin n),
        y2 (espFullChainEmb eC' r t) =
          prefixSumVec (fun s : Fin n ↦ x (eC ⟨(n - 1 - s.1) * k + r.1, by
            have h1 : (n - 1 - s.1) * k ≤ (n - 1) * k := Nat.mul_le_mul_right k (Nat.sub_le _ _)
            have h2' : (n - 1) * k + k = n * k := by
              calc (n - 1) * k + k = (n - 1 + 1) * k := by ring
                _ = n * k := by rw [Nat.sub_add_cancel hn]
            omega⟩)) t := by
      intro r t
      have hit : (⟨n, espFullChainEmb eC' r, prefixSumVec⟩ :
          Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool)) ∈ fullM := by
        unfold fullM espFullItems
        rw [List.mem_map]
        exact ⟨_, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, rfl⟩
      change applyDisjointList fullM y1 (espFullChainEmb eC' r t) = _
      rw [applyDisjointList_apply_mem fullM hdisjFullM y1 hit t]
      dsimp only
      congr 1; funext s
      exact hy1_C' _
    have hy2_other : ∀ w : Fin W, (∀ j : Fin (n * k), eC' j ≠ w) → y2 w = x w := fun w hw ↦ by
      have hnot : ∀ it ∈ fullM, ∀ t, it.2.1 t ≠ w := by
        intro it hit t heq
        simp only [fullM, espFullItems, List.mem_map] at hit
        rcases hit with ⟨_, ⟨r, _, rfl⟩, rfl⟩
        exact hw _ heq
      exact (applyDisjointList_apply_not_mem fullM y1 hnot).trans (hy1_other w hw)
    rw [eval_parallelList_mapWires_ket (espTailItems eC') hsemTail _ y2]
    let tailM : List (Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool)) :=
      (espTailItems eC').map fun it ↦ ⟨it.1, it.2.1, it.2.2.2⟩
    let y3 : Fin W → Bool := applyDisjointList tailM y2
    have hdisjTailM : tailM.Pairwise (fun a b ↦ ∀ t₁ t₂, a.2.1 t₁ ≠ b.2.1 t₂) := by
      unfold tailM; rw [List.pairwise_map]; exact espTailItems_disjoint eC'
    have hy3_lt : ∀ j : Fin (n * k), (j : ℕ) < k →
        y3 (eC' j) =
          bitEquiv (∑ i ∈ Finset.range n,
            if hidx : i * k + (j : ℕ) < n * k then
              bitEquiv.symm (x (eC ⟨i * k + (j : ℕ), hidx⟩))
            else 0) := by
      intro j hjk
      have hnot : ∀ it ∈ tailM, ∀ t, it.2.1 t ≠ eC' j := by
        intro it hit t heq
        simp only [tailM, espTailItems, List.mem_map] at hit
        rcases hit with ⟨_, ⟨r, _, rfl⟩, rfl⟩
        have hv := congr_arg Fin.val (eC'.injective heq)
        dsimp [espTailChainEmb, espFullChainEmb] at hv
        have ht : (t : ℕ) < n - 1 := t.2
        have hpos : 1 ≤ n - 1 - (t : ℕ) := by omega
        have hge : k ≤ (n - 1 - (t : ℕ)) * k := Nat.le_mul_of_pos_left k hpos
        omega
      change applyDisjointList tailM y2 (eC' j) = _
      rw [applyDisjointList_apply_not_mem tailM y2 hnot]
      have hjeq : eC' j = espFullChainEmb eC' ⟨j.1, hjk⟩ ⟨n - 1, by omega⟩ := by
        change eC' j = eC' ⟨(n - 1 - (n - 1)) * k + j.1, _⟩
        congr 1; apply Fin.ext; dsimp; simp
      rw [hjeq, hy2_chain, prefixSumVec_apply]
      congr 1
      have hall : ∀ s : Fin n, s ≤ ⟨n - 1, by omega⟩ := fun s ↦ by
        change (s : ℕ) ≤ n - 1; omega
      simp only [hall, ↓reduceIte]
      refine Finset.sum_bij (fun (s : Fin n) _ ↦ n - 1 - s.1) ?_ ?_ ?_ ?_
      · intro s _; rw [Finset.mem_range]; omega
      · intro s₁ _ s₂ _ h; exact Fin.ext (by omega)
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨⟨n - 1 - i, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro s _
        have hidx : (n - 1 - s.1) * k + (j : ℕ) < n * k := by
          have h1 : (n - 1 - s.1) * k ≤ (n - 1) * k := Nat.mul_le_mul_right k (Nat.sub_le _ _)
          have h2' : (n - 1) * k + k = n * k := by
            calc (n - 1) * k + k = (n - 1 + 1) * k := by ring
              _ = n * k := by rw [Nat.sub_add_cancel hn]
          omega
        rw [dite_eq_left hidx]
    have hy3_ge : ∀ j : Fin (n * k), k ≤ (j : ℕ) → y3 (eC' j) = x (eC j) := by
      intro j hjk
      let r : Fin k := ⟨(j : ℕ) % k, Nat.mod_lt _ hk⟩
      let q : ℕ := (j : ℕ) / k
      have hq1 : 1 ≤ q := Nat.div_pos hjk hk
      have hqn : q < n := (Nat.div_lt_iff_lt_mul hk).mpr j.2
      let t : Fin (n - 1) := ⟨n - 1 - q, by omega⟩
      have hjeq : eC' j = espTailChainEmb eC' r t := by
        change eC' j = eC' ⟨(n - 1 - t.1) * k + r.1, _⟩
        congr 1; apply Fin.ext; dsimp [r, t, q]
        have h1 : n - 1 - (n - 1 - (j : ℕ) / k) = (j : ℕ) / k := by omega
        rw [h1]
        have := Nat.div_add_mod (j : ℕ) k
        linarith
      have hit : (⟨n - 1, espTailChainEmb eC' r, adjacentXorVec⟩ :
          Σ m : ℕ, (Fin m ↪ Fin W) × ((Fin m → Bool) → Fin m → Bool)) ∈ tailM := by
        unfold tailM espTailItems
        rw [List.mem_map]
        exact ⟨_, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, rfl⟩
      change applyDisjointList tailM y2 (eC' j) = _
      rw [hjeq, applyDisjointList_apply_mem tailM hdisjTailM y2 hit t]
      let orig : Fin (n - 1) → Bool := fun s ↦
        x (eC ⟨(n - 1 - s.1) * k + r.1, by
          have h1 : (n - 1 - s.1) * k ≤ (n - 1) * k := Nat.mul_le_mul_right k (Nat.sub_le _ _)
          have h2' : (n - 1) * k + k = n * k := by
            calc (n - 1) * k + k = (n - 1 + 1) * k := by ring
              _ = n * k := by rw [Nat.sub_add_cancel hn]
          omega⟩)
      have hcomp : y2 ∘ espTailChainEmb eC' r = prefixSumVec orig := by
        funext s
        simp only [Function.comp_apply]
        change y2 (espFullChainEmb eC' r ⟨s.1, by omega⟩) = prefixSumVec orig s
        rw [hy2_chain, prefixSumVec_apply, prefixSumVec_apply]
        congr 1
        symm
        refine Finset.sum_bij_ne_zero (fun (u : Fin (n - 1)) _ _ ↦ ⟨u.1, by omega⟩)
          ?_ ?_ ?_ ?_
        · intro u _ _; exact Finset.mem_univ _
        · intro u₁ _ _ u₂ _ _ h; exact Fin.ext (congr_arg (Fin.val (n := n)) h)
        · intro u _ hu
          have hle : (u : ℕ) ≤ s.1 := by
            by_contra hgt
            have hnotle : ¬ u ≤ ⟨s.1, by omega⟩ := by change ¬ (u : ℕ) ≤ s.1; exact hgt
            simp [hnotle] at hu
          refine ⟨⟨u.1, by omega⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
          intro hzero'; exact hu (by
            have h1 : (⟨u.1, by omega⟩ : Fin (n - 1)) ≤ s := hle
            have h2' : u ≤ ⟨s.1, by omega⟩ := hle
            simp only [h1, ↓reduceIte] at hzero'
            simp only [h2', ↓reduceIte]; exact hzero')
        · intro u _ _
          have hiff : (u ≤ s) ↔ ((⟨u.1, by omega⟩ : Fin n) ≤ ⟨s.1, by omega⟩) := Iff.rfl
          by_cases hus : u ≤ s
          · simp [hus, hiff.mp hus, orig]
          · simp [hus, hiff.not.mp hus]
      dsimp only
      rw [hcomp, adjacentXorVec_prefixSumVec]
      dsimp [orig, t, r, q]
      congr 2; apply Fin.ext; dsimp
      have h1 : n - 1 - (n - 1 - (j : ℕ) / k) = (j : ℕ) / k := by omega
      rw [h1]
      have := Nat.div_add_mod (j : ℕ) k
      linarith
    have hy3_other : ∀ w : Fin W, (∀ j : Fin (n * k), eC' j ≠ w) → y3 w = x w := fun w hw ↦ by
      have hnot : ∀ it ∈ tailM, ∀ t, it.2.1 t ≠ w := by
        intro it hit t heq
        simp only [tailM, espTailItems, List.mem_map] at hit
        rcases hit with ⟨_, ⟨r, _, rfl⟩, rfl⟩
        exact hw _ heq
      exact (applyDisjointList_apply_not_mem tailM y2 hnot).trans (hy2_other w hw)
    rw [eval_regCnotLayer_ket]
    have hklt : k ≤ n * k := Nat.le_mul_of_pos_left k hn
    let eCClr : Fin (n * k - k) ↪ Fin W :=
      ⟨fun u ↦ eC ⟨k + u, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congr_arg Fin.val (eC.injective h); dsimp at this; omega)⟩
    let eC'Clr : Fin (n * k - k) ↪ Fin W :=
      ⟨fun u ↦ eC' ⟨k + u, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congr_arg Fin.val (eC'.injective h); dsimp at this; omega)⟩
    let y4 : Fin W → Bool := glue eC'Clr (fun u ↦ y3 (eC'Clr u) ^^ y3 (eCClr u)) y3
    have hy4_lt : ∀ j : Fin (n * k), (j : ℕ) < k → y4 (eC' j) = y3 (eC' j) := fun j hjk ↦
      glue_of_not _ _ _ fun u hu ↦ by
        have hv := congr_arg Fin.val (eC'.injective hu); dsimp [eC'Clr] at hv; omega
    have hy4_ge : ∀ j : Fin (n * k), k ≤ (j : ℕ) → y4 (eC' j) = false := fun j hjk ↦ by
      dsimp only [y4]
      have hjeq : eC' j = eC'Clr ⟨(j : ℕ) - k, by omega⟩ := by
        change eC' j = eC' ⟨k + ((j : ℕ) - k), _⟩
        congr 1; apply Fin.ext; dsimp; omega
      rw [hjeq, glue_apply_emb]
      have hc' : eC'Clr ⟨(j : ℕ) - k, by omega⟩ = eC' j := hjeq.symm
      have hc : eCClr ⟨(j : ℕ) - k, by omega⟩ = eC j := by
        change eC ⟨k + ((j : ℕ) - k), _⟩ = eC j
        congr 1; apply Fin.ext; dsimp; omega
      rw [hc', hc, hy3_ge j hjk, hy3_other _ (fun s h ↦ hdisj _ _ h.symm), Bool.xor_self]
    have hy4_other : ∀ w : Fin W, (∀ j : Fin (n * k), eC' j ≠ w) → y4 w = x w := fun w hw ↦
      (glue_of_not _ _ _ fun (u : Fin (n * k - k)) hu ↦ hw ⟨k + u, by omega⟩ hu).trans
        (hy3_other w hw)
    rw [eval_regCnotLayer_ket]
    let eCShift : Fin (n * k - 1 - k) ↪ Fin W :=
      ⟨fun u ↦ eC ⟨u, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congr_arg Fin.val (eC.injective h); dsimp at this; exact this)⟩
    let eC'Shift : Fin (n * k - 1 - k) ↪ Fin W :=
      ⟨fun u ↦ eC' ⟨k + u, by omega⟩, fun _ _ h ↦ Fin.ext (by
        have := congr_arg Fin.val (eC'.injective h); dsimp at this; omega)⟩
    congr 1
    funext w
    by_cases hmem : ∃ j : Fin (n * k), eC' j = w
    · rcases hmem with ⟨j, rfl⟩
      rw [glue_apply_emb]
      simp only [Function.comp_apply]
      rw [reductionTransposeVec_equallySpaced hk _ j]
      by_cases hj : (j : ℕ) < n * k - 1
      · rw [ite_eq_left hj]
        by_cases hjk : (j : ℕ) < k
        · rw [ite_eq_left hjk]
          have hnot : ∀ u : Fin (n * k - 1 - k), eC'Shift u ≠ eC' j := fun u hu ↦ by
            have hv := congr_arg Fin.val (eC'.injective hu); dsimp [eC'Shift] at hv; omega
          change glue eC'Shift (fun u ↦ y4 (eC'Shift u) ^^ y4 (eCShift u)) y4 (eC' j) = _
          rw [glue_of_not _ _ _ hnot, hy4_lt j hjk, hy3_lt j hjk]
          rfl
        · rw [ite_eq_right hjk]
          have hjeq : eC' j = eC'Shift ⟨(j : ℕ) - k, by omega⟩ := by
            change eC' j = eC' ⟨k + ((j : ℕ) - k), _⟩
            congr 1; apply Fin.ext; dsimp; omega
          change glue eC'Shift (fun u ↦ y4 (eC'Shift u) ^^ y4 (eCShift u)) y4 (eC' j) = _
          rw [hjeq, glue_apply_emb, ← hjeq, hy4_ge j (by omega), Bool.false_xor]
          change y4 (eC ⟨(j : ℕ) - k, by omega⟩) =
            bitEquiv (bitEquiv.symm (x (eC ⟨(j : ℕ) - k, _⟩)))
          rw [hy4_other _ (fun s h ↦ hdisj _ _ h.symm), bitEquiv.apply_symm_apply]
      · rw [ite_eq_right hj, bitEquiv_zero]
        have hnot : ∀ u : Fin (n * k - 1 - k), eC'Shift u ≠ eC' j := fun u hu ↦ by
          have hv := congr_arg Fin.val (eC'.injective hu); dsimp [eC'Shift] at hv; omega
        change glue eC'Shift (fun u ↦ y4 (eC'Shift u) ^^ y4 (eCShift u)) y4 (eC' j) = false
        rw [glue_of_not _ _ _ hnot,
          hy4_ge j (by have : 2 * k ≤ n * k := Nat.mul_le_mul_right k h2; omega)]
    · push Not at hmem
      rw [glue_of_not _ _ _ hmem]
      change glue eC'Shift (fun u ↦ y4 (eC'Shift u) ^^ y4 (eCShift u)) y4 w = x w
      rw [glue_of_not _ _ _ fun (u : Fin (n * k - 1 - k)) hu ↦ hmem ⟨k + u, by omega⟩ hu,
        hy4_other w hmem]
  · rw [dite_eq_right h2]
    have hn1 : n = 1 := by omega
    simp only [LayeredCircuit.eval_ofLayer, eval_regCnotLayer_ket]
    congr 1
    funext w
    by_cases hmem : ∃ j : Fin (n * k), eC' j = w
    · rcases hmem with ⟨j, rfl⟩
      rw [glue_apply_emb]
      simp only [Function.comp_apply]
      rw [reductionTransposeVec_equallySpaced hk _ j]
      by_cases hj : (j : ℕ) < n * k - 1
      · have hjk : (j : ℕ) < k := by
          have : n * k = k := by rw [hn1, one_mul]
          omega
        rw [ite_eq_left hj, ite_eq_left hjk]
        have hjeq : eC' j = (⟨fun r : Fin (n * k - 1) ↦ eC' ⟨r, by omega⟩, fun _ _ h ↦
            Fin.ext (by have := congr_arg Fin.val (eC'.injective h); dsimp at this; exact this)⟩ :
            Fin (n * k - 1) ↪ Fin W) ⟨j, hj⟩ := rfl
        rw [hjeq, glue_apply_emb]
        change (x (eC' j) ^^ x (eC j)) = _
        rw [hzero j, Bool.false_xor]
        subst hn1
        simp only [Finset.sum_range_one, zero_mul, zero_add]
        have hlt : (j : ℕ) < 1 * k := j.2
        rw [dite_eq_left hlt]
        simp [bitEquiv.apply_symm_apply]
      · rw [ite_eq_right hj, bitEquiv_zero]
        have hnot : ∀ r : Fin (n * k - 1), eC' ⟨r, by omega⟩ ≠ eC' j := fun r hr ↦ by
          have hv := congr_arg Fin.val (eC'.injective hr); dsimp at hv; omega
        rw [glue_of_not _ _ _ hnot, hzero j]
    · push Not at hmem
      rw [glue_of_not _ _ _ hmem,
        glue_of_not _ _ _ fun (r : Fin (n * k - 1)) hr ↦ hmem ⟨r, by omega⟩ hr]

/-! ### Section 4.2 Full Logarithmic-Depth Equally Spaced Polynomial Multiplier -/

/-- **Section 4.2 logarithmic-depth binary-field multiplier** (`{H, CNOT, CCZ}`) for any equally
spaced polynomial `P(x) = ∑_{i=0}^n x^{ik}` (`1 ≤ n`, `1 ≤ k`, degree `d = n * k`), using
`logDepthQubits (n * k) ≤ 7 * 3 ^ Nat.clog 2 (n * k)` qubits,
depth `≤ 14 * Nat.clog 2 (n * k) + 9`, and exact CCZ count `3 ^ Nat.clog 2 (n * k)`. -/
def equallySpacedLogDepthMultiplier (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    LayeredCircuit (logDepthQubits (n * k)) :=
  let d := n * k
  let c := Nat.clog 2 d
  have hd : 0 < d := Nat.mul_pos hn hk
  let eC := multEmbC d (logPhaseAncillas c)
  let eC' := multEmbC' d (logPhaseAncillas c)
  let hdisj : ∀ i j, eC i ≠ eC' j := fun i j h ↦ by
    have hv := congr_arg Fin.val h
    simp only [eC, eC', val_multEmbC, val_multEmbC'] at hv
    omega
  let Qcirc := equallySpacedReductionCnotCircuit hn hk eC eC' hdisj
  buildMultiplierFromPhase hd (logPhaseAncillas c) Qcirc (logDepthPhaseCircuit c)

theorem isHadamardCnotCcz_equallySpacedLogDepthMultiplier (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (equallySpacedLogDepthMultiplier n k hn hk).IsHadamardCnotCcz :=
  isHadamardCnotCcz_buildMultiplierFromPhase (Nat.mul_pos hn hk) _ _ _
    (isCnotOnly_equallySpacedReductionCnotCircuit hn hk _ _ _)
    (isCnotCcz_logDepthPhaseCircuit _)

theorem cczCount_equallySpacedLogDepthMultiplier (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (equallySpacedLogDepthMultiplier n k hn hk).cczCount = 3 ^ Nat.clog 2 (n * k) := by
  unfold equallySpacedLogDepthMultiplier
  rw [cczCount_buildMultiplierFromPhase (Nat.mul_pos hn hk) _ _ _
    (isCnotOnly_equallySpacedReductionCnotCircuit hn hk _ _ _), cczCount_logDepthPhaseCircuit]

theorem depth_equallySpacedLogDepthMultiplier_le (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (equallySpacedLogDepthMultiplier n k hn hk).depth ≤ 14 * Nat.clog 2 (n * k) + 9 := by
  unfold equallySpacedLogDepthMultiplier
  rw [depth_buildMultiplierFromPhase, depth_logDepthPhaseCircuit]
  have hQ := depth_equallySpacedReductionCnotCircuit_le hn hk
    (multEmbC (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))))
    (multEmbC' (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))))
    (fun i j h ↦ by
      have hv := congr_arg Fin.val h
      simp only [val_multEmbC, val_multEmbC'] at hv; omega)
  have hmono : Nat.clog 2 n ≤ Nat.clog 2 (n * k) :=
    Nat.clog_mono_right 2 (Nat.le_mul_of_pos_right n hk)
  omega

/-- Exact multiplication semantics of `equallySpacedLogDepthMultiplier`: computes
`|a, b, y, 0^{anc}⟩ ↦ |a, b, y ⊕ (a · b mod ∑_{i=0}^n x^{ik}), 0^{anc}⟩` while cleanly restoring
all ancillary qubits to `0`. -/
theorem eval_equallySpacedLogDepthMultiplier_ket (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (a b y : Fin (n * k) → Bool) :
    (equallySpacedLogDepthMultiplier n k hn hk).eval
        (ket (multInitState (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))) a b y)) =
      ket (multInitState (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))) a b
        (fun i ↦ y i ^^
          bitEquiv (vecMulMod (n * k) (equallySpacedPoly n k)
            (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b) i))) := by
  have hd : 0 < n * k := Nat.mul_pos hn hk
  unfold equallySpacedLogDepthMultiplier
  refine eval_buildMultiplierFromPhase_ket hd (logPhaseAncillas (Nat.clog 2 (n * k)))
    (equallySpacedPoly_monic hk) (equallySpacedPoly_natDegree hk) _ _ ?_
    (eval_logDepthPhaseCircuit_ket (Nat.clog 2 (n * k))) a b y
  intro a' b' z
  have hzero : ∀ j : Fin (n * k),
      multInitState (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))) a' b' z
        (multEmbC' (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))) j) = false :=
    fun j ↦ multInitState_embC' (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))) a' b' z j
  rw [eval_equallySpacedReductionCnotCircuit_ket hn hk _ _ _ _ hzero]
  congr 1
  have hcomp : multInitState (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))) a' b' z ∘
      multEmbC (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))) = z := by
    funext i
    exact multInitState_embC (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))) a' b' z i
  rw [hcomp, glue_multEmbC'_initState]

/-- `{H, CNOT, Toffoli}` variant of `equallySpacedLogDepthMultiplier`, achieving exact Toffoli
count `3 ^ Nat.clog 2 (n * k)` and depth `≤ 42 * Nat.clog 2 (n * k) + 27 = O(log₂(nk))`. -/
def equallySpacedLogDepthMultiplierToffoli (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    LayeredCircuit (logDepthQubits (n * k)) :=
  (equallySpacedLogDepthMultiplier n k hn hk).cczToToffoli

theorem isHadamardCnotToffoli_equallySpacedLogDepthMultiplierToffoli
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (equallySpacedLogDepthMultiplierToffoli n k hn hk).IsHadamardCnotToffoli :=
  LayeredCircuit.isHadamardCnotToffoli_cczToToffoli _

theorem toffoliCount_equallySpacedLogDepthMultiplierToffoli (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (equallySpacedLogDepthMultiplierToffoli n k hn hk).toffoliCount =
      3 ^ Nat.clog 2 (n * k) := by
  unfold equallySpacedLogDepthMultiplierToffoli
  rw [LayeredCircuit.toffoliCount_cczToToffoli _
    (LayeredCircuit.toffoliCount_eq_zero_of_isHadamardCnotCcz
      (isHadamardCnotCcz_equallySpacedLogDepthMultiplier n k hn hk)),
    cczCount_equallySpacedLogDepthMultiplier]

theorem depth_equallySpacedLogDepthMultiplierToffoli_le (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (equallySpacedLogDepthMultiplierToffoli n k hn hk).depth ≤ 42 * Nat.clog 2 (n * k) + 27 := by
  have h1 := LayeredCircuit.depth_cczToToffoli_le (equallySpacedLogDepthMultiplier n k hn hk)
  have h2 := depth_equallySpacedLogDepthMultiplier_le n k hn hk
  unfold equallySpacedLogDepthMultiplierToffoli
  omega

theorem eval_equallySpacedLogDepthMultiplierToffoli_ket (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (a b y : Fin (n * k) → Bool) :
    (equallySpacedLogDepthMultiplierToffoli n k hn hk).eval
        (ket (multInitState (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))) a b y)) =
      ket (multInitState (n * k) (logPhaseAncillas (Nat.clog 2 (n * k))) a b
        (fun i ↦ y i ^^
          bitEquiv (vecMulMod (n * k) (equallySpacedPoly n k)
            (bitEquiv.symm ∘ a) (bitEquiv.symm ∘ b) i))) := by
  unfold equallySpacedLogDepthMultiplierToffoli
  rw [LayeredCircuit.eval_cczToToffoli]
  exact eval_equallySpacedLogDepthMultiplier_ket n k hn hk a b y

/-! ### Table 1 Asymptotic Bounds for Section 4.2 -/

/-- Table 1 (Section 4.2): for any spacing `k ≥ 1`, the depth of `equallySpacedLogDepthMultiplier`
is `O(log₂(n * k))`. -/
theorem isBigO_equallySpacedLogDepth_depth (k : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ ↦
      if h : 1 ≤ n then ((equallySpacedLogDepthMultiplier n k h hk).depth : ℝ) else 0) =O[atTop]
      (fun n : ℕ ↦ Real.logb 2 ((n * k : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨37, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn1 : 1 ≤ n := by omega
  rw [dite_eq_left hn1]
  have hd2 : 2 ≤ n * k := by nlinarith
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((n * k : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_cast
  have hclog : (Nat.clog 2 (n * k) : ℝ) ≤ Real.logb 2 ((n * k : ℕ) : ℝ) + 1 :=
    clog_two_le_logb_add_one (by omega)
  have hd : ((equallySpacedLogDepthMultiplier n k hn1 hk).depth : ℝ) ≤
      14 * (Nat.clog 2 (n * k) : ℝ) + 9 := by
    exact_mod_cast depth_equallySpacedLogDepthMultiplier_le n k hn1 hk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  linarith

/-- Table 1 (Section 4.2): for any spacing `k ≥ 1`, total qubits `logDepthQubits (n * k)` are
`O((n * k)^{log₂ 3})`. -/
theorem isBigO_equallySpacedLogDepth_qubits (k : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (logDepthQubits (n * k) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((n * k : ℕ) : ℝ) ^ Real.logb 2 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨21, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hd1 : 1 ≤ n * k := Nat.mul_pos hn1 hk
  have hq : (logDepthQubits (n * k) : ℝ) ≤ 7 * ((3 : ℝ) ^ Nat.clog 2 (n * k)) := by
    exact_mod_cast logDepthQubits_le (n * k)
  have h3 := three_pow_clog_two_le hd1
  push_cast at h3
  rw [Real.logb, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

/-- Table 1 (Section 4.2): space-time cost `qubits × depth = O((n * k)^{log₂ 3} log₂(n * k))`. -/
theorem isBigO_equallySpacedLogDepth_spacetime (k : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ ↦
      (logDepthQubits (n * k) : ℝ) *
        if h : 1 ≤ n then ((equallySpacedLogDepthMultiplier n k h hk).depth : ℝ) else 0) =O[atTop]
      (fun n : ℕ ↦ ((n * k : ℕ) : ℝ) ^ Real.logb 2 3 * Real.logb 2 ((n * k : ℕ) : ℝ)) :=
  (isBigO_equallySpacedLogDepth_qubits k hk).mul (isBigO_equallySpacedLogDepth_depth k hk)

/-! ### Worked Example (`n = 4, k = 2`), Reducibility Witness, and Irreducible ESP Witness -/

/-- Exact verification of the `8 × 7` reduction matrix `Q` for `n = 4, k = 2`
(`P(x) = x^8 + x^6 + x^4 + x^2 + 1`, `main.tex:567-581`). -/
theorem reductionMat_esp_4_2 :
    reductionMat 8 (equallySpacedPoly 4 2) =
      !![1, 0, 1, 0, 0, 0, 0;
         0, 1, 0, 1, 0, 0, 0;
         1, 0, 0, 0, 1, 0, 0;
         0, 1, 0, 0, 0, 1, 0;
         1, 0, 0, 0, 0, 0, 1;
         0, 1, 0, 0, 0, 0, 0;
         1, 0, 0, 0, 0, 0, 0;
         0, 1, 0, 0, 0, 0, 0] := by
  ext r j
  rw [esp_reductionMat_eq_coeff (equallySpacedPoly_monic (by omega : 1 ≤ 2))
    ((equallySpacedPoly_natDegree (n := 4) (by omega : 1 ≤ 2)).trans (by decide : 4 * 2 = 8))]
  fin_cases j
  · change ((X ^ (4 * 2 + 0) : (ZMod 2)[X]) %ₘ equallySpacedPoly 4 2).coeff _ = _
    rw [equallySpacedPoly_modByMonic_lt (by omega : 1 ≤ 2) (by omega : 0 < 2)]
    fin_cases r <;> simp [Finset.sum_range_succ, coeff_X_pow, coeff_one]
  · change ((X ^ (4 * 2 + 1) : (ZMod 2)[X]) %ₘ equallySpacedPoly 4 2).coeff _ = _
    rw [equallySpacedPoly_modByMonic_lt (by omega : 1 ≤ 2) (by omega : 1 < 2)]
    fin_cases r <;> simp [Finset.sum_range_succ, coeff_X_pow, coeff_X]
  · change ((X ^ (4 * 2 + 2) : (ZMod 2)[X]) %ₘ equallySpacedPoly 4 2).coeff _ = _
    rw [equallySpacedPoly_modByMonic_ge (by omega : 1 ≤ 2) (by omega) (by omega : 2 < 4 * 2)]
    fin_cases r <;> simp [coeff_one]
  · change ((X ^ (4 * 2 + 3) : (ZMod 2)[X]) %ₘ equallySpacedPoly 4 2).coeff _ = _
    rw [equallySpacedPoly_modByMonic_ge (by omega : 1 ≤ 2) (by omega) (by omega : 3 < 4 * 2)]
    fin_cases r <;> simp [coeff_X]
  · change ((X ^ (4 * 2 + 4) : (ZMod 2)[X]) %ₘ equallySpacedPoly 4 2).coeff _ = _
    rw [equallySpacedPoly_modByMonic_ge (by omega : 1 ≤ 2) (by omega) (by omega : 4 < 4 * 2)]
    fin_cases r <;> simp [coeff_X_pow]
  · change ((X ^ (4 * 2 + 5) : (ZMod 2)[X]) %ₘ equallySpacedPoly 4 2).coeff _ = _
    rw [equallySpacedPoly_modByMonic_ge (by omega : 1 ≤ 2) (by omega) (by omega : 5 < 4 * 2)]
    fin_cases r <;> simp [coeff_X_pow]
  · change ((X ^ (4 * 2 + 6) : (ZMod 2)[X]) %ₘ equallySpacedPoly 4 2).coeff _ = _
    rw [equallySpacedPoly_modByMonic_ge (by omega : 1 ≤ 2) (by omega) (by omega : 6 < 4 * 2)]
    fin_cases r <;> simp [coeff_X_pow]

/-- Formalization note witness (`main.tex:541, 567`): the Section 4.2 example
`equallySpacedPoly 4 2 = x^8 + x^6 + x^4 + x^2 + 1` factors as `(x^4 + x^3 + x^2 + x + 1)^2`
over `GF(2)`. -/
theorem esp_4_2_eq_sq :
    equallySpacedPoly 4 2 = (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ^ 2 := by
  have h1 : equallySpacedPoly 4 2 = X ^ 8 + X ^ 6 + X ^ 4 + X ^ 2 + 1 := by
    unfold equallySpacedPoly
    simp [Finset.sum_range_succ]
    ring
  rw [h1]
  have hsq : ∀ p q : Polynomial (ZMod 2), (p + q) ^ 2 = p ^ 2 + q ^ 2 := fun p q ↦ by
    calc (p + q) ^ 2 = p ^ 2 + (p * q + p * q) + q ^ 2 := by ring
      _ = p ^ 2 + q ^ 2 := by rw [esp_poly_add_self, add_zero]
  simp only [hsq, one_pow]
  ring

theorem not_irreducible_esp_4_2 : ¬ Irreducible (equallySpacedPoly 4 2) := by
  rw [esp_4_2_eq_sq, sq]
  intro hirr
  have hu : IsUnit (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : Polynomial (ZMod 2)) :=
    (hirr.isUnit_or_isUnit rfl).elim id id
  have hdeg0 : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit hu
  have hdeg4 : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 4 := by
    have h4 : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : Polynomial (ZMod 2)) =
        equallySpacedPoly 4 1 := by
      unfold equallySpacedPoly; simp [Finset.sum_range_succ]; ring
    rw [h4, equallySpacedPoly_natDegree (by omega : 1 ≤ 1)]
  omega

/-- Concrete irreducible equally spaced polynomial over `GF(2)`:
`equallySpacedPoly 2 3 = x^6 + x^3 + 1` (defining `GF(2^6)` via `adjoinRootEquivGaloisField`). -/
theorem irreducible_esp_2_3 : Irreducible (equallySpacedPoly 2 3) := by
  have hp : equallySpacedPoly 2 3 = X ^ 6 + X ^ 3 + 1 := by
    unfold equallySpacedPoly; simp [Finset.sum_range_succ]; ring
  have hdegP : (equallySpacedPoly 2 3).natDegree = 6 := equallySpacedPoly_natDegree (by omega)
  have hneP : equallySpacedPoly 2 3 ≠ 0 := (equallySpacedPoly_monic (by omega)).ne_zero
  have heval0 : (equallySpacedPoly 2 3).eval 0 = 1 := by rw [hp]; simp
  have heval1 : (equallySpacedPoly 2 3).eval 1 = 1 := by
    rw [hp]; simp only [eval_add, eval_pow, eval_X, eval_one]; decide
  have hnotunit : ¬ IsUnit (equallySpacedPoly 2 3) := fun hu ↦ by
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
  have hsum : a.natDegree + b.natDegree = 6 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdegP]
  have hex : ∃ q : Polynomial (ZMod 2), q ∣ equallySpacedPoly 2 3 ∧
      1 ≤ q.natDegree ∧ q.natDegree ≤ 3 := by
    by_cases hle : a.natDegree ≤ 3
    · exact ⟨a, ⟨b, hab⟩, hda, hle⟩
    · exact ⟨b, ⟨a, by rw [hab, mul_comm]⟩, hdb, by omega⟩
  rcases hex with ⟨q, ⟨r, hqr⟩, hq1, hq3⟩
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
  have hqcases : q = X ^ 2 + X + 1 ∨ q = X ^ 3 + X + 1 ∨ q = X ^ 3 + X ^ 2 + 1 := by
    have hq_exp : q = ∑ i ∈ Finset.range (q.natDegree + 1), C (q.coeff i) * X ^ i :=
      Polynomial.as_sum_range_C_mul_X_pow q
    have hcoeff0 : q.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, hqe0]
    have hdeg_cases : q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 3 := by omega
    rcases hdeg_cases with hd1 | hd2 | hd3
    · exfalso
      have hq1_eq : q = X + 1 := by
        conv_lhs => rw [hq_exp, hd1, Finset.sum_range_succ, Finset.sum_range_one]
        have hl : q.coeff 1 = 1 := by simpa [Polynomial.leadingCoeff, hd1] using hqlead
        simp only [pow_zero, mul_one, pow_one, hcoeff0, hl, map_one, one_mul]
        ring
      rw [hq1_eq] at hqe1
      simp only [eval_add, eval_X, eval_one] at hqe1
      exact absurd hqe1 (by decide)
    · left
      have hl : q.coeff 2 = 1 := by simpa [Polynomial.leadingCoeff, hd2] using hqlead
      have hq2_eq : q = X ^ 2 + C (q.coeff 1) * X + 1 := by
        conv_lhs =>
          rw [hq_exp, hd2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, mul_one, pow_one, hcoeff0, hl, map_one, one_mul]
        ring
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (q.coeff 1) with hc1 | hc1
      · rw [hq2_eq, hc1] at hqe1
        simp only [map_zero, zero_mul, add_zero, eval_add, eval_pow, eval_X, eval_one] at hqe1
        exact absurd hqe1 (by decide)
      · rw [hq2_eq, hc1]; simp
    · right
      have hl : q.coeff 3 = 1 := by simpa [Polynomial.leadingCoeff, hd3] using hqlead
      have hq3_eq : q = X ^ 3 + C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + 1 := by
        conv_lhs =>
          rw [hq_exp, hd3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_one]
        simp only [pow_zero, mul_one, pow_one, hcoeff0, hl, map_one, one_mul]
        ring
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (q.coeff 2) with hc2 | hc2 <;>
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (q.coeff 1) with hc1 | hc1
      · rw [hq3_eq, hc2, hc1] at hqe1
        simp only [map_zero, zero_mul, add_zero, eval_add, eval_pow, eval_X, eval_one] at hqe1
        exact absurd hqe1 (by decide)
      · left; rw [hq3_eq, hc2, hc1]; simp
      · right; rw [hq3_eq, hc2, hc1]; simp
      · rw [hq3_eq, hc2, hc1] at hqe1
        simp only [map_one, one_mul, eval_add, eval_pow, eval_X, eval_one] at hqe1
        exact absurd hqe1 (by decide)
  have htr_monic_deg : ∀ {n k : ℕ}, k < n →
      (X ^ n + X ^ k + 1 : Polynomial (ZMod 2)).Monic ∧
        (X ^ n + X ^ k + 1 : Polynomial (ZMod 2)).natDegree = n := fun {n k} hk ↦ by
    have hdeg : (X ^ k + (1 : Polynomial (ZMod 2))).degree ≤ (k : WithBot ℕ) :=
      le_trans (degree_add_le _ _) (max_le (by rw [degree_X_pow])
        (by rw [degree_one]; exact WithBot.coe_le_coe.mpr (Nat.zero_le k)))
    refine ⟨?_, ?_⟩
    · rw [add_assoc]
      exact (monic_X_pow n).add_of_left
        (lt_of_le_of_lt hdeg (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hk))
    · rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · have hle : (X ^ k + (1 : Polynomial (ZMod 2))).natDegree ≤ k :=
          le_trans (natDegree_add_le _ _) (max_le (by simp) (by simp))
        simpa [natDegree_X_pow] using lt_of_le_of_lt hle hk
  have h21 : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).Monic ∧
      (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
    simpa [pow_one] using htr_monic_deg (n := 2) (k := 1) (by omega)
  have h31 : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).Monic ∧
      (X ^ 3 + X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
    simpa [pow_one] using htr_monic_deg (n := 3) (k := 1) (by omega)
  have h32 : (X ^ 3 + X ^ 2 + 1 : Polynomial (ZMod 2)).Monic ∧
      (X ^ 3 + X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 3 :=
    htr_monic_deg (n := 3) (k := 2) (by omega)
  rcases hqcases with rfl | rfl | rfl
  · have hmod0 : equallySpacedPoly 2 3 %ₘ (X ^ 2 + X + 1) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd h21.1).mpr ⟨r, hqr⟩
    have hdiv : equallySpacedPoly 2 3 = 1 + (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3) := by
      rw [hp]
      calc (X ^ 6 + X ^ 3 + 1 : Polynomial (ZMod 2)) =
            1 + (X ^ 6 + (X ^ 5 + X ^ 5) + (X ^ 4 + X ^ 4) + X ^ 3) := by
              rw [esp_poly_add_self, esp_poly_add_self]; ring
        _ = 1 + (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3) := by ring
    have hz : ((X ^ 2 + X + 1) * (X ^ 4 + X ^ 3)) %ₘ (X ^ 2 + X + 1) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd h21.1).mpr (dvd_mul_right _ _)
    have hrem : equallySpacedPoly 2 3 %ₘ (X ^ 2 + X + 1) = 1 := by
      rw [hdiv, Polynomial.add_modByMonic, hz, add_zero,
        Polynomial.modByMonic_eq_self_iff h21.1,
        Polynomial.degree_eq_natDegree h21.1.ne_zero, h21.2, degree_one]
      exact WithBot.coe_lt_coe.mpr (by omega)
    rw [hrem] at hmod0
    exact one_ne_zero hmod0
  · have hmod0 : equallySpacedPoly 2 3 %ₘ (X ^ 3 + X + 1) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd h31.1).mpr ⟨r, hqr⟩
    have hdiv : equallySpacedPoly 2 3 =
        (X ^ 2 + X + 1) + (X ^ 3 + X + 1) * (X ^ 3 + X) := by
      rw [hp]
      calc (X ^ 6 + X ^ 3 + 1 : Polynomial (ZMod 2)) =
            (X ^ 6 + X ^ 3 + 1) + (X ^ 4 + X ^ 4) + (X ^ 2 + X ^ 2) + (X + X) := by
              rw [esp_poly_add_self, esp_poly_add_self, esp_poly_add_self,
                add_zero, add_zero, add_zero]
        _ = (X ^ 2 + X + 1) + (X ^ 3 + X + 1) * (X ^ 3 + X) := by ring
    have hz : ((X ^ 3 + X + 1) * (X ^ 3 + X)) %ₘ (X ^ 3 + X + 1) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd h31.1).mpr (dvd_mul_right _ _)
    have hrem : equallySpacedPoly 2 3 %ₘ (X ^ 3 + X + 1) = X ^ 2 + X + 1 := by
      rw [hdiv, Polynomial.add_modByMonic, hz, add_zero,
        Polynomial.modByMonic_eq_self_iff h31.1,
        Polynomial.degree_eq_natDegree h31.1.ne_zero, h31.2,
        Polynomial.degree_eq_natDegree h21.1.ne_zero, h21.2]
      exact WithBot.coe_lt_coe.mpr (by omega)
    rw [hrem] at hmod0
    have hc0 := congr_arg (fun p ↦ p.coeff 0) hmod0
    simp at hc0
  · have hmod0 : equallySpacedPoly 2 3 %ₘ (X ^ 3 + X ^ 2 + 1) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd h32.1).mpr ⟨r, hqr⟩
    have hdiv : equallySpacedPoly 2 3 =
        X + (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X ^ 2 + X + 1) := by
      rw [hp]
      calc (X ^ 6 + X ^ 3 + 1 : Polynomial (ZMod 2)) =
            (X ^ 6 + X ^ 3 + 1) + (X ^ 5 + X ^ 5) + (X ^ 4 + X ^ 4) +
              (X ^ 3 + X ^ 3) + (X ^ 2 + X ^ 2) + (X + X) := by
              rw [esp_poly_add_self, esp_poly_add_self, esp_poly_add_self,
                esp_poly_add_self, esp_poly_add_self]
              ring
        _ = X + (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X ^ 2 + X + 1) := by ring
    have hz : ((X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X ^ 2 + X + 1)) %ₘ (X ^ 3 + X ^ 2 + 1) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd h32.1).mpr (dvd_mul_right _ _)
    have hrem : equallySpacedPoly 2 3 %ₘ (X ^ 3 + X ^ 2 + 1) = X := by
      rw [hdiv, Polynomial.add_modByMonic, hz, add_zero,
        Polynomial.modByMonic_eq_self_iff h32.1,
        Polynomial.degree_eq_natDegree h32.1.ne_zero, h32.2, degree_X]
      exact WithBot.coe_lt_coe.mpr (by omega)
    rw [hrem] at hmod0
    exact X_ne_zero hmod0

/-- Joint non-degenerate `GF(2^6)` witness for Section 4.2 on the irreducible equally spaced
polynomial `equallySpacedPoly 2 3 = x^6 + x^3 + 1` (`124` qubits, `27` CCZ/Toffoli gates, depth
`≤ 51`, verifying `x · x^5 = x^6 ≡ x^3 + 1`). -/
theorem gf64_esp_witness :
    Irreducible (equallySpacedPoly 2 3) ∧
    logDepthQubits (2 * 3) = 124 ∧
    (equallySpacedLogDepthMultiplier 2 3 (by omega) (by omega)).cczCount = 27 ∧
    (equallySpacedLogDepthMultiplier 2 3 (by omega) (by omega)).depth ≤ 51 ∧
    (equallySpacedLogDepthMultiplier 2 3 (by omega) (by omega)).eval
      (ket (multInitState (2 * 3) (logPhaseAncillas (Nat.clog 2 (2 * 3)))
        ![false, true, false, false, false, false]
        ![false, false, false, false, false, true]
        ![false, false, false, false, false, false])) =
      ket (multInitState (2 * 3) (logPhaseAncillas (Nat.clog 2 (2 * 3)))
        ![false, true, false, false, false, false]
        ![false, false, false, false, false, true]
        ![true, false, false, true, false, false]) := by
  refine ⟨irreducible_esp_2_3, by rw [logDepthQubits_eq]; decide,
    by rw [cczCount_equallySpacedLogDepthMultiplier]; decide,
    le_trans (depth_equallySpacedLogDepthMultiplier_le 2 3 (by omega) (by omega)) (by decide), ?_⟩
  rw [eval_equallySpacedLogDepthMultiplier_ket]
  congr 1; congr 1
  funext i
  have hmul : vecMulMod (2 * 3) (equallySpacedPoly 2 3)
      (bitEquiv.symm ∘ ![false, true, false, false, false, false])
      (bitEquiv.symm ∘ ![false, false, false, false, false, true]) =
      ![1, 0, 0, 1, 0, 0] := by
    have ha : vecToPoly (bitEquiv.symm ∘ ![false, true, false, false, false, false]) = X := by
      ext m; rw [vecToPoly_coeff]
      by_cases hm : m < 6
      · rw [dite_eq_left hm]
        have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [coeff_X, bitEquiv_symm_false, bitEquiv_symm_true]
      · rw [dite_eq_right hm, coeff_X, ite_eq_right (by omega)]
    have hb : vecToPoly (bitEquiv.symm ∘ ![false, false, false, false, false, true]) = X ^ 5 := by
      ext m; rw [vecToPoly_coeff]
      by_cases hm : m < 6
      · rw [dite_eq_left hm]
        have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [coeff_X_pow, bitEquiv_symm_false, bitEquiv_symm_true]
      · rw [dite_eq_right hm, coeff_X_pow, ite_eq_right (by omega)]
    rw [vecMulMod_eq_vecD_add_reductionMat_mulVec_vecE (equallySpacedPoly_monic (by omega))
      (equallySpacedPoly_natDegree (by omega))]
    funext r
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, vecD_apply, vecE_apply, ha, hb]
    have hprod : (X : (ZMod 2)[X]) * X ^ 5 = X ^ 6 := by ring
    rw [hprod, coeff_X_pow, ite_eq_right (by omega : (r : ℕ) ≠ 6), zero_add]
    rw [Finset.sum_eq_single (0 : Fin (2 * 3 - 1))]
    · simp only [Fin.val_zero, add_zero, coeff_X_pow, ↓reduceIte, mul_one]
      rw [esp_reductionMat_eq_coeff (equallySpacedPoly_monic (by omega : 1 ≤ 3))
          (equallySpacedPoly_natDegree (by omega : 1 ≤ 3)),
        Fin.val_zero, equallySpacedPoly_modByMonic_lt (by omega : 1 ≤ 3) (by omega : 0 < 3)]
      fin_cases r <;> simp [Finset.sum_range_succ, coeff_X_pow, coeff_one]
    · intro j _ hj
      have hne : 2 * 3 + (j : ℕ) ≠ 6 := fun h ↦ hj (Fin.ext (by simp; omega))
      simp only [coeff_X_pow, ite_eq_right hne, mul_zero]
    · simp
  rw [hmul]
  fin_cases i <;> simp [bitEquiv_zero, bitEquiv_one]

end

end Papers.arxiv_2501_16136
