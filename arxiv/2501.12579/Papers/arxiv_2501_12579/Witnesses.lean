module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.KostkaMPO
public import Papers.arxiv_2501_12579.QuantumAlgorithm
public import Papers.arxiv_2501_12579.SubsetState
public import Papers.arxiv_2501_12579.SamplingComplexity
public import Mathlib.Data.Finset.Density
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.Perm.Partition

/-!
# Joint Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Instances

This module records concrete, non-degenerate intended-domain instantiations verifying that the
definitions and main-theorem hypotheses across the formalization of `arXiv:2501.12579` are
jointly inhabited (never vacuous or restricted to degenerate `n = 0, 1` cases).

## Main witnesses

* `part3_21`, `part3_111`, `perm3_swap`, `perm3_cycle`: concrete `S₃` partitions and permutations.
* `witness_spin_mpo_s3`: simultaneous witness for `psiMPS`, `mpsCharAlgo`, and `‖ψ_g‖² = |E_g|`
  on the 2-dimensional standard irrep `(2, 1)` of `S₃` and the 3-cycle `(0 1 2)`.
* `witness_kostka_s3`: witness for `kostkaMPS` on `(2, 1)` and `(1, 1, 1)` in `S₃`.
* `witness_quantum_sampling_s3`: simultaneous witness for `omegaRowState`, `omegaColState`,
  `colSamplingPMF`, and `rowSamplingPMF` on `S₃`.
* `witness_subset_state_s3`: instantiation of Lemma 3 (`lemma_subset_state`) on `perm3_swap ∈ S₃`.
* `witness_lemma_david_bpp_np`: joint-hypothesis instantiation of Lemma 4 (`lemma_david_bpp_np`)
  on a concrete uniform binary distribution with an explicit polynomial-time `BPP` sampler.
* `witness_lemma_row_granularity`: witness showing the cycle-count hypothesis
  `c(g) ≤ A √n / log n` of Lemma 6 (`lemma_row_granularity`) is inhabited for the existential
  constant `A > 0` by an explicit full cycle `finRotate n` with `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2501_12579

open Finset Turing.MultiTapeTM Cslib Cslib.BitString Cslib.Complexity

/-! ### Concrete `S₃` partitions and permutations -/

/-- The standard 2-dimensional partition `λ = (2, 1) ⊢ 3`. -/
def part3_21 : Nat.Partition 3 where
  parts := {2, 1}
  parts_pos := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · rw [Multiset.mem_singleton] at hx'; omega
  parts_sum := by decide

/-- The sign partition `(1, 1, 1) ⊢ 3`. -/
def part3_111 : Nat.Partition 3 where
  parts := {1, 1, 1}
  parts_pos := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx1
    · omega
    · rcases Multiset.mem_cons.mp hx1 with rfl | hx2
      · omega
      · rw [Multiset.mem_singleton] at hx2; omega
  parts_sum := by decide

/-- The transposition `(0 1) ∈ S₃`. -/
def perm3_swap : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1

/-- The 3-cycle `(0 1 2) ∈ S₃`. -/
def perm3_cycle : Equiv.Perm (Fin 3) :=
  finRotate 3

/-! ### Witnesses for Sections 2–5 and 7 on `S₃` -/

/-- Joint witness on `S₃` (`λ = (2, 1)`, `g = (0 1 2)`) for the exact character MPS (`MPO`),
exact lossless integer algorithm (`MPSAlgorithm`), and squared-norm identity (`SpinChain`). -/
theorem witness_spin_mpo_s3 :
    (psiMPS perm3_cycle).amp (betaBitString part3_21) =
        (TauCeti.spechtChar part3_21 perm3_cycle : ℂ) ∧
      mpsCharAlgo (partList part3_21, permList perm3_cycle) =
        TauCeti.spechtChar part3_21 perm3_cycle ∧
      ‖psiState perm3_cycle‖ ^ 2 = (centralizerSize perm3_cycle : ℝ) := by
  have hc : numCycles perm3_cycle ≤ cycleThreshold 3 := by
    rw [numCycles_eq_card_parts, cycleThreshold_eq]
    have hcyc : perm3_cycle.cycleType = {3} := cycleType_finRotate_of_le (by omega)
    have hsupp : perm3_cycle.support = Finset.univ := support_finRotate_of_le (by omega)
    rw [Equiv.Perm.card_parts_partition, hcyc, hsupp, Finset.card_univ, Fintype.card_fin]
    simp only [Multiset.card_singleton, Nat.sub_self, add_zero]
    omega
  exact ⟨psiMPS_amp_betaBitString part3_21 perm3_cycle,
    mpsCharAlgo_eq_spechtChar part3_21 perm3_cycle hc,
    norm_sq_psiState_eq_centralizerSize perm3_cycle⟩

/-- Joint witness on `S₃` (`λ = (2, 1)`, `μ = (1, 1, 1)`) for the Section 7 Kostka MPS
construction (`kostkaMPS`). -/
theorem witness_kostka_s3 :
    (kostkaMPS part3_111).amp (betaBitString part3_21) =
        (TauCeti.kostkaNumber part3_21 part3_111 : ℂ) ∧
      listBondDim (fun k => 2 * k + 1) (part3_111.parts.sort (· ≥ ·)) = 27 := by
  refine ⟨kostkaMPS_amp_betaBitString part3_21 part3_111, ?_⟩
  rw [kostkaMPS_bondDim_eq]
  decide

/-- Joint witness on `S₃` for Section 5 row/column quantum sampling and granularity. -/
theorem witness_quantum_sampling_s3 :
    ‖(omegaRowState perm3_swap).ofLp part3_21‖ ^ 2 =
        (rowSamplingPMF perm3_swap part3_21).toReal ∧
      ‖(omegaColState part3_21).ofLp perm3_swap‖ ^ 2 =
        (colSamplingPMF part3_21 perm3_swap).toReal ∧
      IsGranularWith (colSamplingPMF part3_21) 1 :=
  ⟨rowSampling_prob_eq_norm_sq perm3_swap part3_21,
    colSampling_prob_eq_norm_sq part3_21 perm3_swap,
    colSamplingPMF_isGranularWith_one part3_21⟩

/-- Joint witness instantiating Lemma 3 (`lemma_subset_state`) on the transposition `(0 1) ∈ S₃`. -/
theorem witness_subset_state_s3 :
    ∃ (W : ℕ) (Q : Cslib.Quantum.Circuit W) (eOut : Fin (permBits 3) ↪ Fin W),
      (∀ gate ∈ Q, gate.arity ≤ 3) ∧
        ∀ z₁ z₂ : Fin (permBits 3) → Bool,
          subsetStateReducedDensity eOut
              (Cslib.Quantum.Circuit.eval Q (Cslib.Quantum.ket fun _ => false)) z₁ z₂ =
            (encodedConjClassState perm3_swap).ofLp z₁ *
              star ((encodedConjClassState perm3_swap).ofLp z₂) := by
  obtain ⟨P, hP⟩ := lemma_subset_state
  obtain ⟨W, Q, eOut, _, _, harity, hrho⟩ := hP 3 perm3_swap
  exact ⟨W, Q, eOut, harity, hrho⟩

/-! ### Joint non-vacuity witness for Lemma 4 (`lemma_david_bpp_np`) -/

/-- Uniform probability distribution on the 2-element sample space `Finset.univ : Finset Bool`. -/
noncomputable def uniformBoolPMF : PMF {x : Bool // x ∈ (Finset.univ : Finset Bool)} :=
  PMF.ofFintype (fun _ => (2 : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe]
    have h2 : (Finset.univ : Finset Bool).card = 2 := by decide
    rw [h2, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Joint non-vacuity witness exercising every hypothesis of Lemma 4 (`lemma_david_bpp_np`)
simultaneously on a concrete non-singleton finite sample space `Ω = {false, true}` with uniform
distribution (`γ = 1`), explicit polynomial-time sampler `S(a, r) = r.headD false`, and `ε = 1/40`,
yielding a `BPP^{NP}` oracle algorithm recovering exact probabilities on a nontrivial subset `G`. -/
theorem witness_lemma_david_bpp_np :
    ∃ (ℓ : Polynomial ℕ) (K : (ℕ × Bool) × List Bool → ℕ),
      ComputableInPolyTimeWithOracle (encCNF '' SAT) K
        (encPair (encPair encUnary encBool) encBits) encNat ∧
      ∀ a : ℕ,
        ∃ G : Finset {x : Bool // x ∈ (Finset.univ : Finset Bool)},
          max 0 (1 - 20 * ((1 : ℝ) / 40)) * ((Finset.univ : Finset Bool).card : ℝ) ≤
              (G.card : ℝ) ∧
          ∀ x ∈ G,
            dens {r : BitString (ℓ.eval (encPair encUnary encBool (a, x.1)).length) |
              (uniformBoolPMF x).toReal ≠
                (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * (K ((a, x.1), List.ofFn r) : ℝ) /
                  ((Finset.univ : Finset Bool).card : ℝ)} ≤
              (2 ^ (encPair encUnary encBool (a, x.1)).length)⁻¹ := by
  let Ω : ℕ → Finset Bool := fun _ => Finset.univ
  let P₀ : (a : ℕ) → PMF (Ω a) := fun _ => uniformBoolPMF
  let S : ℕ × List Bool → Bool := fun p => p.2.headD false
  have hS_poly : ComputableInPolyTime S (encPair encUnary encBits) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (ComputableInPolyTime.snd _ _)
  have hP0_val : ∀ (a : ℕ) (x : Ω a), (P₀ a x).toReal = (1 : ℝ) / 2 := by
    intro a x
    change ((PMF.ofFintype (fun _ => (2 : ENNReal)⁻¹) _) x).toReal = (1 : ℝ) / 2
    rw [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hP₁_eq : ∀ (a : ℕ) (x : Ω a),
      (P₀ a x).toReal =
        (acceptCount (fun p : (ℕ × Bool) × List Bool => S (p.1.1, p.2) == p.1.2)
          (a, x.1) 1 : ℝ) / (2 ^ 1 : ℝ) := by
    intro a x
    have hacc :
        acceptCount (fun p : (ℕ × Bool) × List Bool => S (p.1.1, p.2) == p.1.2) (a, x.1) 1 = 1 := by
      rw [acceptCount]
      let r₀ : BitString 1 := fun _ => x.1
      have hfilt :
          (Finset.univ.filter fun r : BitString 1 =>
            (S (a, List.ofFn r) == x.1) = true) = {r₀} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          S, beq_iff_eq]
        have hhead : (List.ofFn r).headD false = r 0 := by
          rw [List.ofFn_succ, List.headD_cons]
        rw [hhead]
        constructor
        · intro hr; funext i; fin_cases i; exact hr
        · intro hr; rw [hr]
      rw [hfilt, Finset.card_singleton]
    rw [hP0_val a x, hacc]
    norm_num
  have hgran : ∀ a : ℕ, IsGranularWith (P₀ a) (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) := by
    intro a
    rw [isGranularWith_iff]
    refine ⟨by norm_num, fun x => ⟨1, ?_⟩⟩
    have hcard_Ω : Fintype.card (Ω a) = 2 := by rw [Fintype.card_coe]; decide
    rw [hP0_val a x, hcard_Ω]
    norm_num
  have hl1 : ∀ a : ℕ, l1Dist (P₀ a) (P₀ a) ≤ (1 : ℝ) / 40 := by
    intro a
    rw [l1Dist_eq_sum]
    simp only [sub_self, abs_zero, Finset.sum_const_zero]
    norm_num
  have hcard_eq : (fun a : ℕ => (Ω a).card) = fun _ => 2 := funext fun _ => by decide
  have hN_poly : ComputableInPolyTime (fun a : ℕ => (Ω a).card) encUnary encNat := by
    rw [hcard_eq]
    exact ComputableInPolyTime.const 2
  exact lemma_david_bpp_np Ω (fun _ => ⟨false, Finset.mem_univ _⟩) P₀ P₀
    (fun _ => 1) (fun _ => 1) (fun _ => Nat.zero_lt_one) (fun _ => le_rfl)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1) hN_poly
    hgran (fun _ => 1 / 40) (fun _ => by norm_num)
    (Polynomial.C 40) (fun _ => by simp)
    (fun _ _ => by simp)
    S (fun _ => 1) hS_poly (ComputableInPolyTime.const 1) hP₁_eq hl1

/-! ### Joint non-vacuity witness for Lemma 6 (`lemma_row_granularity`) -/

private theorem sq_le_two_pow_of_ge_four {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ']
    have hlin : 2 * m + 1 ≤ m * m := by nlinarith
    have hexp : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
    omega

/-- Joint non-vacuity witness for Lemma 6 (`lemma_row_granularity`): for the existential constant
`A > 0` produced by `lemma_row_granularity`, there exist an explicit `n ≥ 2` and a full `n`-cycle
`g = finRotate n ∈ Sₙ` satisfying `c(g) = 1 ≤ A √n / log n`, so `rowSamplingPMF g` is granular. -/
theorem witness_lemma_row_granularity :
    ∃ (n : ℕ) (g : Equiv.Perm (Fin n)),
      2 ≤ n ∧ numCycles g = 1 ∧ IsGranular (rowSamplingPMF g) := by
  obtain ⟨A, hA_pos, hgran⟩ := lemma_row_granularity
  obtain ⟨k0, hk0⟩ := exists_nat_gt (2 * Real.log 2 / A)
  let k : ℕ := max 4 k0
  have hk4 : 4 ≤ k := le_max_left 4 k0
  have hk_gt : 2 * Real.log 2 / A < (k : ℝ) :=
    lt_of_lt_of_le hk0 (by exact_mod_cast le_max_right 4 k0)
  let n : ℕ := 4 ^ k
  have hn2 : 2 ≤ n := by
    have : 4 ≤ 4 ^ k :=
      le_trans (by omega) (Nat.pow_le_pow_right (by omega : 0 < 4) (by omega : 1 ≤ k))
    omega
  let g : Equiv.Perm (Fin n) := finRotate n
  have hcg : numCycles g = 1 := by
    rw [numCycles_eq_card_parts, Equiv.Perm.card_parts_partition,
      cycleType_finRotate_of_le hn2, support_finRotate_of_le hn2,
      Finset.card_univ, Fintype.card_fin]
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hsqrt : Real.sqrt (n : ℝ) = (2 : ℝ) ^ k := by
    have h4 : (n : ℝ) = ((2 : ℝ) ^ k) ^ 2 := by
      dsimp only [n]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4, Real.sqrt_sq (by positivity)]
  have hlog : Real.log (n : ℝ) = 2 * (k : ℝ) * Real.log 2 := by
    dsimp only [n]
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Real.log_pow]
    push_cast
    ring
  have hsq : (k : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast sq_le_two_pow_of_ge_four hk4
  have hAk : 2 * Real.log 2 ≤ A * (k : ℝ) := by
    have := (div_lt_iff₀ hA_pos).mp hk_gt
    linarith
  have hbound : (numCycles g : ℝ) ≤ A * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
    rw [hcg, Nat.cast_one, le_div_iff₀ hlog_pos, one_mul, hsqrt, hlog]
    have h1 : 2 * (k : ℝ) * Real.log 2 ≤ A * ((k : ℝ) * (k : ℝ)) := by nlinarith
    have h2 : A * ((k : ℝ) * (k : ℝ)) ≤ A * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hsq hA_pos.le
    exact h1.trans h2
  exact ⟨n, g, hn2, hcg, hgran n hn2 g hbound⟩

end Papers.arxiv_2501_12579
