module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03645.QuantumSamplerFourier

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Tail Bounds and Quantum Easiness of the YZ Oracle Sampler

This module completes the unconditional proof of Theorem `thm:YZ quantum easiness`
(`Preliminaries.tex:52-55`) under standard Lean axioms:

1. **Cross-term cancellation (`expect_norm_sq_post_sub_target`)**: all off-diagonal dual-code
   cross-terms vanish in expectation, yielding
   `𝔼[‖U_post |φ̃⟩ - |T_scaled⟩‖²] ≤ 4 · ∑_{e ∉ Good} yzFourierWeight n e`.
2. **Exponential bad-error tail (`sum_not_yzGoodError_le`)**: combining an MGF Chernoff bound on
   block Hamming weight `> 3 n / 5` with a union bound over `yzDualCode n \ {0}` and `|S| ≥ n / 4`
   yields `∑_{e ∉ Good} yzFourierWeight n e ≤ 4 · 2^{-⌊n/35⌋}` for `n ≥ 8`.
3. **General & concrete quantum easiness (`yz_quantum_easiness_general`, `yz_quantum_easiness`,
   `yz_quantum_easiness_output`)**: by the reverse triangle inequality and Markov's inequality,
   for all `n ≥ 1120`, with probability at least `1 - 2^{-⌊n/140⌋}` over a uniform random oracle
   `O_bool`, `nullCodewords (yzCode n) O` is nonempty and `yzQuantumSampler` samples within TV
   distance `2^{-⌊n/140⌋}` of `Unif(nullCodewords (yzCode n) O)`.

## Main definitions

* `Papers.arxiv_2510_03645.yzPrefixReadout`, `yzOutPrefix`, `yzPadBits`: classical prefix
  readouts and zero-padding maps on `yzSampWidth n ℓ`.
* `Papers.arxiv_2510_03645.yzRunState`: the final state vector of `yzQuantumSampler` at
  `Qubits (yzSampWidth n 0)`.

## Main results

* `Papers.arxiv_2510_03645.yz_quantum_easiness_general`: parameterized quantum easiness for any
  unit state matching `U_post (groverState n ℓ H)` and any output prefix `M ∈ [yzOutBits n, W]`.
* `Papers.arxiv_2510_03645.yz_quantum_easiness`: Theorem `thm:YZ quantum easiness`
  (`Preliminaries.tex:52-55`) in `BitString (yzOutBits n)` readout form.
* `Papers.arxiv_2510_03645.yz_quantum_easiness_output`: Theorem `thm:YZ quantum easiness`
  stated directly for `yzQuantumSampler.output n []`.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.BitString Cslib.Quantum Cslib.Quantum.GateCode Cslib.Quantum.Reversible
open scoped Cslib.Probability.PMF

/-! ### 1. Cross-term cancellation and post-stage L² error -/

private noncomputable def phiGood (n ℓ : ℕ) [DecidablePred (yzGoodError n)]
    (H : Fin n → BitString (yzBlockBits n) → Bool) : Qubits (yzSampWidth n ℓ) :=
  ∑ e ∈ Finset.univ.filter (yzGoodError n),
    (hatPhi n H e : ℂ) • ket (yzSampPack n ℓ e (fun _ => false) 0)

private noncomputable def phiBad (n ℓ : ℕ) [DecidablePred (yzGoodError n)]
    (H : Fin n → BitString (yzBlockBits n) → Bool) : Qubits (yzSampWidth n ℓ) :=
  ∑ e ∈ Finset.univ.filter (fun e => ¬yzGoodError n e),
    (hatPhi n H e : ℂ) • ket (yzSampPack n ℓ e (fun _ => false) 0)

private noncomputable def stateG (n ℓ : ℕ) [DecidablePred (yzGoodError n)]
    (H : Fin n → BitString (yzBlockBits n) → Bool) : Qubits (yzSampWidth n ℓ) :=
  ∑ y : BitString (yzOutBits n),
    (∑ u : BitString (yzDualBits n),
      if yzGoodError n (y + yzDualEncode n u) then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzDualBits n) *
          (hatPhi n H (y + yzDualEncode n u) : ℂ)
      else 0) •
    ket (yzSampPack n ℓ y (fun _ => false) 0)

private theorem injective_yzSampPack_y (n ℓ : ℕ) :
    Function.Injective fun y : BitString (yzOutBits n) => yzSampPack n ℓ y (fun _ => false) 0 :=
  fun y₁ y₂ heq =>
    congrArg Prod.fst (yzSampPack_injective n ℓ (a₁ := (y₁, fun _ => false, 0))
      (a₂ := (y₂, fun _ => false, 0)) heq)

private theorem eval_stages34_phiGood {n : ℕ} (ℓ : ℕ) (hn : 1 ≤ n) [DecidablePred (yzGoodError n)]
    (H : Fin n → BitString (yzBlockBits n) → Bool) :
    Circuit.eval
      (Circuit.ofCodes (yzSampWidth n ℓ)
        (reversibleXorCodes (yzSampXStart n ℓ) (yzSampUStart n ℓ) (yzSampAncStart n ℓ)
          (yzOutBits n) (yzDecCirc n).code))
      (Circuit.eval
        (Circuit.ofCodes (yzSampWidth n ℓ)
          (hadamardCodes (yzSampUStart n ℓ) (yzDualBits n) ++
            reversibleXorCodes (yzSampUStart n ℓ) (yzSampXStart n ℓ) (yzSampAncStart n ℓ)
              (yzDualBits n) (yzEncCirc n).code))
        (phiGood n ℓ H)) =
      stateG n ℓ H := by
  dsimp only [phiGood, stateG]
  rw [map_sum, map_sum]
  simp_rw [map_smul, eval_yzStage3_ket, map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hstep : ∀ e ∈ Finset.univ.filter (yzGoodError n),
      (∑ u : BitString (yzDualBits n),
        ((hatPhi n H e : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzDualBits n)) •
          Circuit.eval
            (Circuit.ofCodes (yzSampWidth n ℓ)
              (reversibleXorCodes (yzSampXStart n ℓ) (yzSampUStart n ℓ) (yzSampAncStart n ℓ)
                (yzOutBits n) (yzDecCirc n).code))
            (ket (yzSampPack n ℓ (e + yzDualEncode n u) (fun _ => false) u))) =
      ∑ u : BitString (yzDualBits n),
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzDualBits n) * (hatPhi n H e : ℂ)) •
          ket (yzSampPack n ℓ (e + yzDualEncode n u) (fun _ => false) 0) := by
    intro e he
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [eval_yzStage4_ket_good hn (ℓ := ℓ) e (Finset.mem_filter.mp he).2, mul_comm]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hre : ∀ u : BitString (yzDualBits n),
      (∑ e ∈ Finset.univ.filter (yzGoodError n),
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzDualBits n) * (hatPhi n H e : ℂ)) •
          ket (yzSampPack n ℓ (e + yzDualEncode n u) (fun _ => false) 0)) =
      ∑ y : BitString (yzOutBits n),
        (if yzGoodError n (y + yzDualEncode n u) then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzDualBits n) *
            (hatPhi n H (y + yzDualEncode n u) : ℂ)
        else 0) •
        ket (yzSampPack n ℓ y (fun _ => false) 0) := by
    intro u
    let sh : BitString (yzOutBits n) ≃ BitString (yzOutBits n) :=
      { toFun := fun y => y + yzDualEncode n u
        invFun := fun y => y + yzDualEncode n u
        left_inv := fun y => funext fun j => by simp [Bool.add_eq_xor]
        right_inv := fun y => funext fun j => by simp [Bool.add_eq_xor] }
    rw [Finset.sum_filter, ← sh.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hadd : sh y + yzDualEncode n u = y := sh.left_inv y
    simp only [sh, Equiv.coe_fn_mk] at hadd ⊢
    rw [hadd]
    split_ifs <;> simp
  simp_rw [hre]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]

private theorem expect_norm_sq_phiBad (n ℓ : ℕ) [DecidablePred (yzGoodError n)] :
    unifExpect (fun H : Fin n → BitString (yzBlockBits n) → Bool => ‖phiBad n ℓ H‖ ^ 2) =
      ∑ e ∈ Finset.univ.filter (fun e : BitString (yzOutBits n) => ¬yzGoodError n e),
        yzFourierWeight n e := by
  have hnorm : ∀ H : Fin n → BitString (yzBlockBits n) → Bool,
      ‖phiBad n ℓ H‖ ^ 2 = ∑ e : BitString (yzOutBits n),
        if ¬yzGoodError n e then hatPhi n H e * hatPhi n H e else 0 := by
    intro H
    have hrewrite : phiBad n ℓ H = ∑ e : BitString (yzOutBits n),
        ((if ¬yzGoodError n e then hatPhi n H e else 0 : ℝ) : ℂ) •
          ket (yzSampPack n ℓ e (fun _ => false) 0) := by
      dsimp only [phiBad]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [hrewrite, norm_sq_sum_real_smul_ket _ (injective_yzSampPack_y n ℓ)]
    refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  simp_rw [hnorm]
  rw [unifExpect_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : yzGoodError n e
  · simp [he, unifExpect_const]
  · simp [he, unifExpect_hatPhi_mul]

private theorem expect_norm_sq_stateG_sub_ideal (n ℓ : ℕ) [DecidablePred (yzGoodError n)] :
    unifExpect (fun H : Fin n → BitString (yzBlockBits n) → Bool =>
      ‖stateG n ℓ H - idealPreStage5 n ℓ H‖ ^ 2) =
      ∑ e ∈ Finset.univ.filter (fun e : BitString (yzOutBits n) => ¬yzGoodError n e),
        yzFourierWeight n e := by
  have hnorm : ∀ H : Fin n → BitString (yzBlockBits n) → Bool,
      ‖stateG n ℓ H - idealPreStage5 n ℓ H‖ ^ 2 =
      ((2 : ℝ) ^ (yzDualBits n))⁻¹ *
        ∑ y : BitString (yzOutBits n), ∑ u₁ : BitString (yzDualBits n),
          ∑ u₂ : BitString (yzDualBits n),
            (if ¬yzGoodError n (y + yzDualEncode n u₁) ∧ ¬yzGoodError n (y + yzDualEncode n u₂)
            then hatPhi n H (y + yzDualEncode n u₁) * hatPhi n H (y + yzDualEncode n u₂)
            else 0) := by
    intro H
    have hsub : stateG n ℓ H - idealPreStage5 n ℓ H =
        ∑ y : BitString (yzOutBits n),
          ((-(Real.sqrt 2)⁻¹ ^ (yzDualBits n) * ∑ u : BitString (yzDualBits n),
            if ¬yzGoodError n (y + yzDualEncode n u) then hatPhi n H (y + yzDualEncode n u)
            else 0 : ℝ) : ℂ) •
          ket (yzSampPack n ℓ y (fun _ => false) 0) := by
      rw [stateG, idealPreStage5_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← sub_smul]
      congr 1
      rw [← Finset.sum_sub_distrib]
      push_cast
      rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hg : yzGoodError n (y + yzDualEncode n u) <;> simp [hg]
    rw [hsub, norm_sq_sum_real_smul_ket _ (injective_yzSampPack_y n ℓ)]
    have hsK : (-(Real.sqrt 2)⁻¹ ^ (yzDualBits n)) ^ 2 = ((2 : ℝ) ^ (yzDualBits n))⁻¹ := by
      rw [neg_sq, ← pow_mul, mul_comm (yzDualBits n) 2, pow_mul, inv_pow,
        Real.sq_sqrt (by norm_num), inv_pow]
    have hexp_y : ∀ y : BitString (yzOutBits n),
        (-(Real.sqrt 2)⁻¹ ^ (yzDualBits n) * ∑ u : BitString (yzDualBits n),
          if ¬yzGoodError n (y + yzDualEncode n u) then hatPhi n H (y + yzDualEncode n u)
          else 0) ^ 2 =
        ((2 : ℝ) ^ (yzDualBits n))⁻¹ *
          ∑ u₁ : BitString (yzDualBits n), ∑ u₂ : BitString (yzDualBits n),
            if ¬yzGoodError n (y + yzDualEncode n u₁) ∧ ¬yzGoodError n (y + yzDualEncode n u₂) then
              hatPhi n H (y + yzDualEncode n u₁) * hatPhi n H (y + yzDualEncode n u₂)
            else 0 := by
      intro y
      rw [mul_pow, hsK, sq, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ _ => by
        by_cases h1 : yzGoodError n (y + yzDualEncode n u₁) <;>
          by_cases h2 : yzGoodError n (y + yzDualEncode n u₂) <;> simp [h1, h2]
    simp_rw [hexp_y, ← Finset.mul_sum]
  simp_rw [hnorm]
  rw [unifExpect_mul_left, unifExpect_sum]
  simp_rw [unifExpect_sum]
  have hinner : ∀ (y : BitString (yzOutBits n)) (u₁ u₂ : BitString (yzDualBits n)),
      unifExpect (fun H : Fin n → BitString (yzBlockBits n) → Bool =>
        if ¬yzGoodError n (y + yzDualEncode n u₁) ∧ ¬yzGoodError n (y + yzDualEncode n u₂) then
          hatPhi n H (y + yzDualEncode n u₁) * hatPhi n H (y + yzDualEncode n u₂)
        else 0) =
      if u₁ = u₂ ∧ ¬yzGoodError n (y + yzDualEncode n u₁) then
        yzFourierWeight n (y + yzDualEncode n u₁)
      else 0 := by
    intro y u₁ u₂
    by_cases h1 : yzGoodError n (y + yzDualEncode n u₁)
    · simp [h1, unifExpect_const]
    · by_cases h2 : yzGoodError n (y + yzDualEncode n u₂)
      · have hu : u₁ ≠ u₂ := fun heq => h1 (heq ▸ h2)
        simp [h1, h2, hu, unifExpect_const]
      · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte]
        rw [unifExpect_hatPhi_mul]
        have heq_iff : y + yzDualEncode n u₁ = y + yzDualEncode n u₂ ↔ u₁ = u₂ := by
          constructor
          · intro h; apply injective_yzDualEncode n
            funext j; have hj := congrFun h j
            simp only [Pi.add_apply, Bool.add_eq_xor] at hj
            cases y j <;> cases ha : yzDualEncode n u₁ j <;>
              cases hb : yzDualEncode n u₂ j <;> simp_all
          · rintro rfl; rfl
        by_cases hu : u₁ = u₂
        · simp [hu]
        · rw [ite_eq_right (fun h => hu (heq_iff.mp h)), ite_eq_right (fun h => hu h.1)]
  simp_rw [hinner]
  have hdiag : ∀ (y : BitString (yzOutBits n)) (u₁ : BitString (yzDualBits n)),
      (∑ u₂ : BitString (yzDualBits n),
        if u₁ = u₂ ∧ ¬yzGoodError n (y + yzDualEncode n u₁) then
          yzFourierWeight n (y + yzDualEncode n u₁)
        else 0) =
      if ¬yzGoodError n (y + yzDualEncode n u₁) then
        yzFourierWeight n (y + yzDualEncode n u₁)
      else 0 := by
    intro y u₁
    rw [Finset.sum_eq_single u₁]
    · simp
    · intro u₂ _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hdiag]
  rw [Finset.sum_comm]
  have hsh : ∀ u₁ : BitString (yzDualBits n),
      (∑ y : BitString (yzOutBits n),
        if ¬yzGoodError n (y + yzDualEncode n u₁) then
          yzFourierWeight n (y + yzDualEncode n u₁)
        else 0) =
      ∑ e ∈ Finset.univ.filter (fun e : BitString (yzOutBits n) => ¬yzGoodError n e),
        yzFourierWeight n e := by
    intro u₁
    let sh : BitString (yzOutBits n) ≃ BitString (yzOutBits n) :=
      { toFun := fun e => e + yzDualEncode n u₁
        invFun := fun e => e + yzDualEncode n u₁
        left_inv := fun e => funext fun j => by simp [Bool.add_eq_xor]
        right_inv := fun e => funext fun j => by simp [Bool.add_eq_xor] }
    rw [← sh.sum_comp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hadd : sh e + yzDualEncode n u₁ = e := sh.left_inv e
    dsimp only [sh] at hadd ⊢; rw [hadd]
  simp_rw [hsh, Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
  push_cast
  have h2K : (2 : ℝ) ^ (yzDualBits n) ≠ 0 := by positivity
  field_simp [h2K]

/-- Expected L² distance between `U_post |φ̃⟩` and `targetScaledState`: bounded by
`4 * ∑_{e ∉ Good} yzFourierWeight n e`. -/
private theorem expect_norm_sq_post_sub_target {n : ℕ} (ℓ : ℕ) (hn : 1 ≤ n)
    [DecidablePred (yzGoodError n)] :
    unifExpect (fun O_bool : BitString (yzSymBits n) → Bool =>
      ‖Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) (yzPostStageCodes n ℓ))
          (idealState n ℓ (yzBlockOracle n O_bool)) -
        targetScaledState n ℓ O_bool‖ ^ 2) ≤
      4 * ∑ e ∈ Finset.univ.filter (fun e : BitString (yzOutBits n) => ¬yzGoodError n e),
        yzFourierWeight n e := by
  let C2 : List GateCode := hadamardCodes (yzSampXStart n ℓ) (yzOutBits n)
  let C3 : List GateCode :=
    hadamardCodes (yzSampUStart n ℓ) (yzDualBits n) ++
      reversibleXorCodes (yzSampUStart n ℓ) (yzSampXStart n ℓ) (yzSampAncStart n ℓ)
        (yzDualBits n) (yzEncCirc n).code
  let C4 : List GateCode :=
    reversibleXorCodes (yzSampXStart n ℓ) (yzSampUStart n ℓ) (yzSampAncStart n ℓ)
      (yzOutBits n) (yzDecCirc n).code
  let C5 : List GateCode :=
    hadamardCodes (yzSampXStart n ℓ) (yzOutBits n) ++
      swapBlockCodes 0 (yzSampXStart n ℓ) (yzOutBits n)
  have hpost_split :
      Circuit.ofCodes (yzSampWidth n ℓ) (yzPostStageCodes n ℓ) =
        Circuit.ofCodes (yzSampWidth n ℓ) C2 ++ Circuit.ofCodes (yzSampWidth n ℓ) C3 ++
          Circuit.ofCodes (yzSampWidth n ℓ) C4 ++ Circuit.ofCodes (yzSampWidth n ℓ) C5 := by
    rw [yzPostStageCodes_eq, postStageCodes_eq]
    simp only [C2, C3, C4, C5, Circuit.ofCodes_append, List.append_assoc]
  have hpointwise (O_bool : BitString (yzSymBits n) → Bool) :
      let H := yzBlockOracle n O_bool
      ‖Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) (yzPostStageCodes n ℓ)) (idealState n ℓ H) -
          targetScaledState n ℓ O_bool‖ ^ 2 ≤
        2 * ‖stateG n ℓ H - idealPreStage5 n ℓ H‖ ^ 2 + 2 * ‖phiBad n ℓ H‖ ^ 2 := by
    dsimp only
    set H := yzBlockOracle n O_bool
    rw [hpost_split, Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_append,
      Cslib.Quantum.Circuit.eval_append, eval_yzStage2_idealState, ← eval_yzStage5_idealPreStage5]
    have hsplit : (∑ e : BitString (yzOutBits n),
        (hatPhi n H e : ℂ) • ket (yzSampPack n ℓ e (fun _ => false) 0)) =
        phiGood n ℓ H + phiBad n ℓ H := by
      dsimp only [phiGood, phiBad]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (yzGoodError n) _).symm
    rw [hsplit, map_add, map_add, eval_stages34_phiGood ℓ hn H, ← map_sub]
    rw [(Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C5)).norm_map]
    have hadd_sub : stateG n ℓ H +
        Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C4)
          (Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C3) (phiBad n ℓ H)) -
        idealPreStage5 n ℓ H =
        (stateG n ℓ H - idealPreStage5 n ℓ H) +
          Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C4)
            (Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C3) (phiBad n ℓ H)) := by
      abel
    rw [hadd_sub]
    have htri : ‖(stateG n ℓ H - idealPreStage5 n ℓ H) +
        Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C4)
          (Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C3) (phiBad n ℓ H))‖ ≤
        ‖stateG n ℓ H - idealPreStage5 n ℓ H‖ + ‖phiBad n ℓ H‖ := by
      calc ‖(stateG n ℓ H - idealPreStage5 n ℓ H) +
              Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C4)
                (Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C3) (phiBad n ℓ H))‖
          ≤ ‖stateG n ℓ H - idealPreStage5 n ℓ H‖ +
              ‖Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C4)
                (Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C3) (phiBad n ℓ H))‖ :=
            norm_add_le _ _
        _ = ‖stateG n ℓ H - idealPreStage5 n ℓ H‖ + ‖phiBad n ℓ H‖ := by
            rw [(Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C4)).norm_map,
              (Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C3)).norm_map]
    have hsq1 : ‖(stateG n ℓ H - idealPreStage5 n ℓ H) +
        Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C4)
          (Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) C3) (phiBad n ℓ H))‖ ^ 2 ≤
        (‖stateG n ℓ H - idealPreStage5 n ℓ H‖ + ‖phiBad n ℓ H‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖stateG n ℓ H - idealPreStage5 n ℓ H‖ - ‖phiBad n ℓ H‖)]
  calc unifExpect (fun O_bool : BitString (yzSymBits n) → Bool =>
          ‖Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) (yzPostStageCodes n ℓ))
              (idealState n ℓ (yzBlockOracle n O_bool)) -
            targetScaledState n ℓ O_bool‖ ^ 2)
      ≤ unifExpect (fun O_bool : BitString (yzSymBits n) → Bool =>
          2 * ‖stateG n ℓ (yzBlockOracle n O_bool) -
              idealPreStage5 n ℓ (yzBlockOracle n O_bool)‖ ^ 2 +
            2 * ‖phiBad n ℓ (yzBlockOracle n O_bool)‖ ^ 2) :=
        unifExpect_mono hpointwise
    _ = unifExpect (fun H : Fin n → BitString (yzBlockBits n) → Bool =>
          2 * ‖stateG n ℓ H - idealPreStage5 n ℓ H‖ ^ 2 + 2 * ‖phiBad n ℓ H‖ ^ 2) :=
        unifExpect_yzBlockOracle n (fun H =>
          2 * ‖stateG n ℓ H - idealPreStage5 n ℓ H‖ ^ 2 + 2 * ‖phiBad n ℓ H‖ ^ 2)
    _ = 2 * unifExpect (fun H => ‖stateG n ℓ H - idealPreStage5 n ℓ H‖ ^ 2) +
          2 * unifExpect (fun H => ‖phiBad n ℓ H‖ ^ 2) := by
        rw [unifExpect_add, unifExpect_mul_left, unifExpect_mul_left]
    _ = 4 * ∑ e ∈ Finset.univ.filter (fun e : BitString (yzOutBits n) => ¬yzGoodError n e),
          yzFourierWeight n e := by
        rw [expect_norm_sq_stateG_sub_ideal, expect_norm_sq_phiBad]; ring

/-! ### 2. Exponential tail bound on `∑_{e ∉ Good} yzFourierWeight n e` -/

private theorem sum_union_le_add {α : Type*} [DecidableEq α] (s t : Finset α)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ s ∪ t, f a) ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

private theorem sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_add (t a) (s.biUnion t) hf).trans (add_le_add le_rfl ih)

private theorem blkFourierWeight_nonneg (B : ℕ) (ei : BitString B) :
    0 ≤ blkFourierWeight B ei := by
  rw [blkFourierWeight_eq]; split_ifs <;> positivity

private theorem yzFourierWeight_nonneg (n : ℕ) (e : BitString (yzOutBits n)) :
    0 ≤ yzFourierWeight n e := by
  rw [yzFourierWeight_eq]
  exact Finset.prod_nonneg fun _ _ => blkFourierWeight_nonneg _ _

private theorem sum_blkFourierWeight (B : ℕ) :
    (∑ ei : BitString B, blkFourierWeight B ei) = 1 := by
  have h1 : ∀ ei : BitString B,
      blkFourierWeight B ei = ((2 : ℝ) ^ (B + 1))⁻¹ + if ei = 0 then (1 / 2 : ℝ) else 0 := by
    intro ei; rw [blkFourierWeight_eq]; split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, BitString.card,
    nsmul_eq_mul]
  push_cast
  rw [Finset.sum_eq_single (0 : BitString B)]
  · rw [ite_eq_left rfl, pow_succ]
    have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
    field_simp [h2B]; ring
  · intro ei _ hne; exact ite_eq_right hne
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem blockHWBits_eq_card_slice_ne_zero (n : ℕ) (e : BitString (yzOutBits n)) :
    blockHWBits n e =
      (Finset.univ.filter fun i : Fin n => yzBlockSlice n e i ≠ 0).card := by
  classical
  let c := (yzCodewordEquiv n).symm e
  have he : e = yzCodewordEquiv n c := (Equiv.apply_symm_apply _ _).symm
  rw [he, blockHWBits_yzCodewordEquiv, blockHammingWeight_eq]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, yzBlockSlice_yzCodewordEquiv]
  constructor
  · intro hne h0
    exact hne ((yzBlockEquiv n).injective (h0.trans (yzBlockEquiv_zero n).symm))
  · intro hne h0
    exact hne (by rw [h0, yzBlockEquiv_zero])

/-- Piece A: probability mass of errors with `blockHWBits n e > 3 * n / 5` is at most
`3 · 2^{-⌊n/35⌋}`. -/
private theorem sum_bad_weight_le (n : ℕ) :
    (∑ e ∈ Finset.univ.filter (fun e : BitString (yzOutBits n) => 3 * n / 5 < blockHWBits n e),
      yzFourierWeight n e) ≤ 3 * ((2 : ℝ) ^ (n / 35))⁻¹ := by
  let B := yzBlockBits n
  have hblk_mgf :
      (∑ ei : BitString B, blkFourierWeight B ei * (if ei = 0 then (1 : ℝ) else 3 / 2)) ≤
        (5 / 4 : ℝ) := by
    have hrew : ∀ ei : BitString B,
        blkFourierWeight B ei * (if ei = 0 then (1 : ℝ) else 3 / 2) =
          (3 / 2 : ℝ) * blkFourierWeight B ei -
            if ei = 0 then (1 / 2 : ℝ) * blkFourierWeight B 0 else 0 := by
      intro ei; split_ifs with h0
      · subst h0; ring
      · ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_blkFourierWeight]
    rw [Finset.sum_eq_single (0 : BitString B)]
    · rw [ite_eq_left rfl, blkFourierWeight_eq, ite_eq_left rfl]
      have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (B + 1))⁻¹ := by positivity
      linarith
    · intro ei _ hne; exact ite_eq_right hne
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hfull_mgf :
      (∑ e : BitString (yzOutBits n), yzFourierWeight n e * (3 / 2 : ℝ) ^ (blockHWBits n e)) ≤
        (5 / 4 : ℝ) ^ n := by
    let eBlk : (Fin n → BitString B) ≃ BitString (yzOutBits n) :=
      { toFun := yzBlockUnpack n
        invFun := yzBlockSlice n
        left_inv := fun xs => funext fun i => yzBlockSlice_yzBlockUnpack n xs i
        right_inv := yzBlockUnpack_yzBlockSlice n }
    have heBlk : ∀ (xs : Fin n → BitString B) (i : Fin n),
        yzBlockSlice n (eBlk xs) i = xs i := yzBlockSlice_yzBlockUnpack n
    rw [← eBlk.sum_comp]
    have hfac : ∀ xs : Fin n → BitString B,
        yzFourierWeight n (eBlk xs) * (3 / 2 : ℝ) ^ (blockHWBits n (eBlk xs)) =
          ∏ i : Fin n, blkFourierWeight B (xs i) * (if xs i = 0 then (1 : ℝ) else 3 / 2) := by
      intro xs
      rw [Finset.prod_mul_distrib]
      congr 1
      · rw [yzFourierWeight_eq]
        refine Finset.prod_congr rfl fun i _ => by rw [heBlk]
      · rw [blockHWBits_eq_card_slice_ne_zero]
        have h1 : (∏ i : Fin n, if xs i = 0 then (1 : ℝ) else 3 / 2) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin n => xs i ≠ 0), (3 / 2 : ℝ) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => xs i ≠ 0)]
          have ha : (∏ i ∈ Finset.univ.filter (fun i : Fin n => xs i ≠ 0),
              if xs i = 0 then (1 : ℝ) else 3 / 2) =
              ∏ _i ∈ Finset.univ.filter (fun i : Fin n => xs i ≠ 0), (3 / 2 : ℝ) :=
            Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2
          have hb : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬xs i ≠ 0),
              if xs i = 0 then (1 : ℝ) else 3 / 2) = 1 :=
            Finset.prod_eq_one fun i hi =>
              ite_eq_left (not_not.mp (Finset.mem_filter.mp hi).2)
          rw [ha, hb, mul_one]
        rw [h1, Finset.prod_const]
        congr 1; congr 1; ext i; simp [heBlk]
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (ei : BitString B) =>
      blkFourierWeight B ei * if ei = 0 then (1 : ℝ) else 3 / 2)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun ei _ =>
      mul_nonneg (blkFourierWeight_nonneg B ei) (by split_ifs <;> norm_num)) hblk_mgf n
  have hmarkov :
      (3 / 2 : ℝ) ^ (3 * (n / 5)) *
        (∑ e ∈ Finset.univ.filter (fun e : BitString (yzOutBits n) =>
            3 * n / 5 < blockHWBits n e),
          yzFourierWeight n e) ≤ (5 / 4 : ℝ) ^ n := by
    rw [Finset.mul_sum]
    calc (∑ e ∈ Finset.univ.filter (fun e => 3 * n / 5 < blockHWBits n e),
            (3 / 2 : ℝ) ^ (3 * (n / 5)) * yzFourierWeight n e)
        ≤ ∑ e ∈ Finset.univ.filter (fun e => 3 * n / 5 < blockHWBits n e),
            yzFourierWeight n e * (3 / 2 : ℝ) ^ (blockHWBits n e) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hgt : 3 * n / 5 < blockHWBits n e := (Finset.mem_filter.mp he).2
          have hle : 3 * (n / 5) ≤ blockHWBits n e := by omega
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hle)
            (yzFourierWeight_nonneg n e)
      _ ≤ ∑ e : BitString (yzOutBits n),
            yzFourierWeight n e * (3 / 2 : ℝ) ^ (blockHWBits n e) :=
          Finset.sum_le_univ_sum_of_nonneg fun e =>
            mul_nonneg (yzFourierWeight_nonneg n e) (by positivity)
      _ ≤ (5 / 4 : ℝ) ^ n := hfull_mgf
  have hpos : (0 : ℝ) < (3 / 2 : ℝ) ^ (3 * (n / 5)) := by positivity
  have hdiv : (∑ e ∈ Finset.univ.filter (fun e => 3 * n / 5 < blockHWBits n e),
      yzFourierWeight n e) ≤ (5 / 4 : ℝ) ^ n / (3 / 2 : ℝ) ^ (3 * (n / 5)) :=
    (le_div_iff₀' hpos).mpr hmarkov
  have hsplit_n : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  have hmod_le : n % 5 ≤ 4 := by omega
  have h54_rem : (5 / 4 : ℝ) ^ (n % 5) ≤ 3 := by
    calc (5 / 4 : ℝ) ^ (n % 5) ≤ (5 / 4 : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5 / 4) hmod_le
      _ ≤ 3 := by norm_num
  have hratio : (5 / 4 : ℝ) ^ n / (3 / 2 : ℝ) ^ (3 * (n / 5)) =
      (5 / 4 : ℝ) ^ (n % 5) * (3125 / 3456 : ℝ) ^ (n / 5) := by
    rw [show (5 / 4 : ℝ) ^ n = (5 / 4 : ℝ) ^ (5 * (n / 5) + n % 5) from congrArg _ hsplit_n,
      pow_add, mul_comm ((5 / 4 : ℝ) ^ (5 * (n / 5))), mul_div_assoc, pow_mul, pow_mul, ← div_pow]
    congr 1; congr 1; norm_num
  have h7 : (3125 / 3456 : ℝ) ^ 7 ≤ (2 : ℝ)⁻¹ := by norm_num
  have hq : 7 * (n / 35) ≤ n / 5 := by omega
  have hdecay : (3125 / 3456 : ℝ) ^ (n / 5) ≤ ((2 : ℝ) ^ (n / 35))⁻¹ := by
    calc (3125 / 3456 : ℝ) ^ (n / 5)
        ≤ (3125 / 3456 : ℝ) ^ (7 * (n / 35)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
      _ = ((3125 / 3456 : ℝ) ^ 7) ^ (n / 35) := by rw [pow_mul]
      _ ≤ ((2 : ℝ)⁻¹) ^ (n / 35) := pow_le_pow_left₀ (by norm_num) h7 _
      _ = ((2 : ℝ) ^ (n / 35))⁻¹ := inv_pow 2 (n / 35)
  calc (∑ e ∈ Finset.univ.filter (fun e => 3 * n / 5 < blockHWBits n e), yzFourierWeight n e)
      ≤ (5 / 4 : ℝ) ^ (n % 5) * (3125 / 3456 : ℝ) ^ (n / 5) := hratio ▸ hdiv
    _ ≤ 3 * ((2 : ℝ) ^ (n / 35))⁻¹ :=
        mul_le_mul h54_rem hdecay (by positivity) (by norm_num)

/-- Piece B: probability mass of errors colliding with a nonzero dual codeword within block
Hamming radius `3 * n / 5` is at most `2^{-n}` for all `n ≥ 8`. -/
private theorem sum_bad_collision_le {n : ℕ} (hn : 8 ≤ n) :
    (∑ e ∈ Finset.univ.filter (fun e : BitString (yzOutBits n) =>
        blockHWBits n e ≤ 3 * n / 5 ∧
          ∃ v ∈ yzDualCode n, v ≠ 0 ∧ blockHWBits n (e + v) ≤ 3 * n / 5),
      yzFourierWeight n e) ≤ ((2 : ℝ) ^ n)⁻¹ := by
  classical
  let B := yzBlockBits n
  let K := yzDualBits n
  have hmatch_le (v : BitString (yzOutBits n)) (S : Finset (Fin n))
      (hSv : ∀ i ∈ S, yzBlockSlice n v i ≠ 0) (hSc : n / 4 ≤ S.card) :
      (∑ e ∈ Finset.univ.filter (fun e : BitString (yzOutBits n) =>
          ∀ i ∈ S, yzBlockSlice n e i = yzBlockSlice n v i),
        yzFourierWeight n e) ≤ ((2 : ℝ) ^ (B + 1))⁻¹ ^ (n / 4) := by
    let eBlk : (Fin n → BitString B) ≃ BitString (yzOutBits n) :=
      { toFun := yzBlockUnpack n
        invFun := yzBlockSlice n
        left_inv := fun xs => funext fun i => yzBlockSlice_yzBlockUnpack n xs i
        right_inv := yzBlockUnpack_yzBlockSlice n }
    have heBlk : ∀ (xs : Fin n → BitString B) (i : Fin n),
        yzBlockSlice n (eBlk xs) i = xs i := yzBlockSlice_yzBlockUnpack n
    rw [Finset.sum_filter, ← eBlk.sum_comp]
    have hfac : ∀ xs : Fin n → BitString B,
        (if ∀ i ∈ S, yzBlockSlice n (eBlk xs) i = yzBlockSlice n v i then
          yzFourierWeight n (eBlk xs) else 0) =
        ∏ i : Fin n,
          if i ∈ S then (if xs i = yzBlockSlice n v i then blkFourierWeight B (xs i) else 0)
          else blkFourierWeight B (xs i) := by
      intro xs
      simp_rw [heBlk]
      by_cases hcond : ∀ i ∈ S, xs i = yzBlockSlice n v i
      · rw [ite_eq_left hcond, yzFourierWeight_eq]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [heBlk]
        by_cases hi : i ∈ S
        · simp [hi, hcond i hi, B]
        · simp [hi, B]
      · rw [ite_eq_right hcond]
        push Not at hcond
        obtain ⟨i, hiS, hne⟩ := hcond
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiS, hne])
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (i : Fin n) (ei : BitString B) =>
      if i ∈ S then (if ei = yzBlockSlice n v i then blkFourierWeight B ei else 0)
      else blkFourierWeight B ei)]
    have hterm : ∀ i : Fin n,
        (∑ ei : BitString B,
          if i ∈ S then (if ei = yzBlockSlice n v i then blkFourierWeight B ei else 0)
          else blkFourierWeight B ei) =
        if i ∈ S then ((2 : ℝ) ^ (B + 1))⁻¹ else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single (yzBlockSlice n v i)]
        · rw [ite_eq_left rfl, blkFourierWeight_eq]
          exact ite_eq_right (hSv i hi)
        · intro ei _ hne; exact ite_eq_right hne
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [hi, ↓reduceIte, sum_blkFourierWeight]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
    rw [hfilt]
    exact pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) hSc
  let goodPair (v : BitString (yzOutBits n)) (S : Finset (Fin n)) : Prop :=
    (∀ i ∈ S, yzBlockSlice n v i ≠ 0) ∧ n / 4 ≤ S.card
  have hcover :
      (Finset.univ.filter fun e : BitString (yzOutBits n) =>
        blockHWBits n e ≤ 3 * n / 5 ∧
          ∃ v ∈ yzDualCode n, v ≠ 0 ∧ blockHWBits n (e + v) ≤ 3 * n / 5) ⊆
      (yzDualCode n).biUnion fun v =>
        (Finset.univ.filter (goodPair v)).biUnion fun S =>
          Finset.univ.filter fun e => ∀ i ∈ S, yzBlockSlice n e i = yzBlockSlice n v i := by
    intro e he
    obtain ⟨_, v, hv, hv0, hev⟩ := (Finset.mem_filter.mp he).2
    let S : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n =>
        yzBlockSlice n v i ≠ 0 ∧ yzBlockSlice n e i = yzBlockSlice n v i
    have hSv : ∀ i ∈ S, yzBlockSlice n v i ≠ 0 := fun i hi => (Finset.mem_filter.mp hi).2.1
    have hv_hw : n - n / 8 ≤ blockHWBits n v := blockHWBits_yzDualCode_ge (by omega) hv hv0
    have hsub_supp :
        (Finset.univ.filter fun i : Fin n => yzBlockSlice n v i ≠ 0) ⊆
          S ∪ Finset.univ.filter (fun i : Fin n => yzBlockSlice n (e + v) i ≠ 0) := by
      intro i hi
      have hvi : yzBlockSlice n v i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_union]
      by_cases heq : yzBlockSlice n e i = yzBlockSlice n v i
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi, heq⟩)
      · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h0 => heq ?_⟩)
        funext k
        have hk := congrFun h0 k
        have hblk : ∀ w : BitString (yzOutBits n),
            w (yzOutIdxEquiv n (i, k)) = yzBlockSlice n w i k := fun w =>
          (yzBlockSlice_apply n w i k).symm
        rw [yzBlockSlice_apply, Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor,
          hblk e, hblk v] at hk
        cases h1 : yzBlockSlice n e i k <;> cases h2 : yzBlockSlice n v i k <;> simp_all
    have hcard_le : blockHWBits n v ≤ S.card + blockHWBits n (e + v) := by
      rw [blockHWBits_eq_card_slice_ne_zero n v, blockHWBits_eq_card_slice_ne_zero n (e + v)]
      exact (Finset.card_le_card hsub_supp).trans (Finset.card_union_le _ _)
    have hSc : n / 4 ≤ S.card := by omega
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_biUnion.mpr ⟨S,
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSv, hSc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun i hi => (Finset.mem_filter.mp hi).2.2⟩⟩⟩
  have hsum_union :
      (∑ e ∈ Finset.univ.filter (fun e : BitString (yzOutBits n) =>
          blockHWBits n e ≤ 3 * n / 5 ∧
            ∃ v ∈ yzDualCode n, v ≠ 0 ∧ blockHWBits n (e + v) ≤ 3 * n / 5),
        yzFourierWeight n e) ≤
      (2 : ℝ) ^ K * (2 : ℝ) ^ n * ((2 : ℝ) ^ (B + 1))⁻¹ ^ (n / 4) := by
    calc (∑ e ∈ Finset.univ.filter _, yzFourierWeight n e)
        ≤ ∑ e ∈ (yzDualCode n).biUnion (fun v =>
            (Finset.univ.filter (goodPair v)).biUnion fun S =>
              Finset.univ.filter fun e => ∀ i ∈ S, yzBlockSlice n e i = yzBlockSlice n v i),
            yzFourierWeight n e :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun e _ _ => yzFourierWeight_nonneg n e
      _ ≤ ∑ v ∈ yzDualCode n, ∑ e ∈ (Finset.univ.filter (goodPair v)).biUnion (fun S =>
            Finset.univ.filter fun e => ∀ i ∈ S, yzBlockSlice n e i = yzBlockSlice n v i),
            yzFourierWeight n e :=
          sum_biUnion_le_sum _ _ fun e => yzFourierWeight_nonneg n e
      _ ≤ ∑ v ∈ yzDualCode n, ∑ S ∈ Finset.univ.filter (goodPair v),
            ∑ e ∈ Finset.univ.filter
              (fun e => ∀ i ∈ S, yzBlockSlice n e i = yzBlockSlice n v i),
              yzFourierWeight n e :=
          Finset.sum_le_sum fun v _ =>
            sum_biUnion_le_sum _ _ fun e => yzFourierWeight_nonneg n e
      _ ≤ ∑ _v ∈ yzDualCode n, ∑ _S ∈ Finset.univ.filter (goodPair _v),
            ((2 : ℝ) ^ (B + 1))⁻¹ ^ (n / 4) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun S hS =>
            let hg := (Finset.mem_filter.mp hS).2
            hmatch_le v S hg.1 hg.2
      _ ≤ ∑ _v ∈ yzDualCode n, (2 : ℝ) ^ n * ((2 : ℝ) ^ (B + 1))⁻¹ ^ (n / 4) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.univ.filter (goodPair v)).card ≤ 2 ^ n := by
            calc (Finset.univ.filter (goodPair v)).card ≤ Fintype.card (Finset (Fin n)) :=
                  Finset.card_filter_le _ _
              _ = 2 ^ n := by simp
          exact_mod_cast hcard
      _ = (2 : ℝ) ^ K * (2 : ℝ) ^ n * ((2 : ℝ) ^ (B + 1))⁻¹ ^ (n / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_yzDualCode, Nat.cast_pow, Nat.cast_ofNat,
            mul_assoc]
  have hexp : K + 2 * n ≤ (B + 1) * (n / 4) := by
    have hw : 2 ≤ yzFieldDeg n := yzFieldDeg_ge_two n
    have hK : K = 4 * n ^ 2 * yzFieldDeg n := by dsimp only [K]; rw [yzDualBits_eq, yzDualDim_eq]
    have hB : B = 32 * n * yzFieldDeg n := by dsimp only [B]; rw [yzBlockBits_eq, yzFolding_eq]
    have hq : 5 * n ≤ 32 * (n / 4) := by omega
    have h1 : 5 * n ^ 2 * yzFieldDeg n ≤ B * (n / 4) := by
      rw [hB]
      calc 5 * n ^ 2 * yzFieldDeg n = (5 * n) * (n * yzFieldDeg n) := by ring
        _ ≤ (32 * (n / 4)) * (n * yzFieldDeg n) := Nat.mul_le_mul_right _ hq
        _ = 32 * n * yzFieldDeg n * (n / 4) := by ring
    have h2 : 2 * n ≤ n ^ 2 * yzFieldDeg n := by nlinarith
    have h3 : B * (n / 4) ≤ (B + 1) * (n / 4) := Nat.mul_le_mul_right _ (Nat.le_succ B)
    calc K + 2 * n = 4 * n ^ 2 * yzFieldDeg n + 2 * n := by rw [hK]
      _ ≤ 4 * n ^ 2 * yzFieldDeg n + n ^ 2 * yzFieldDeg n := Nat.add_le_add_left h2 _
      _ = 5 * n ^ 2 * yzFieldDeg n := by ring
      _ ≤ B * (n / 4) := h1
      _ ≤ (B + 1) * (n / 4) := h3
  calc (∑ e ∈ Finset.univ.filter _, yzFourierWeight n e)
      ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ n * ((2 : ℝ) ^ (B + 1))⁻¹ ^ (n / 4) := hsum_union
    _ ≤ ((2 : ℝ) ^ n)⁻¹ := by
        rw [inv_pow, ← pow_mul, ← pow_add, mul_inv_le_iff₀ (by positivity),
          le_inv_mul_iff₀ (by positivity), ← pow_add]
        have hsum_exp : n + (K + n) ≤ (B + 1) * (n / 4) := by omega
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsum_exp

/-- Combined bad-error Fourier mass bound: for `n ≥ 8`, `∑_{e ∉ Good} P(e) ≤ 4 · 2^{-⌊n/35⌋}`. -/
private theorem sum_not_yzGoodError_le {n : ℕ} (hn : 8 ≤ n) [DecidablePred (yzGoodError n)] :
    (∑ e ∈ Finset.univ.filter (fun e : BitString (yzOutBits n) => ¬yzGoodError n e),
      yzFourierWeight n e) ≤ 4 * ((2 : ℝ) ^ (n / 35))⁻¹ := by
  classical
  let A := Finset.univ.filter (fun e : BitString (yzOutBits n) => 3 * n / 5 < blockHWBits n e)
  let C := Finset.univ.filter (fun e : BitString (yzOutBits n) =>
    blockHWBits n e ≤ 3 * n / 5 ∧
      ∃ v ∈ yzDualCode n, v ≠ 0 ∧ blockHWBits n (e + v) ≤ 3 * n / 5)
  have hsub :
      Finset.univ.filter (fun e : BitString (yzOutBits n) => ¬yzGoodError n e) ⊆ A ∪ C := by
    intro e he
    have hng : ¬yzGoodError n e := (Finset.mem_filter.mp he).2
    rw [Finset.mem_union]
    by_cases hgt : 3 * n / 5 < blockHWBits n e
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hgt⟩)
    · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ e, not_lt.mp hgt, ?_⟩)
      by_contra hno; push Not at hno
      exact hng ((yzGoodError_iff n e).mpr ⟨not_lt.mp hgt, hno⟩)
  have h1 : (∑ e ∈ Finset.univ.filter (fun e => ¬yzGoodError n e), yzFourierWeight n e) ≤
      (∑ e ∈ A, yzFourierWeight n e) + ∑ e ∈ C, yzFourierWeight n e := by
    calc (∑ e ∈ Finset.univ.filter (fun e => ¬yzGoodError n e), yzFourierWeight n e)
        ≤ ∑ e ∈ A ∪ C, yzFourierWeight n e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => yzFourierWeight_nonneg n e
      _ ≤ (∑ e ∈ A, yzFourierWeight n e) + ∑ e ∈ C, yzFourierWeight n e :=
          sum_union_le_add A C fun e => yzFourierWeight_nonneg n e
  have hA := sum_bad_weight_le n
  have hC := sum_bad_collision_le hn
  have hmono : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ (n / 35))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self n 35))
  linarith

/-! ### 3. Output readouts, target unit state, and Theorem `thm:YZ quantum easiness` -/

/-- General `M`-bit prefix readout `[0, M)` of a state register of width `yzSampWidth n ℓ`. -/
noncomputable def yzPrefixReadout (n ℓ M : ℕ) (hM : M ≤ yzSampWidth n ℓ) :
    (Fin (yzSampWidth n ℓ) → Bool) → BitString M :=
  fun y i => y (Fin.castLEEmb hM i)

theorem yzPrefixReadout_apply (n ℓ M : ℕ) (hM : M ≤ yzSampWidth n ℓ)
    (y : Fin (yzSampWidth n ℓ) → Bool) (i : Fin M) :
    yzPrefixReadout n ℓ M hM y i = y (Fin.castLEEmb hM i) := by
  rfl

/-- Zero-padding of `BitString (yzOutBits n)` to `BitString M`. -/
def yzPadBits (n M : ℕ) (z : BitString (yzOutBits n)) : BitString M :=
  fun i => if h : i.val < yzOutBits n then z ⟨i.val, h⟩ else false

theorem yzPadBits_apply_lt (n M : ℕ) (z : BitString (yzOutBits n))
    (i : Fin M) (hi : i.val < yzOutBits n) :
    yzPadBits n M z i = z ⟨i.val, hi⟩ := by
  simp [yzPadBits, hi]

theorem yzPadBits_apply_ge (n M : ℕ) (z : BitString (yzOutBits n))
    (i : Fin M) (hi : yzOutBits n ≤ i.val) :
    yzPadBits n M z i = false := by
  simp [yzPadBits, not_lt.mpr hi]

theorem yzPadBits_injective {n M : ℕ} (hN : yzOutBits n ≤ M) :
    Function.Injective (yzPadBits n M) := fun z₁ z₂ heq => by
  funext k
  have hk := congrFun heq ⟨k.val, lt_of_lt_of_le k.isLt hN⟩
  rw [yzPadBits_apply_lt n M z₁ ⟨k.val, lt_of_lt_of_le k.isLt hN⟩ k.isLt,
    yzPadBits_apply_lt n M z₂ ⟨k.val, lt_of_lt_of_le k.isLt hN⟩ k.isLt] at hk
  exact hk

theorem yzPadBits_self (n : ℕ) : yzPadBits n (yzOutBits n) = id := by
  funext z k
  simp [yzPadBits_apply_lt n (yzOutBits n) z k k.isLt]

theorem yzPrefixReadout_yzSampOutPack (n ℓ M : ℕ)
    (hM : M ≤ yzSampWidth n ℓ) (z : BitString (yzOutBits n)) :
    yzPrefixReadout n ℓ M hM (yzSampOutPack n ℓ z) = yzPadBits n M z := by
  funext i
  dsimp only [yzPrefixReadout]
  by_cases hi : i.val < yzOutBits n
  · rw [yzPadBits_apply_lt n M z i hi]
    exact yzSampOutPack_lt n ℓ z _ hi
  · rw [yzPadBits_apply_ge n M z i (not_lt.mp hi)]
    exact yzSampOutPack_ge n ℓ z _ (not_lt.mp hi)

/-- `BitString (yzOutBits n)` readout of the declared output prefix `[0, yzOutBits n)` of
`yzQuantumSampler`. -/
noncomputable def yzOutPrefix (n : ℕ) : (Fin (yzSampWidth n 0) → Bool) → BitString (yzOutBits n) :=
  yzPrefixReadout n 0 (yzOutBits n) (yzQuantumSampler.wellFormed n 0).output_le

theorem yzOutPrefix_yzSampOutPack (n : ℕ) (z : BitString (yzOutBits n)) :
    yzOutPrefix n (yzSampOutPack n 0 z) = z := by
  have h := yzPrefixReadout_yzSampOutPack n 0 (yzOutBits n)
    (yzQuantumSampler.wellFormed n 0).output_le z
  simpa [yzOutPrefix, yzPadBits_self] using h

/-- Normalized uniform quantum superposition over `nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)`
with global phase `(-1)^n` matching `targetScaledState`. -/
private noncomputable def targetUnitState (n ℓ : ℕ)
    (O_bool : BitString (yzSymBits n) → Bool) : Qubits (yzSampWidth n ℓ) :=
  let C_O := nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)
  let invSqrt : ℝ := (-1 : ℝ) ^ n * (Real.sqrt (C_O.card : ℝ))⁻¹
  ∑ c ∈ C_O, (invSqrt : ℂ) • ket (yzSampOutPack n ℓ (yzCodewordEquiv n c))

private theorem norm_targetUnitState {n : ℕ} (ℓ : ℕ) (O_bool : BitString (yzSymBits n) → Bool)
    (hC : (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)).Nonempty) :
    ‖targetUnitState n ℓ O_bool‖ = 1 := by
  classical
  set C_O := nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)
  have hpos : (0 : ℝ) < (C_O.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
  have hrew : targetUnitState n ℓ O_bool =
      ∑ c : Fin n → Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n),
        ((if c ∈ C_O then (-1 : ℝ) ^ n * (Real.sqrt (C_O.card : ℝ))⁻¹ else 0 : ℝ) : ℂ) •
          ket (yzSampOutPack n ℓ (yzCodewordEquiv n c)) := by
    symm
    have hite : ∀ c : Fin n → Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n),
        ((if c ∈ C_O then (-1 : ℝ) ^ n * (Real.sqrt (C_O.card : ℝ))⁻¹ else 0 : ℝ) : ℂ) •
          ket (yzSampOutPack n ℓ (yzCodewordEquiv n c)) =
        if c ∈ C_O then
          (((-1 : ℝ) ^ n * (Real.sqrt (C_O.card : ℝ))⁻¹ : ℝ) : ℂ) •
            ket (yzSampOutPack n ℓ (yzCodewordEquiv n c))
        else 0 := fun c => by split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun c => c ∈ C_O) = C_O := by ext c; simp
    rw [hf]
    rfl
  have hinj : Function.Injective fun c => yzSampOutPack n ℓ (yzCodewordEquiv n c) :=
    (yzSampOutPack_injective n ℓ).comp (yzCodewordEquiv n).injective
  have hsq : ‖targetUnitState n ℓ O_bool‖ ^ 2 = 1 := by
    rw [hrew, norm_sq_sum_real_smul_ket _ hinj]
    have ht : ∀ c,
        (if c ∈ C_O then (-1 : ℝ) ^ n * (Real.sqrt (C_O.card : ℝ))⁻¹ else 0) ^ 2 =
          if c ∈ C_O then ((C_O.card : ℝ))⁻¹ else 0 := by
      intro c
      split_ifs
      · rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul, inv_pow,
          Real.sq_sqrt hpos.le]
      · ring
    simp_rw [ht, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun c => c ∈ C_O) = C_O := by ext c; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (targetUnitState n ℓ O_bool)]

private theorem targetScaledState_eq_smul_unit {n : ℕ} (ℓ : ℕ)
    (O_bool : BitString (yzSymBits n) → Bool)
    (hC : (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)).Nonempty) :
    let C_O := nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)
    let r : ℝ := Real.sqrt (C_O.card : ℝ) * (Real.sqrt 2) ^ (yzDualBits n + n) *
      (Real.sqrt 2)⁻¹ ^ (yzOutBits n)
    0 ≤ r ∧ targetScaledState n ℓ O_bool = (r : ℂ) • targetUnitState n ℓ O_bool := by
  set C_O := nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)
  have hpos : (0 : ℝ) < (C_O.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
  have hs_ne : Real.sqrt (C_O.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨by positivity, ?_⟩
  rw [targetScaledState_eq]
  dsimp only [targetUnitState]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul, targetAmp_eq]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp [hs_ne]
  ring

private theorem measureOut_targetUnitState_prefix {n : ℕ} (ℓ M : ℕ)
    (hN : yzOutBits n ≤ M) (hM : M ≤ yzSampWidth n ℓ)
    (O_bool : BitString (yzSymBits n) → Bool)
    (hC : (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)).Nonempty) :
    measureOut (targetUnitState n ℓ O_bool) (norm_targetUnitState ℓ O_bool hC)
        (yzPrefixReadout n ℓ M hM) =
      (uniformFinsetPMF (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)) hC).map
        (yzPadBits n M ∘ yzCodewordEquiv n) := by
  classical
  let C_O := nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)
  have hpos : (0 : ℝ) < (C_O.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
  have hinj_pad : Function.Injective (yzPadBits n M ∘ yzCodewordEquiv n) :=
    (yzPadBits_injective hN).comp (yzCodewordEquiv n).injective
  ext w
  rw [measureOut_apply, PMF.map_apply]
  have hRHS : (∑' c, if w = (yzPadBits n M ∘ yzCodewordEquiv n) c then
      uniformFinsetPMF C_O hC c else 0) =
      if ∃ c ∈ C_O, w = yzPadBits n M (yzCodewordEquiv n c) then
        ((C_O.card : ENNReal))⁻¹
      else 0 := by
    by_cases hex : ∃ c ∈ C_O, w = yzPadBits n M (yzCodewordEquiv n c)
    · rw [ite_eq_left hex]
      obtain ⟨c₀, hc₀, rfl⟩ := hex
      rw [tsum_eq_single c₀]
      · simp only [Function.comp_apply, ↓reduceIte,
          Cslib.Probability.PMF.uniformOfFinset_apply, hc₀]
      · intro c hne
        have hnw : yzPadBits n M (yzCodewordEquiv n c₀) ≠
            (yzPadBits n M ∘ yzCodewordEquiv n) c := fun heq => hne (hinj_pad heq).symm
        exact ite_eq_right hnw
    · rw [ite_eq_right hex]
      have hzero : ∀ c, (if w = (yzPadBits n M ∘ yzCodewordEquiv n) c then
          uniformFinsetPMF C_O hC c else 0) = 0 := fun c => by
        by_cases heq : w = (yzPadBits n M ∘ yzCodewordEquiv n) c
        · rw [ite_eq_left heq]
          have hnc : c ∉ C_O := fun hc => hex ⟨c, hc, heq⟩
          simp [Cslib.Probability.PMF.uniformOfFinset_apply, hnc]
        · exact ite_eq_right heq
      simp_rw [hzero, tsum_zero]
  refine Eq.trans ?_ (hRHS.symm.trans (tsum_congr fun c => by split_ifs <;> rfl))
  have hamp : ∀ y : Fin (yzSampWidth n ℓ) → Bool,
      measure (targetUnitState n ℓ O_bool) (norm_targetUnitState ℓ O_bool hC) y =
        if ∃ c ∈ C_O, y = yzSampOutPack n ℓ (yzCodewordEquiv n c) then
          ((C_O.card : ENNReal))⁻¹
        else 0 := by
    intro y
    rw [measure_apply]
    have hval : (targetUnitState n ℓ O_bool).ofLp y =
        ∑ c ∈ C_O, if y = yzSampOutPack n ℓ (yzCodewordEquiv n c) then
          (((-1 : ℝ) ^ n * (Real.sqrt (C_O.card : ℝ))⁻¹ : ℝ) : ℂ)
        else 0 := by
      dsimp only [targetUnitState]; simp [Finset.sum_apply, C_O]
    rw [hval]
    by_cases hex : ∃ c ∈ C_O, y = yzSampOutPack n ℓ (yzCodewordEquiv n c)
    · rw [ite_eq_left hex]
      obtain ⟨c₀, hc₀, rfl⟩ := hex
      rw [Finset.sum_eq_single c₀]
      · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
          Real.sq_sqrt hpos.le]
        rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul,
          ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
      · intro c _ hne
        have hny : yzSampOutPack n ℓ (yzCodewordEquiv n c₀) ≠
            yzSampOutPack n ℓ (yzCodewordEquiv n c) := fun heq =>
          hne ((yzCodewordEquiv n).injective (yzSampOutPack_injective n ℓ heq)).symm
        simp [hny]
      · intro hm; exact absurd hc₀ hm
    · rw [ite_eq_right hex]
      have h0 : (∑ c ∈ C_O, if y = yzSampOutPack n ℓ (yzCodewordEquiv n c) then
          (((-1 : ℝ) ^ n * (Real.sqrt (C_O.card : ℝ))⁻¹ : ℝ) : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun c hc => ite_eq_right (fun hy => hex ⟨c, hc, hy⟩)
      rw [h0]; simp
  simp_rw [hamp]
  by_cases hex : ∃ c ∈ C_O, w = yzPadBits n M (yzCodewordEquiv n c)
  · rw [ite_eq_left hex]
    obtain ⟨c₀, hc₀, rfl⟩ := hex
    rw [Finset.sum_eq_single (yzSampOutPack n ℓ (yzCodewordEquiv n c₀))]
    · have hex' : ∃ c ∈ C_O,
          yzSampOutPack n ℓ (yzCodewordEquiv n c₀) = yzSampOutPack n ℓ (yzCodewordEquiv n c) :=
        ⟨c₀, hc₀, rfl⟩
      simp [yzPrefixReadout_yzSampOutPack n ℓ M hM, hex']
    · intro y _ hne
      by_cases hpre : yzPadBits n M (yzCodewordEquiv n c₀) = yzPrefixReadout n ℓ M hM y
      · rw [ite_eq_left hpre]
        refine ite_eq_right ?_
        rintro ⟨c, _, rfl⟩
        rw [yzPrefixReadout_yzSampOutPack n ℓ M hM] at hpre
        exact hne (by rw [yzPadBits_injective hN hpre])
      · exact ite_eq_right hpre
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right hex]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hpre : w = yzPrefixReadout n ℓ M hM y
    · rw [ite_eq_left hpre]
      refine ite_eq_right ?_
      rintro ⟨c, hc, rfl⟩
      rw [yzPrefixReadout_yzSampOutPack n ℓ M hM] at hpre
      exact hex ⟨c, hc, hpre⟩
    · exact ite_eq_right hpre

/-- Combined expected L² error for any family of states equal to `U_post (groverState n ℓ H)`:
for all `n ≥ 8`,
`𝔼[‖U_post (groverState n ℓ H) - targetScaledState n ℓ O_bool‖²] ≤ 34 · 2^{-⌊n/35⌋}`. -/
theorem expect_norm_sq_yzSampler_sub_target {n : ℕ} (ℓ : ℕ) (hn : 8 ≤ n) :
    unifExpect (fun O_bool : BitString (yzSymBits n) → Bool =>
      ‖Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) (yzPostStageCodes n ℓ))
          (groverState n ℓ (yzBlockOracle n O_bool)) -
        targetScaledState n ℓ O_bool‖ ^ 2) ≤
      34 * ((2 : ℝ) ^ (n / 35))⁻¹ := by
  classical
  let U := Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) (yzPostStageCodes n ℓ))
  have hpointwise : ∀ O_bool : BitString (yzSymBits n) → Bool,
      ‖U (groverState n ℓ (yzBlockOracle n O_bool)) - targetScaledState n ℓ O_bool‖ ^ 2 ≤
        2 * ‖groverState n ℓ (yzBlockOracle n O_bool) -
            idealState n ℓ (yzBlockOracle n O_bool)‖ ^ 2 +
          2 * ‖U (idealState n ℓ (yzBlockOracle n O_bool)) -
            targetScaledState n ℓ O_bool‖ ^ 2 := by
    intro O_bool
    have hsplit : U (groverState n ℓ (yzBlockOracle n O_bool)) - targetScaledState n ℓ O_bool =
        U (groverState n ℓ (yzBlockOracle n O_bool) - idealState n ℓ (yzBlockOracle n O_bool)) +
          (U (idealState n ℓ (yzBlockOracle n O_bool)) - targetScaledState n ℓ O_bool) := by
      rw [map_sub]; abel
    rw [hsplit]
    have htri : ‖U (groverState n ℓ (yzBlockOracle n O_bool) -
            idealState n ℓ (yzBlockOracle n O_bool)) +
          (U (idealState n ℓ (yzBlockOracle n O_bool)) - targetScaledState n ℓ O_bool)‖ ≤
        ‖groverState n ℓ (yzBlockOracle n O_bool) - idealState n ℓ (yzBlockOracle n O_bool)‖ +
          ‖U (idealState n ℓ (yzBlockOracle n O_bool)) - targetScaledState n ℓ O_bool‖ := by
      calc _ ≤ ‖U (groverState n ℓ (yzBlockOracle n O_bool) -
                idealState n ℓ (yzBlockOracle n O_bool))‖ +
              ‖U (idealState n ℓ (yzBlockOracle n O_bool)) - targetScaledState n ℓ O_bool‖ :=
            norm_add_le _ _
        _ = _ := by rw [U.norm_map]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖groverState n ℓ (yzBlockOracle n O_bool) -
      idealState n ℓ (yzBlockOracle n O_bool)‖ -
      ‖U (idealState n ℓ (yzBlockOracle n O_bool)) - targetScaledState n ℓ O_bool‖)]
  have hE1 : unifExpect (fun O_bool : BitString (yzSymBits n) → Bool =>
      ‖groverState n ℓ (yzBlockOracle n O_bool) - idealState n ℓ (yzBlockOracle n O_bool)‖ ^ 2) ≤
      ((2 : ℝ) ^ (n / 35))⁻¹ := by
    rw [unifExpect_yzBlockOracle n (fun H => ‖groverState n ℓ H - idealState n ℓ H‖ ^ 2)]
    refine (expect_norm_sq_grover_sub_ideal n ℓ).trans ?_
    have hB_ge : 2 * n ≤ yzBlockBits n := by
      have hw := yzFieldDeg_ge_two n
      rw [yzBlockBits_eq, yzFolding_eq]; nlinarith
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ (n / 35) ≤ (2 : ℝ) ^ yzBlockBits n := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hn_le (by positivity)).trans (by simpa [mul_comm] using hpow)
  have hE2 := (expect_norm_sq_post_sub_target ℓ (by omega : 1 ≤ n)).trans
    (mul_le_mul_of_nonneg_left (sum_not_yzGoodError_le hn) (by norm_num))
  calc unifExpect (fun O_bool =>
          ‖U (groverState n ℓ (yzBlockOracle n O_bool)) - targetScaledState n ℓ O_bool‖ ^ 2)
      ≤ unifExpect (fun O_bool =>
          2 * ‖groverState n ℓ (yzBlockOracle n O_bool) -
              idealState n ℓ (yzBlockOracle n O_bool)‖ ^ 2 +
            2 * ‖U (idealState n ℓ (yzBlockOracle n O_bool)) -
              targetScaledState n ℓ O_bool‖ ^ 2) :=
        unifExpect_mono hpointwise
    _ = 2 * unifExpect (fun O_bool =>
            ‖groverState n ℓ (yzBlockOracle n O_bool) -
              idealState n ℓ (yzBlockOracle n O_bool)‖ ^ 2) +
          2 * unifExpect (fun O_bool =>
            ‖U (idealState n ℓ (yzBlockOracle n O_bool)) - targetScaledState n ℓ O_bool‖ ^ 2) := by
        rw [unifExpect_add, unifExpect_mul_left, unifExpect_mul_left]
    _ ≤ 2 * ((2 : ℝ) ^ (n / 35))⁻¹ + 2 * (4 * (4 * ((2 : ℝ) ^ (n / 35))⁻¹)) := by
        linarith
    _ = 34 * ((2 : ℝ) ^ (n / 35))⁻¹ := by ring

/-- Parameterized quantum easiness: for any `n ≥ 1120`, width parameter `ℓ`, prefix length
`M ∈ [yzOutBits n, yzSampWidth n ℓ]`, and unit quantum states `runState O_bool` equal to
`U_post (groverState n ℓ (yzBlockOracle n O_bool))`, with probability at least `1 - 2^{-⌊n/140⌋}`
over uniform `O_bool`, `nullCodewords (yzCode n) O` is nonempty and the `M`-bit prefix readout is
within TV distance `2^{-⌊n/140⌋}` of `Unif(nullCodewords (yzCode n) O)` zero-padded to `M` bits. -/
theorem yz_quantum_easiness_general {n : ℕ} (ℓ M : ℕ) (hn : 1120 ≤ n)
    (hN : yzOutBits n ≤ M) (hM : M ≤ yzSampWidth n ℓ)
    (runState : (BitString (yzSymBits n) → Bool) → Qubits (yzSampWidth n ℓ))
    (hnorm : ∀ O_bool, ‖runState O_bool‖ = 1)
    (hrun : ∀ O_bool, runState O_bool =
      Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) (yzPostStageCodes n ℓ))
        (groverState n ℓ (yzBlockOracle n O_bool))) :
    let r := yzSymBits n
    let ε : ℝ := ((2 : ℝ) ^ (n / 140))⁻¹
    @unifProb (BitString r → Bool) _
      (fun O_bool : BitString r → Bool =>
        let O := O_bool ∘ yzSymEnc n
        ∃ hC : (nullCodewords (yzCode n) O).Nonempty,
          tvDist
            (measureOut (runState O_bool) (hnorm O_bool) (yzPrefixReadout n ℓ M hM))
            ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map
              (yzPadBits n M ∘ yzCodewordEquiv n)) ≤ ε)
      (Classical.decPred _) ≥
      1 - ε := by
  classical
  dsimp only
  set q := n / 140
  set ε : ℝ := ((2 : ℝ) ^ q)⁻¹
  set t : ℝ := (ε / 2) ^ 2
  have hq8 : 8 ≤ q := by omega
  have hε_le_one : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have ht_pos : 0 < t := by positivity
  let f : (BitString (yzSymBits n) → Bool) → ℝ := fun O_bool =>
    ‖runState O_bool - targetScaledState n ℓ O_bool‖ ^ 2
  let Good : (BitString (yzSymBits n) → Bool) → Prop := fun O_bool =>
    let O := O_bool ∘ yzSymEnc n
    ∃ hC : (nullCodewords (yzCode n) O).Nonempty,
      tvDist
        (measureOut (runState O_bool) (hnorm O_bool) (yzPrefixReadout n ℓ M hM))
        ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map
          (yzPadBits n M ∘ yzCodewordEquiv n)) ≤ ε
  have hgood_of_lt : ∀ O_bool : BitString (yzSymBits n) → Bool, f O_bool < t → Good O_bool := by
    intro O_bool hlt
    set z := runState O_bool
    have hz_norm : ‖z‖ = 1 := hnorm O_bool
    have hnorm_lt : ‖z - targetScaledState n ℓ O_bool‖ < ε / 2 := by
      have h1 : 0 ≤ ‖z - targetScaledState n ℓ O_bool‖ := norm_nonneg _
      have h2 : 0 ≤ ε / 2 := by positivity
      dsimp only [f, t, z] at hlt ⊢
      nlinarith
    have hC : (nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)).Nonempty := by
      by_contra hempty
      have h0 : nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hempty
      have ht0 : targetScaledState n ℓ O_bool = 0 := by
        rw [targetScaledState_eq, h0, Finset.sum_empty]
      rw [ht0, sub_zero, hz_norm] at hnorm_lt
      linarith
    refine ⟨hC, ?_⟩
    obtain ⟨hr_nn, hscaled⟩ := targetScaledState_eq_smul_unit ℓ O_bool hC
    set u := targetUnitState n ℓ O_bool
    have hu_norm : ‖u‖ = 1 := norm_targetUnitState ℓ O_bool hC
    set r_val : ℝ := Real.sqrt ((nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)).card : ℝ) *
      (Real.sqrt 2) ^ (yzDualBits n + n) * (Real.sqrt 2)⁻¹ ^ (yzOutBits n)
    have hr_norm : ‖targetScaledState n ℓ O_bool‖ = r_val := by
      rw [hscaled, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_nn, hu_norm, mul_one]
    have hrad : |r_val - 1| ≤ ‖z - targetScaledState n ℓ O_bool‖ := by
      rw [← hz_norm, ← hr_norm, abs_sub_comm]
      exact abs_norm_sub_norm_le z (targetScaledState n ℓ O_bool)
    have hzu : ‖z - u‖ ≤ 2 * ‖z - targetScaledState n ℓ O_bool‖ := by
      have hdecomp : z - u = (z - targetScaledState n ℓ O_bool) + (((r_val - 1 : ℝ) : ℂ) • u) := by
        rw [hscaled, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
      calc ‖z - u‖ = ‖(z - targetScaledState n ℓ O_bool) + (((r_val - 1 : ℝ) : ℂ) • u)‖ := by
              rw [hdecomp]
        _ ≤ ‖z - targetScaledState n ℓ O_bool‖ + ‖(((r_val - 1 : ℝ) : ℂ) • u)‖ := norm_add_le _ _
        _ = ‖z - targetScaledState n ℓ O_bool‖ + |r_val - 1| := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
        _ ≤ 2 * ‖z - targetScaledState n ℓ O_bool‖ := by linarith
    rw [← measureOut_targetUnitState_prefix ℓ M hN hM O_bool hC]
    exact (tvDist_measureOut_le_norm z u hz_norm hu_norm (yzPrefixReadout n ℓ M hM)).trans
      (by linarith)
  have hbad_le : unifProb (fun O_bool => ¬Good O_bool) ≤ ε := by
    have hmono : unifProb (fun O_bool => ¬Good O_bool) ≤ unifProb (fun O_bool => t ≤ f O_bool) :=
      unifProb_mono fun O_bool hng => not_lt.mp fun hlt => hng (hgood_of_lt O_bool hlt)
    have hmarkov : unifProb (fun O_bool => t ≤ f O_bool) ≤ unifExpect f / t :=
      unifProb_le_unifExpect_div (fun O_bool => sq_nonneg _) ht_pos
    have hE : unifExpect f ≤ 34 * ((2 : ℝ) ^ (n / 35))⁻¹ := by
      have hfeq : f = fun O_bool =>
          ‖Circuit.eval (Circuit.ofCodes (yzSampWidth n ℓ) (yzPostStageCodes n ℓ))
              (groverState n ℓ (yzBlockOracle n O_bool)) -
            targetScaledState n ℓ O_bool‖ ^ 2 := funext fun O_bool => by
        dsimp only [f]; rw [hrun O_bool]
      rw [hfeq]
      exact expect_norm_sq_yzSampler_sub_target ℓ (by omega : 8 ≤ n)
    have h4q : 4 * q ≤ n / 35 := by omega
    have hpow4 : ((2 : ℝ) ^ (n / 35))⁻¹ ≤ ((2 : ℝ) ^ (4 * q))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h4q)
    have h136 : (136 : ℝ) ≤ (2 : ℝ) ^ q := by
      calc (136 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
        _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq8
    have hdiv_le : 34 * ((2 : ℝ) ^ (4 * q))⁻¹ / t ≤ ε := by
      dsimp only [t, ε]
      have h2q : (2 : ℝ) ^ q ≠ 0 := by positivity
      have h4 : (2 : ℝ) ^ (4 * q) = ((2 : ℝ) ^ q) ^ 4 := by rw [← pow_mul, mul_comm 4 q]
      rw [h4]
      field_simp [h2q]
      nlinarith
    exact hmono.trans (hmarkov.trans ((div_le_div_of_nonneg_right (hE.trans
      (mul_le_mul_of_nonneg_left hpow4 (by norm_num))) ht_pos.le).trans hdiv_le))
  have hcomp : unifProb Good + unifProb (fun O_bool => ¬Good O_bool) = 1 := by
    simp only [unifProb_eq, ← add_div]
    have hnat : (Finset.univ.filter Good).card +
        (Finset.univ.filter fun O_bool => ¬Good O_bool).card =
        Fintype.card (BitString (yzSymBits n) → Bool) := by
      simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := Good)
    have hr : ((Finset.univ.filter Good).card : ℝ) +
        ((Finset.univ.filter fun O_bool => ¬Good O_bool).card : ℝ) =
        (Fintype.card (BitString (yzSymBits n) → Bool) : ℝ) := by exact_mod_cast hnat
    rw [hr, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hGood_ge : 1 - ε ≤ unifProb Good := by linarith
  exact hGood_ge.trans (@unifProb_mono _ _ _ _ _ (Classical.decPred _) fun _ h => h)

/-- Final quantum state of `yzQuantumSampler` on `(n, [])` and oracle `O_bool`, typed directly at
`Qubits (yzSampWidth n 0)`. -/
noncomputable def yzRunState (n : ℕ) (O_bool : BitString (yzSymBits n) → Bool) :
    Qubits (yzSampWidth n 0) :=
  yzQuantumSampler.run n [] (fun (q : Fin (yzSymBits n) → Bool) (_ : Fin 1) => O_bool q)
    (ket (Fin.elim0 : Fin 0 → Bool))

theorem norm_yzRunState (n : ℕ) (O_bool : BitString (yzSymBits n) → Bool) :
    ‖yzRunState n O_bool‖ = 1 := by
  have h := (yzQuantumSampler.run n []
    (fun (q : Fin (yzSymBits n) → Bool) (_ : Fin 1) => O_bool q)).norm_map
    (ket (Fin.elim0 : Fin 0 → Bool))
  exact h.trans (norm_ket Fin.elim0)

/-- **Theorem `thm:YZ quantum easiness`** (`Preliminaries.tex:52-55`), `BitString (yzOutBits n)`
readout form: for every `n ≥ 1120`, with probability at least `1 - 2^{-⌊n/140⌋}` over a uniform
random oracle `O_bool : BitString (yzSymBits n) → Bool`, the solution set
`nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)` is nonempty and the `BitString (yzOutBits n)`
output distribution of the uniform polynomial-size quantum oracle circuit `yzQuantumSampler` is
within TV distance `2^{-⌊n/140⌋}` of `Unif(nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n))`. -/
theorem yz_quantum_easiness {n : ℕ} (hn : 1120 ≤ n) :
    let r := yzSymBits n
    let ε : ℝ := ((2 : ℝ) ^ (n / 140))⁻¹
    @unifProb (BitString r → Bool) _
      (fun O_bool : BitString r → Bool =>
        let O := O_bool ∘ yzSymEnc n
        ∃ hC : (nullCodewords (yzCode n) O).Nonempty,
          tvDist
            (measureOut (yzRunState n O_bool) (norm_yzRunState n O_bool) (yzOutPrefix n))
            ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map (yzCodewordEquiv n)) ≤ ε)
      (Classical.decPred _) ≥
      1 - ε := by
  classical
  have hgen := yz_quantum_easiness_general 0 (yzOutBits n) hn le_rfl
    (yzQuantumSampler.wellFormed n 0).output_le (yzRunState n) (norm_yzRunState n)
    (fun O_bool => (yzQuantumSampler_run_eq (by omega) O_bool).trans
      (by rw [← groverState_eq_stage1]))
  refine hgen.trans (@unifProb_mono _ _ _ _ (Classical.decPred _) (Classical.decPred _)
    fun O_bool h => ?_)
  obtain ⟨hC, htv⟩ := h
  refine ⟨hC, ?_⟩
  simpa only [yzPadBits_self, Function.id_comp, yzOutPrefix] using htv

/-- Exact bridge relating `yzQuantumSampler.output n []` to the `BitString (yzOutBits n)` readout
via `List.ofFn`. -/
theorem yzQuantumSampler_output_eq_map (n : ℕ) (O_bool : BitString (yzSymBits n) → Bool) :
    yzQuantumSampler.output n []
        (fun (q : Fin (yzSymBits n) → Bool) (_ : Fin 1) => O_bool q)
        (ket (Fin.elim0 : Fin 0 → Bool)) (norm_ket Fin.elim0) =
      (measureOut (yzRunState n O_bool) (norm_yzRunState n O_bool) (yzOutPrefix n)).map
        List.ofFn := by
  refine (UniformOracleCircuitFamily.output_eq yzQuantumSampler n []
    (fun (q : Fin (yzSymBits n) → Bool) (_ : Fin 1) => O_bool q)
    (ket (Fin.elim0 : Fin 0 → Bool)) (norm_ket Fin.elim0)).trans ?_
  rw [measureOut_map]
  rfl

/-- **Theorem `thm:YZ quantum easiness`** (`Preliminaries.tex:52-55`) stated directly in terms of
`yzQuantumSampler.output n []` (as `PMF (List Bool)`): with probability at least
`1 - 2^{-⌊n/140⌋}` over a uniform random oracle `O_bool`, `yzQuantumSampler.output n []` is the
`List.ofFn`-pushforward of a distribution on `BitString (yzOutBits n)` within TV distance
`2^{-⌊n/140⌋}` of `Unif(nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n))`. -/
theorem yz_quantum_easiness_output {n : ℕ} (hn : 1120 ≤ n) :
    let r := yzSymBits n
    let ε : ℝ := ((2 : ℝ) ^ (n / 140))⁻¹
    @unifProb (BitString r → Bool) _
      (fun O_bool : BitString r → Bool =>
        let O := O_bool ∘ yzSymEnc n
        ∃ (hC : (nullCodewords (yzCode n) O).Nonempty) (D : PMF (BitString (yzOutBits n))),
          yzQuantumSampler.output n []
              (fun (q : Fin (yzSymBits n) → Bool) (_ : Fin 1) => O_bool q)
              (ket (Fin.elim0 : Fin 0 → Bool)) (norm_ket Fin.elim0) =
            D.map List.ofFn ∧
          tvDist D ((uniformFinsetPMF (nullCodewords (yzCode n) O) hC).map (yzCodewordEquiv n)) ≤
            ε)
      (Classical.decPred _) ≥
      1 - ε := by
  classical
  refine (yz_quantum_easiness hn).trans
    (@unifProb_mono _ _ _ _ (Classical.decPred _) (Classical.decPred _) fun O_bool h => ?_)
  obtain ⟨hC, htv⟩ := h
  exact ⟨hC, _, yzQuantumSampler_output_eq_map n O_bool, htv⟩

end Papers.arxiv_2510_03645
