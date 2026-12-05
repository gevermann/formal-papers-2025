module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcai Liu, Siwei Chen, Zejun Xiang,
   Shasha Zhang, Xiangyong Zeng, "Enhancing Deep Learning-Based Rotational-XOR Attacks on
   Lightweight Block Ciphers Simon32/64 and Simeck32/64", arXiv:2511.06336,
   https://arxiv.org/abs/2511.06336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2511_06336.Defs
import Mathlib.Data.Finset.Powerset

/-!
# Rotational-XOR Propagation, Key Schedules, and Candidate Enumeration

This module proves the algebraic and combinatorial results supporting Sections 2.3, 3, and 6 of
`arXiv:2511.06336`:

- **Deterministic 1-round propagation of half RX-differences (`main.tex:262-266`)**:
  `rxDiff_simonLikeF_of_zero` and `feistelEncryptRoundEquiv_rxDiff_of_halfRX` show that any
  half RX-difference `[λ, Δ_R]` (inactive left branch `Δ_L = 0`) passes through the nonlinear
  Simon/Simeck round function with zero RX-difference deterministically, yielding output
  RX-difference `(Δ_R ⊕ Δ_λ(k, k'), 0)`.
- **Linear vs. nonlinear key schedules (`main.tex:237-238, 595`)**:
  - `simonKeySchedule_rxDiff_eq` and `simonKeySchedule_rxDiff_key_independent` prove that Simon's
    `m = 4` linear key schedule yields round-subkey RX-differences determined uniquely by the
    initial master-key RX-differences and round constants, completely independent of the master
    key itself; `simonKeySchedule_related_subkey_unique` deduces that guessing one round subkey
    uniquely determines its related partner.
  - `simeckKeySchedule_rxDiff_step` and `simeckKeySchedule_rxDiff_not_key_independent` prove
    that Simeck32/64's nonlinear key schedule does *not* have key-independent round-subkey
    RX-differences, even when the master-key RX-difference is identically `(0, 0, 0, 0)` under
    the standard round constant `0xfffd`.
- **Exact half RX-difference enumeration (`main.tex:276, 283`)**:
  `card_halfRXDiffWeightSet` proves `|halfRXDiffWeightSet n w| = (n - 1) * Nat.choose n w`,
  yielding `15 * (C(16, 1) + C(16, 2)) = 2040` candidates and `8160` screening experiments for
  Simon32/64 and Simeck32/64.
- **RX-swap involution and Table IV duality (`main.tex:296-314`)**:
  `halfRXSwap` is a Hamming-weight-preserving involution on `halfRXDiffWeightSet n w`, and all
  six Simon32/64 and six Simeck32/64 candidates in Table IV form exact dual pairs.
-/

public section

namespace Papers.arxiv_2511_06336

open Cslib

/-! ### Deterministic One-Round Half RX-Difference Propagation (`main.tex:262-266`) -/

/-- If two `n`-bit words have zero RX-difference (`Δ_λ(x, x') = 0`), then their images under
any Simon-like nonlinear round function `f_{a,b,c}` also have zero RX-difference. -/
theorem rxDiff_simonLikeF_of_zero {n : ℕ} (lam a b c : ℕ) {x x' : BitString n}
    (hx : rxDiff lam x x' = 0) :
    rxDiff lam (simonLikeF a b c x) (simonLikeF a b c x') = 0 := by
  rw [simonLikeF_apply, simonLikeF_apply, rxDiff_add, rxDiff_mul,
    rxDiff_rotl, rxDiff_rotl, rxDiff_rotl, hx]
  simp only [rotl_zero, zero_mul, mul_zero, add_zero]

/-- **Deterministic 1-round half RX-difference propagation (`main.tex:262-266`)**:
for any Simon-like Feistel cipher (`f_{a,b,c}`), an input pair `(p, p')` with inactive left
RX-difference (`Δ_λ(L, L') = 0`) and active right RX-difference `Δ_R` propagates
deterministically after one round to output RX-difference `(Δ_R ⊕ Δ_λ(k, k'), 0)`. -/
theorem feistelEncryptRoundEquiv_rxDiff_of_halfRX {n : ℕ} (lam a b c : ℕ)
    (k k' : BitString n) {p p' : BitString n × BitString n}
    (hL : rxDiff lam p.1 p'.1 = 0) (deltaR : BitString n)
    (hR : rxDiff lam p.2 p'.2 = deltaR) :
    rxDiff lam (feistelEncryptRoundEquiv (simonLikeF a b c) k p).1
        (feistelEncryptRoundEquiv (simonLikeF a b c) k' p').1 =
      deltaR + rxDiff lam k k' ∧
    rxDiff lam (feistelEncryptRoundEquiv (simonLikeF a b c) k p).2
        (feistelEncryptRoundEquiv (simonLikeF a b c) k' p').2 = 0 := by
  simp only [feistelEncryptRoundEquiv_fst, feistelEncryptRoundEquiv_snd]
  refine ⟨?_, hL⟩
  rw [rxDiff_add, rxDiff_add, hR, rxDiff_simonLikeF_of_zero lam a b c hL, zero_add]

/-! ### Linear vs. Nonlinear Key Schedule RX-Differences (`main.tex:237-238, 595`) -/

/-- Exact RX-difference propagation through Simon's linear key-schedule step `simonKeyStep`. -/
theorem rxDiff_simonKeyStep {n : ℕ} (lam : ℕ) (u v u' v' : BitString n) :
    rxDiff lam (simonKeyStep u v) (simonKeyStep u' v') =
      simonKeyStep (rxDiff lam u u') (rxDiff lam v v') := by
  rw [rxDiff_eq_rotl_add, rxDiff_eq_rotl_add, rxDiff_eq_rotl_add,
    ← simonKeyStep_rotl, ← simonKeyStep_add]

/-- Deterministic recurrence for Simon `m = 4` round-subkey RX-differences (`main.tex:237, 595`),
depending only on initial key RX-differences `(δ₀, δ₁, δ₂, δ₃)`, rotation offset `λ`, and round
constants `c`. -/
def simonKeyRXDiffRec {n : ℕ} (c : ℕ → BitString n) (lam : ℕ)
    (d₀ d₁ d₂ d₃ : BitString n) (i : ℕ) : BitString n :=
  simonKeySchedule (fun j => rxDiff lam (c j) (c j)) d₀ d₁ d₂ d₃ i

/-- Base subkey RX-difference `d₀` of `simonKeyRXDiffRec`. -/
@[simp]
theorem simonKeyRXDiffRec_zero {n : ℕ} (c : ℕ → BitString n) (lam : ℕ)
    (d₀ d₁ d₂ d₃ : BitString n) :
    simonKeyRXDiffRec c lam d₀ d₁ d₂ d₃ 0 = d₀ := by
  exact simonKeySchedule_zero (fun j => rxDiff lam (c j) (c j)) d₀ d₁ d₂ d₃

/-- Second base value `d₁` of `simonKeyRXDiffRec`. -/
@[simp]
theorem simonKeyRXDiffRec_one {n : ℕ} (c : ℕ → BitString n) (lam : ℕ)
    (d₀ d₁ d₂ d₃ : BitString n) :
    simonKeyRXDiffRec c lam d₀ d₁ d₂ d₃ 1 = d₁ := by
  exact simonKeySchedule_one (fun j => rxDiff lam (c j) (c j)) d₀ d₁ d₂ d₃

/-- Third base value `d₂` of `simonKeyRXDiffRec`. -/
@[simp]
theorem simonKeyRXDiffRec_two {n : ℕ} (c : ℕ → BitString n) (lam : ℕ)
    (d₀ d₁ d₂ d₃ : BitString n) :
    simonKeyRXDiffRec c lam d₀ d₁ d₂ d₃ 2 = d₂ := by
  exact simonKeySchedule_two (fun j => rxDiff lam (c j) (c j)) d₀ d₁ d₂ d₃

/-- Fourth base value `d₃` of `simonKeyRXDiffRec`. -/
@[simp]
theorem simonKeyRXDiffRec_three {n : ℕ} (c : ℕ → BitString n) (lam : ℕ)
    (d₀ d₁ d₂ d₃ : BitString n) :
    simonKeyRXDiffRec c lam d₀ d₁ d₂ d₃ 3 = d₃ := by
  exact simonKeySchedule_three (fun j => rxDiff lam (c j) (c j)) d₀ d₁ d₂ d₃

/-- Step recurrence of `simonKeyRXDiffRec`. -/
theorem simonKeyRXDiffRec_step {n : ℕ} (c : ℕ → BitString n) (lam : ℕ)
    (d₀ d₁ d₂ d₃ : BitString n) (i : ℕ) :
    simonKeyRXDiffRec c lam d₀ d₁ d₂ d₃ (i + 4) =
      simonKeyRXDiffRec c lam d₀ d₁ d₂ d₃ i +
        simonKeyStep (simonKeyRXDiffRec c lam d₀ d₁ d₂ d₃ (i + 1))
          (simonKeyRXDiffRec c lam d₀ d₁ d₂ d₃ (i + 3)) +
        rxDiff lam (c (i + 4)) (c (i + 4)) := by
  exact simonKeySchedule_step (fun j => rxDiff lam (c j) (c j)) d₀ d₁ d₂ d₃ i

/-- **Simon key-schedule RX-difference determinism (`main.tex:237, 595`)**:
at every round `i`, the RX-difference between two Simon `m = 4` round subkeys equals
`simonKeyRXDiffRec` evaluated on the four initial master-key RX-differences. -/
theorem simonKeySchedule_rxDiff_eq {n : ℕ} (c : ℕ → BitString n) (lam : ℕ)
    (k₀ k₁ k₂ k₃ k₀' k₁' k₂' k₃' : BitString n) :
    ∀ i : ℕ,
      rxDiff lam (simonKeySchedule c k₀ k₁ k₂ k₃ i) (simonKeySchedule c k₀' k₁' k₂' k₃' i) =
        simonKeyRXDiffRec c lam
          (rxDiff lam k₀ k₀') (rxDiff lam k₁ k₁') (rxDiff lam k₂ k₂') (rxDiff lam k₃ k₃') i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp only [simonKeySchedule_zero, simonKeyRXDiffRec_zero]
    | 1 => simp only [simonKeySchedule_one, simonKeyRXDiffRec_one]
    | 2 => simp only [simonKeySchedule_two, simonKeyRXDiffRec_two]
    | 3 => simp only [simonKeySchedule_three, simonKeyRXDiffRec_three]
    | j + 4 =>
      rw [simonKeySchedule_step, simonKeySchedule_step, simonKeyRXDiffRec_step,
        rxDiff_add, rxDiff_add, rxDiff_simonKeyStep,
        ih j (by omega), ih (j + 1) (by omega), ih (j + 3) (by omega)]

/-- **Key-independence of Simon's round-subkey RX-difference (`main.tex:595`)**:
any two Simon master-key pairs sharing the same initial RX-differences produce the exact same
round-subkey RX-difference at every round `i`. -/
theorem simonKeySchedule_rxDiff_key_independent {n : ℕ} (c : ℕ → BitString n) (lam : ℕ)
    (k₀ k₁ k₂ k₃ k₀' k₁' k₂' k₃' m₀ m₁ m₂ m₃ m₀' m₁' m₂' m₃' : BitString n)
    (h₀ : rxDiff lam k₀ k₀' = rxDiff lam m₀ m₀')
    (h₁ : rxDiff lam k₁ k₁' = rxDiff lam m₁ m₁')
    (h₂ : rxDiff lam k₂ k₂' = rxDiff lam m₂ m₂')
    (h₃ : rxDiff lam k₃ k₃' = rxDiff lam m₃ m₃')
    (i : ℕ) :
    rxDiff lam (simonKeySchedule c k₀ k₁ k₂ k₃ i) (simonKeySchedule c k₀' k₁' k₂' k₃' i) =
      rxDiff lam (simonKeySchedule c m₀ m₁ m₂ m₃ i) (simonKeySchedule c m₀' m₁' m₂' m₃' i) := by
  rw [simonKeySchedule_rxDiff_eq, simonKeySchedule_rxDiff_eq, h₀, h₁, h₂, h₃]

/-- **Unique determination of the related subkey in Simon (`main.tex:595`)**:
knowing the guessed round-`i` subkey `kᵢ` and the initial master-key RX-differences uniquely
determines the related round-`i` subkey `kᵢ'`. -/
theorem simonKeySchedule_related_subkey_unique {n : ℕ} (c : ℕ → BitString n) (lam : ℕ)
    (k₀ k₁ k₂ k₃ k₀' k₁' k₂' k₃' : BitString n) (i : ℕ) :
    simonKeySchedule c k₀' k₁' k₂' k₃' i =
      rotl lam (simonKeySchedule c k₀ k₁ k₂ k₃ i) +
        simonKeyRXDiffRec c lam
          (rxDiff lam k₀ k₀') (rxDiff lam k₁ k₁') (rxDiff lam k₂ k₂') (rxDiff lam k₃ k₃') i := by
  exact (isRXPair_iff lam _ _ _).mp
    ((rxDiff_eq_iff lam _ _ _).mp
      (simonKeySchedule_rxDiff_eq c lam k₀ k₁ k₂ k₃ k₀' k₁' k₂' k₃' i))

/-- Exact RX-difference recurrence for Simeck's nonlinear key schedule (`main.tex:238, 595`),
exhibiting the explicit key-dependent bilinear cross-terms from `simeckF`. -/
theorem simeckKeySchedule_rxDiff_step {n : ℕ} (c : ℕ → BitString n) (lam : ℕ)
    (k₀ k₁ k₂ k₃ k₀' k₁' k₂' k₃' : BitString n) (i : ℕ) :
    let x := simeckKeySchedule c k₀ k₁ k₂ k₃ (i + 1)
    let x' := simeckKeySchedule c k₀' k₁' k₂' k₃' (i + 1)
    let dx := rxDiff lam x x'
    rxDiff lam (simeckKeySchedule c k₀ k₁ k₂ k₃ (i + 4))
        (simeckKeySchedule c k₀' k₁' k₂' k₃' (i + 4)) =
      rxDiff lam (simeckKeySchedule c k₀ k₁ k₂ k₃ i)
          (simeckKeySchedule c k₀' k₁' k₂' k₃' i) +
        (dx * rotl lam (rotl 5 x) + rotl lam x * rotl 5 dx + dx * rotl 5 dx + rotl 1 dx) +
        rxDiff lam (c i) (c i) := by
  dsimp only
  rw [simeckKeySchedule_step, simeckKeySchedule_step, rxDiff_add, rxDiff_add,
    simeckF_eq, simeckF_eq, simonLikeF_apply, simonLikeF_apply, rxDiff_add, rxDiff_mul,
    rotl_zero_shift, rotl_zero_shift, rxDiff_rotl, rxDiff_rotl]

private theorem ofNatBitString_apply {n : ℕ} (v : ℕ) (j : Fin n) :
    ofNatBitString n v j = (BitVec.ofNat n v)[j.val] := by
  exact BitString.equivBitVec_symm_apply (BitVec.ofNat n v) j

/-- **Non-determinism / key-dependence of Simeck32/64's key-schedule RX-difference
(`main.tex:595`)**: even under **zero** initial master-key RX-difference `(0, 0, 0, 0)` and
standard Simeck32/64 round constant `0xfffd` (`λ = 1`), two master-key pairs produce **distinct**
round-7 subkey RX-differences, proving that Simeck's subkey RX-difference cannot be determined
from the master-key RX-difference alone. -/
theorem simeckKeySchedule_rxDiff_not_key_independent :
    let c : ℕ → BitString 16 := fun _ => ofNatBitString 16 0xfffd
    let k₀ : BitString 16 := 0
    let m₀ : BitString 16 := ofNatBitString 16 0x0020
    rxDiff 1 k₀ (rotl 1 k₀) = rxDiff 1 m₀ (rotl 1 m₀) ∧
    rxDiff 1 (simeckKeySchedule c k₀ 0 0 0 7)
        (simeckKeySchedule c (rotl 1 k₀) 0 0 0 7) ≠
      rxDiff 1 (simeckKeySchedule c m₀ 0 0 0 7)
        (simeckKeySchedule c (rotl 1 m₀) 0 0 0 7) := by
  intro c k₀ m₀
  have hzero : ∀ x : BitString 16, rxDiff 1 x (rotl 1 x) = 0 := fun x => by
    rw [rxDiff_eq_rotl_add, BitString.add_self]
  refine ⟨by rw [hzero, hzero], ?_⟩
  have hstep4 : ∀ a : BitString 16, simeckKeySchedule c a 0 0 0 4 = a + c 0 := fun a => by
    have hs := simeckKeySchedule_step c a 0 0 0 0
    rw [simeckKeySchedule_zero, simeckKeySchedule_one, simeckF_eq, simonLikeF_apply] at hs
    simpa only [rotl_zero, mul_zero, add_zero] using hs
  have hk4 : simeckKeySchedule c k₀ 0 0 0 4 = c 0 := by
    rw [hstep4, zero_add]
  have hk4' : simeckKeySchedule c (rotl 1 k₀) 0 0 0 4 = c 0 := by
    rw [hstep4, rotl_zero, zero_add]
  have hm4 : simeckKeySchedule c m₀ 0 0 0 4 = m₀ + c 0 := hstep4 m₀
  have hm4' : simeckKeySchedule c (rotl 1 m₀) 0 0 0 4 = rotl 1 m₀ + c 0 := hstep4 (rotl 1 m₀)
  have hdk4 : rxDiff 1 (simeckKeySchedule c k₀ 0 0 0 4)
      (simeckKeySchedule c (rotl 1 k₀) 0 0 0 4) = rxDiff 1 (c 0) (c 0) := by
    rw [hk4, hk4']
  have hdm4 : rxDiff 1 (simeckKeySchedule c m₀ 0 0 0 4)
      (simeckKeySchedule c (rotl 1 m₀) 0 0 0 4) = rxDiff 1 (c 0) (c 0) := by
    rw [hm4, hm4', rxDiff_add, hzero, zero_add]
  intro heq
  have h7k := simeckKeySchedule_rxDiff_step c 1 k₀ 0 0 0 (rotl 1 k₀) 0 0 0 3
  have h7m := simeckKeySchedule_rxDiff_step c 1 m₀ 0 0 0 (rotl 1 m₀) 0 0 0 3
  dsimp only at h7k h7m
  change rxDiff 1 (simeckKeySchedule c k₀ 0 0 0 7)
      (simeckKeySchedule c (rotl 1 k₀) 0 0 0 7) = _ at h7k
  change rxDiff 1 (simeckKeySchedule c m₀ 0 0 0 7)
      (simeckKeySchedule c (rotl 1 m₀) 0 0 0 7) = _ at h7m
  rw [simeckKeySchedule_three, simeckKeySchedule_three] at h7k h7m
  have hk4_31 : simeckKeySchedule c k₀ 0 0 0 (3 + 1) = c 0 := hk4
  have hdk4_31 : rxDiff 1 (simeckKeySchedule c k₀ 0 0 0 (3 + 1))
      (simeckKeySchedule c (rotl 1 k₀) 0 0 0 (3 + 1)) = rxDiff 1 (c 0) (c 0) := hdk4
  have hm4_31 : simeckKeySchedule c m₀ 0 0 0 (3 + 1) = m₀ + c 0 := hm4
  have hdm4_31 : rxDiff 1 (simeckKeySchedule c m₀ 0 0 0 (3 + 1))
      (simeckKeySchedule c (rotl 1 m₀) 0 0 0 (3 + 1)) = rxDiff 1 (c 0) (c 0) := hdm4
  rw [hdk4_31, hk4_31] at h7k
  rw [hdm4_31, hm4_31] at h7m
  rw [h7k, h7m] at heq
  -- Cancel identical outer addends in Boolean ring `BitString 16`.
  have hdiff :
      rxDiff 1 (c 0) (c 0) * rotl 1 (rotl 5 (c 0)) +
        rotl 1 (c 0) * rotl 5 (rxDiff 1 (c 0) (c 0)) =
      rxDiff 1 (c 0) (c 0) * rotl 1 (rotl 5 (m₀ + c 0)) +
        rotl 1 (m₀ + c 0) * rotl 5 (rxDiff 1 (c 0) (c 0)) := by
    have hadd_left : ∀ a b₁ b₂ : BitString 16, a + b₁ = a + b₂ → b₁ = b₂ :=
      fun a b₁ b₂ h => add_left_cancel h
    have hadd_right : ∀ a₁ a₂ b : BitString 16, a₁ + b = a₂ + b → a₁ = a₂ :=
      fun a₁ a₂ b h => add_right_cancel h
    exact hadd_right _ _ _ (hadd_right _ _ _ (hadd_left _ _ _ (hadd_right _ _ _ heq)))
  have hbit6 := congrArg (fun f : BitString 16 => f ⟨6, by omega⟩) hdiff
  simp only [rotl_add, mul_add, add_mul, Pi.add_apply, Pi.mul_apply, rxDiff_eq_rotl_add,
    rotl_apply, ofNatBitString_apply, c, m₀] at hbit6
  revert hbit6
  decide

/-! ### Exact Enumeration of Half RX-Differences (`main.tex:276, 283`) -/

/-- Exact number of `n`-bit strings with Hamming weight `w` is `Nat.choose n w`. -/
theorem card_hammingNorm_eq (n w : ℕ) :
    (Finset.univ.filter fun x : BitString n => hammingNorm x = w).card = Nat.choose n w := by
  let supp : BitString n → Finset (Fin n) := fun x => Finset.univ.filter (fun i => x i = true)
  have h0bool : (0 : Bool) = false := rfl
  have hsupp_card : ∀ x : BitString n, (supp x).card = hammingNorm x := by
    intro x
    simp only [supp, hammingNorm]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0bool]
    cases x i <;> simp
  have hbij :
      (Finset.univ.filter fun x : BitString n => hammingNorm x = w).card =
        ((Finset.univ : Finset (Fin n)).powersetCard w).card := by
    refine Finset.card_bij (fun x _ => supp x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, hsupp_card, hx]
    · intro x₁ _ x₂ _ h
      funext i
      have hi : i ∈ supp x₁ ↔ i ∈ supp x₂ := by rw [h]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hx₁ : x₁ i <;> cases hx₂ : x₂ i <;> simp_all
    · intro s hs
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hsupp_card, supp]
        have heq : Finset.univ.filter (fun i => decide (i ∈ s) = true) = s := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        rw [heq, hs]
      · ext i
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact cardinality of `halfRXDiffWeightSet n w` for positive Hamming weight `1 ≤ w`:
`(n - 1) * Nat.choose n w` (`main.tex:276`). -/
theorem card_halfRXDiffWeightSet (n w : ℕ) (hw : 1 ≤ w) :
    (halfRXDiffWeightSet n w).card = (n - 1) * Nat.choose n w := by
  have hfilter :
      (Finset.univ.filter fun Δ : BitString n => hammingNorm Δ = w ∧ Δ ≠ 0) =
        Finset.univ.filter fun Δ : BitString n => hammingNorm Δ = w := by
    ext Δ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hnorm hzero
    rw [hzero, hammingNorm_zero] at hnorm
    omega
  rw [halfRXDiffWeightSet_eq_product, Finset.card_product, hfilter, card_hammingNorm_eq,
    Nat.card_Ioo, Nat.sub_zero]

/-- Exact cardinality of all half RX-differences of Hamming weight `1` or `2` (`main.tex:276`):
`(n - 1) * (Nat.choose n 1 + Nat.choose n 2)`. -/
theorem card_halfRXDiff_weight_one_or_two (n : ℕ) :
    (halfRXDiffWeightSet n 1 ∪ halfRXDiffWeightSet n 2).card =
      (n - 1) * (Nat.choose n 1 + Nat.choose n 2) := by
  have hdisj : Disjoint (halfRXDiffWeightSet n 1) (halfRXDiffWeightSet n 2) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [mem_halfRXDiffWeightSet_iff] at h1 h2
    omega
  rw [Finset.card_union_of_disjoint hdisj, card_halfRXDiffWeightSet n 1 (by omega),
    card_halfRXDiffWeightSet n 2 (by omega), ← Nat.mul_add]

/-- For Simon32/64 and Simeck32/64 (`n = 16`), there are `240` Hamming-weight-1 and `1800`
Hamming-weight-2 half RX-differences, totaling `15 * (C(16, 1) + C(16, 2)) = 2040` candidates
and `2040 * 2 * 2 = 8160` screening experiments across two ciphers and two data formats
(`main.tex:276, 283`). -/
theorem simonSimeck_halfRXDiff_candidates_card :
    (halfRXDiffWeightSet 16 1).card = 240 ∧
    (halfRXDiffWeightSet 16 2).card = 1800 ∧
    (halfRXDiffWeightSet 16 1 ∪ halfRXDiffWeightSet 16 2).card = 2040 ∧
    (halfRXDiffWeightSet 16 1 ∪ halfRXDiffWeightSet 16 2).card * 2 * 2 = 8160 := by
  have h1 := card_halfRXDiffWeightSet 16 1 (by omega)
  have h2 := card_halfRXDiffWeightSet 16 2 (by omega)
  have h12 := card_halfRXDiff_weight_one_or_two 16
  norm_num [Nat.choose] at h1 h2 h12
  exact ⟨h1, h2, h12, by omega⟩

/-! ### RX-Swap Involution and Table IV Duality (`main.tex:296-314`) -/

/-- The RX-pair swap map `[λ, Δ_R] ↦ [n - λ, Δ_R ⋘ (n - λ)]` induced by swapping `(x, x')`. -/
def halfRXSwap (n : ℕ) (p : ℕ × BitString n) : ℕ × BitString n :=
  (n - p.1, rotl (n - p.1) p.2)

/-- `halfRXSwap n` is an involution on valid rotational offsets `0 < p.1 < n`. -/
theorem halfRXSwap_involutive {n : ℕ} {p : ℕ × BitString n} (h1 : 0 < p.1) (h2 : p.1 < n) :
    halfRXSwap n (halfRXSwap n p) = p := by
  rcases p with ⟨lam, d⟩
  dsimp only at h1 h2
  simp only [halfRXSwap, Prod.mk.injEq]
  refine ⟨by omega, ?_⟩
  rw [rotl_rotl]
  have hsum : n - (n - lam) + (n - lam) = n := by omega
  rw [hsum, rotl_width]

/-- `halfRXSwap n` preserves `halfRXDiffWeightSet n w` (valid offset, nonzero `Δ_R`, and exact
Hamming weight `w`). -/
theorem halfRXSwap_mem_weightSet {n w : ℕ} {p : ℕ × BitString n}
    (hp : p ∈ halfRXDiffWeightSet n w) :
    halfRXSwap n p ∈ halfRXDiffWeightSet n w := by
  rw [mem_halfRXDiffWeightSet_iff] at hp ⊢
  rw [isHalfRXDiff_iff] at hp ⊢
  rcases hp with ⟨⟨hpos, hlt, _, hne⟩, hwt⟩
  simp only [halfRXSwap]
  refine ⟨⟨by omega, by omega, trivial, ?_⟩, ?_⟩
  · intro hzero
    apply hne
    have := congrArg (rotr (n - p.1)) hzero
    simpa only [rotr_rotl, rotr_zero] using this
  · simpa only [hammingNorm_rotl] using hwt

private theorem rotl_ofNatBitString (n r v : ℕ) :
    rotl r (ofNatBitString n v) = BitString.equivBitVec.symm ((BitVec.ofNat n v).rotateLeft r) := by
  apply BitString.equivBitVec.injective
  rw [equivBitVec_rotl, equivBitVec_ofNatBitString, Equiv.apply_symm_apply]

private theorem mem_halfRXDiffWeightSet_ofNat16 (lam v w : ℕ)
    (hpos : 0 < lam) (hlt : lam < 16) (hw : 1 ≤ w)
    (hcard : (Finset.univ.filter fun i : Fin 16 => (BitVec.ofNat 16 v)[i.val] = true).card = w) :
    (lam, ofNatBitString 16 v) ∈ halfRXDiffWeightSet 16 w := by
  have h0bool : (0 : Bool) = false := rfl
  have hnorm : hammingNorm (ofNatBitString 16 v) = w := by
    rw [← hcard]
    simp only [hammingNorm, ofNatBitString_apply, h0bool]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases (BitVec.ofNat 16 v)[i.val] <;> simp
  rw [mem_halfRXDiffWeightSet_iff, isHalfRXDiff_iff]
  refine ⟨⟨hpos, hlt, rfl, ?_⟩, hnorm⟩
  intro hz
  dsimp only at hz
  rw [hz, hammingNorm_zero] at hnorm
  omega

private theorem halfRXSwap_ofNat16 (lam₁ v₁ lam₂ v₂ : ℕ)
    (hlam : 16 - lam₁ = lam₂)
    (hrot : (BitVec.ofNat 16 v₁).rotateLeft lam₂ = BitVec.ofNat 16 v₂) :
    halfRXSwap 16 (lam₁, ofNatBitString 16 v₁) = (lam₂, ofNatBitString 16 v₂) := by
  simp only [halfRXSwap, Prod.mk.injEq, hlam, rotl_ofNatBitString, true_and]
  apply BitString.equivBitVec.injective
  simp only [Equiv.apply_symm_apply, equivBitVec_ofNatBitString, hrot]

/-- All six Simon32/64 half RX-differences in Table IV (`main.tex:306-311`) belong to
`halfRXDiffWeightSet 16 2` and form three exact `halfRXSwap 16` dual pairs:
`[15, 0x3] ↔ [1, 0x6]`, `[12, 0x2002] ↔ [4, 0x22]`, `[3, 0x12] ↔ [13, 0x4002]`. -/
theorem table4_simon_candidates_and_duality :
    (15, ofNatBitString 16 0x3) ∈ halfRXDiffWeightSet 16 2 ∧
    (1, ofNatBitString 16 0x6) ∈ halfRXDiffWeightSet 16 2 ∧
    (12, ofNatBitString 16 0x2002) ∈ halfRXDiffWeightSet 16 2 ∧
    (4, ofNatBitString 16 0x22) ∈ halfRXDiffWeightSet 16 2 ∧
    (3, ofNatBitString 16 0x12) ∈ halfRXDiffWeightSet 16 2 ∧
    (13, ofNatBitString 16 0x4002) ∈ halfRXDiffWeightSet 16 2 ∧
    halfRXSwap 16 (15, ofNatBitString 16 0x3) = (1, ofNatBitString 16 0x6) ∧
    halfRXSwap 16 (12, ofNatBitString 16 0x2002) = (4, ofNatBitString 16 0x22) ∧
    halfRXSwap 16 (3, ofNatBitString 16 0x12) = (13, ofNatBitString 16 0x4002) := by
  have h1 := mem_halfRXDiffWeightSet_ofNat16 15 0x3 2 (by omega) (by omega) (by omega) (by decide)
  have h2 := mem_halfRXDiffWeightSet_ofNat16 12 0x2002 2 (by omega) (by omega) (by omega)
    (by decide)
  have h3 := mem_halfRXDiffWeightSet_ofNat16 3 0x12 2 (by omega) (by omega) (by omega) (by decide)
  have hs1 := halfRXSwap_ofNat16 15 0x3 1 0x6 rfl (by decide)
  have hs2 := halfRXSwap_ofNat16 12 0x2002 4 0x22 rfl (by decide)
  have hs3 := halfRXSwap_ofNat16 3 0x12 13 0x4002 rfl (by decide)
  exact ⟨h1, hs1 ▸ halfRXSwap_mem_weightSet h1,
    h2, hs2 ▸ halfRXSwap_mem_weightSet h2,
    h3, hs3 ▸ halfRXSwap_mem_weightSet h3,
    hs1, hs2, hs3⟩

/-- All six Simeck32/64 half RX-differences in Table IV (`main.tex:306-311`) belong to
`halfRXDiffWeightSet 16 1` or `halfRXDiffWeightSet 16 2` and form three exact `halfRXSwap 16`
dual pairs: `[1, 0x4] ↔ [15, 0x2]`, `[15, 0x3] ↔ [1, 0x6]`, `[6, 0x82] ↔ [10, 0x802]`. -/
theorem table4_simeck_candidates_and_duality :
    (1, ofNatBitString 16 0x4) ∈ halfRXDiffWeightSet 16 1 ∧
    (15, ofNatBitString 16 0x2) ∈ halfRXDiffWeightSet 16 1 ∧
    (15, ofNatBitString 16 0x3) ∈ halfRXDiffWeightSet 16 2 ∧
    (1, ofNatBitString 16 0x6) ∈ halfRXDiffWeightSet 16 2 ∧
    (6, ofNatBitString 16 0x82) ∈ halfRXDiffWeightSet 16 2 ∧
    (10, ofNatBitString 16 0x802) ∈ halfRXDiffWeightSet 16 2 ∧
    halfRXSwap 16 (1, ofNatBitString 16 0x4) = (15, ofNatBitString 16 0x2) ∧
    halfRXSwap 16 (15, ofNatBitString 16 0x3) = (1, ofNatBitString 16 0x6) ∧
    halfRXSwap 16 (6, ofNatBitString 16 0x82) = (10, ofNatBitString 16 0x802) := by
  have h1 := mem_halfRXDiffWeightSet_ofNat16 1 0x4 1 (by omega) (by omega) (by omega) (by decide)
  have h3 := mem_halfRXDiffWeightSet_ofNat16 6 0x82 2 (by omega) (by omega) (by omega) (by decide)
  have hs1 := halfRXSwap_ofNat16 1 0x4 15 0x2 rfl (by decide)
  have hs3 := halfRXSwap_ofNat16 6 0x82 10 0x802 rfl (by decide)
  have hS := table4_simon_candidates_and_duality
  exact ⟨h1, hs1 ▸ halfRXSwap_mem_weightSet h1,
    hS.1, hS.2.1, h3, hs3 ▸ halfRXSwap_mem_weightSet h3,
    hs1, hS.2.2.2.2.2.2.1, hs3⟩

end Papers.arxiv_2511_06336
