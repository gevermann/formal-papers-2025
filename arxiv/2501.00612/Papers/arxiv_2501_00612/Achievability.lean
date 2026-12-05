module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Lastras, Barry M. Trager, Jonathan
   Lenchner, Wojciech Szpankowski, Chai Wah Wu, Mark S. Squillante, Alexander Gray, "Breaking
   through the classical Shannon entropy limit: A new frontier through logical semantics",
   arXiv:2501.00612 (v1), https://arxiv.org/abs/2501.00612v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00612.LogicalEntropy
public import Papers.arxiv_2501_00612.PropositionalKernel

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Constructive Semantic Coding Protocols and Achievability Bounds

This module formalizes the constructive achievability proofs of Lastras et al., "Breaking through
the classical Shannon entropy limit: A new frontier through logical semantics"
(`arXiv:2501.00612v1`) across all three communication regimes:

1. **Known-receiver approximating-kernel codebook & one-way achievability**: greedy weighted-average
   construction of an approximating-kernel codebook of size at most
   $\lfloor 2^m \ln 4 \cdot 2^{2^m \Lambda(a/2^m, b/2^m)} \rfloor + 1$, fixed-length prefix-free
   one-way encoder/decoder, and expected communication cost bound
   $\Lambda(p_s, p_r - p_q) + (3m + 5)/2^m$.
2. **Unknown-receiver hash-binning protocol & 5-round interactive achievability**: finite counting
   existence of hash functions into $\max(1, \lceil 2^m \binom{k_r}{k_s} \rceil)$ bins with
   conditional collision probability at most $2^{-m}$, a 5-round prefix-free interactive deductive
   protocol with collision rescue, and expected communication cost bound
   $\Lambda(p_s, p_r - p_s) + (3m + 5)/2^m$.
3. **Misinformation achievability**: reduction of cooperative misinformation ($\kappa(S_m) \cap
   \kappa(R_m) = \emptyset$) to the known-receiver protocol against $\neg R_m$, achieving
   expected communication cost $\Lambda(p_s, 1 - p_r - p_s) + (3m + 5)/2^m$.

## Main declarations

- `Papers.arxiv_2501_00612.exists_covering_codebook`: greedy weighted-average existence of a
  bounded-size approximating-kernel codebook separating disjoint kernel subsets of prescribed sizes.
- `Papers.arxiv_2501_00612.codebookBound`, `Papers.arxiv_2501_00612.codebookLen`,
  `Papers.arxiv_2501_00612.coveringCodebook`, `Papers.arxiv_2501_00612.knownReceiverEncoder`,
  `Papers.arxiv_2501_00612.knownReceiverDecoder`,
  `Papers.arxiv_2501_00612.knownReceiver_prefixFree`,
  `Papers.arxiv_2501_00612.knownReceiver_correct`,
  `Papers.arxiv_2501_00612.knownReceiver_achievability`: known-receiver one-way protocol,
  prefix-freeness, correctness, and expected bit-cost bound.
- `Papers.arxiv_2501_00612.numBins`, `Papers.arxiv_2501_00612.hashBinLen`,
  `Papers.arxiv_2501_00612.HashCollides`, `Papers.arxiv_2501_00612.exists_good_hash_family`,
  `Papers.arxiv_2501_00612.unknownReceiverProtocol`,
  `Papers.arxiv_2501_00612.unknownReceiver_achievability`: unknown-receiver hash family, 5-round
  interactive protocol, and expected bit-cost bound.
- `Papers.arxiv_2501_00612.misinfoEncoder`, `Papers.arxiv_2501_00612.misinfoDecoder`,
  `Papers.arxiv_2501_00612.misinformation_achievability`: cooperative misinformation one-way
  coding protocol and expected bit-cost bound.

## Source correspondence

- `science_arxiv_submission_12-31-24.tex` (`arXiv:2501.00612v1`):
  - `\label{thm:core}` (Case 1, known receiver) and *Solution architecture*:
    `exists_covering_codebook`, `knownReceiverEncoder`, `knownReceiverDecoder`,
    `knownReceiver_prefixFree`, `knownReceiver_correct`, and `knownReceiver_achievability`.
  - `\label{thm:core}` (Case 2, unknown receiver) and *Solution architecture*:
    `numBins`, `hashBinLen`, `exists_good_hash_family`, `unknownReceiverProtocol`, and
    `unknownReceiver_achievability`.
  - *The price of misinformation*: `misinfoEncoder`, `misinfoDecoder`, and
    `misinformation_achievability`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00612

open scoped BigOperators ENNReal

/-! ### Combinatorial, Analytic, and Expectation Helpers -/

section Helpers

private lemma card_finset_assignment_le (m : ℕ) (S : Finset (Assignment m)) : S.card ≤ 2 ^ m := by
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using Finset.card_le_univ S

private lemma card_finset_assignment_lt_pow_succ (m : ℕ) (S : Finset (Assignment m)) :
    S.card < 2 ^ (m + 1) := by
  have hle := card_finset_assignment_le m S
  have hpow : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
  rw [pow_succ']; omega

private lemma eq_of_prefix_of_length_eq {α : Type*} {w₁ w₂ : List α}
    (hpref : w₁ <+: w₂) (hlen : w₁.length = w₂.length) : w₁ = w₂ := by
  rcases hpref with ⟨t, ht⟩
  have htlen := congrArg List.length ht; rw [List.length_append, hlen] at htlen
  simpa [List.eq_nil_of_length_eq_zero (by omega : t.length = 0)] using ht

private lemma take_natToBits_append (k n : ℕ) (rest : List Bool) :
    (natToBits k n ++ rest).take k = natToBits k n := by
  rw [List.take_append_of_le_length (by simp [natToBits_length]),
    List.take_of_length_le (by simp [natToBits_length])]

private lemma drop_natToBits_append (k n : ℕ) (rest : List Bool) :
    (natToBits k n ++ rest).drop k = rest := by
  rw [List.drop_append_of_le_length (by simp [natToBits_length]),
    List.drop_eq_nil_of_le (by simp [natToBits_length]), List.nil_append]

private lemma clog_two_le_of_sub_one_le_two_rpow {N : ℕ} {Y : ℝ} (hN : 1 ≤ N) (hY : 0 ≤ Y)
    (hsub : ((N - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Y) : (Nat.clog 2 N : ℝ) ≤ Y + 1 := by
  have hrpow : (2 : ℝ) ^ Y < (2 : ℝ) ^ ((Nat.floor Y : ℝ) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.lt_floor_add_one Y)
  have hcast : (2 : ℝ) ^ ((Nat.floor Y : ℝ) + 1) = ((2 ^ (Nat.floor Y + 1) : ℕ) : ℝ) := by
    rw [Real.rpow_add_one (by norm_num), Real.rpow_natCast]; push_cast [pow_succ]; ring
  rw [hcast] at hrpow
  have hnat_lt : N - 1 < 2 ^ (Nat.floor Y + 1) := Nat.cast_lt.mp (lt_of_le_of_lt hsub hrpow)
  have hclog : (Nat.clog 2 N : ℝ) ≤ (Nat.floor Y : ℝ) + 1 := by
    exact_mod_cast (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  linarith [Nat.floor_le hY]

private lemma sum_tsum_eq_tsum_sum {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    ∑ i ∈ s, ∑' x, f i x = ∑' x, ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← (hf a (Finset.mem_insert_self a s)).tsum_add
        (summable_sum (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))]
    exact tsum_congr fun x ↦ by rw [Finset.sum_insert ha]

private lemma tsum_eq_sum_fintype_fiber {α β : Type*} [Fintype β] [DecidableEq β]
    (g : α → β) (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) :
    ∑' x : α, f x = ∑ b : β, ∑' x : α, if g x = b then f x else 0 := by
  rw [sum_tsum_eq_tsum_sum Finset.univ _ fun _ _ ↦ Summable.of_nonneg_of_le
    (fun x ↦ by split_ifs <;> first | exact hf0 x | exact le_rfl)
    (fun x ↦ by split_ifs <;> first | exact le_rfl | exact hf0 x) hf]
  exact tsum_congr fun x ↦ by simp

private lemma tsum_fiber_weight_mul {α β : Type*} [Fintype β] [DecidableEq β]
    (μ : PMF α) (g : α → β) (f : α → ℝ) (φ : β → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hsumm : Summable (fun x ↦ (μ x).toReal * f x))
    (hfg : ∀ x, f x = φ (g x)) :
    (∑ b : β, (∑' x, if g x = b then (μ x).toReal else 0) * φ b) =
      ∑' x, (μ x).toReal * f x := by
  rw [tsum_eq_sum_fintype_fiber g _ (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 x)) hsumm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun x ↦ by by_cases hgx : g x = b <;> simp [hgx, hfg x]

private lemma summable_pmf_ite {α : Type*} (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    Summable (fun x : α ↦ if P x then (μ x).toReal else 0) :=
  Summable.of_nonneg_of_le
    (fun x ↦ by split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl)
    (fun x ↦ by split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg)
    (ENNReal.summable_toReal μ.tsum_coe_ne_top)

private lemma summable_pmf_mul_bounded {α : Type*} (μ : PMF α) (f : α → ℝ) (C : ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    Summable (fun x ↦ (μ x).toReal * f x) := by
  have hC : 0 ≤ C := (hf0 (μ.support_nonempty.choose)).trans (hfC _)
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 x))
    (fun x ↦ ?_) ((ENNReal.summable_toReal μ.tsum_coe_ne_top).mul_left C)
  rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hfC x) ENNReal.toReal_nonneg

private lemma tsum_pmf_toReal_eq_one {α : Type*} (μ : PMF α) : ∑' x, (μ x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one]

private lemma mul_le_of_le_mul_add {p L M E C : ℝ} (hp : 0 ≤ p) (h : L ≤ M * E + C) :
    p * L ≤ M * (p * E) + C * p :=
  (mul_le_mul_of_nonneg_left h hp).trans_eq (by ring)

private lemma tsum_logicalSemanticEntropy_finset_le {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    (A B : Formula m × Formula m × Formula m → Finset (Assignment m)) :
    Summable (fun x ↦ (μ x).toReal *
      logicalSemanticEntropy (((A x).card : ℝ) / (2 : ℝ) ^ m)
        (((B x).card : ℝ) / (2 : ℝ) ^ m)) ∧
    (∑' x, (μ x).toReal *
      logicalSemanticEntropy (((A x).card : ℝ) / (2 : ℝ) ^ m)
        (((B x).card : ℝ) / (2 : ℝ) ^ m)) ≤
      logicalSemanticEntropy
        (∑' x, (μ x).toReal * (((A x).card : ℝ) / (2 : ℝ) ^ m))
        (∑' x, (μ x).toReal * (((B x).card : ℝ) / (2 : ℝ) ^ m)) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcard_le : ∀ S : Finset (Assignment m), ((S.card : ℝ) / (2 : ℝ) ^ m) ≤ 1 := fun S ↦ by
    rw [div_le_one hpow_pos]; exact_mod_cast card_finset_assignment_le m S
  have hEnt_nn : ∀ x, 0 ≤ logicalSemanticEntropy (((A x).card : ℝ) / (2 : ℝ) ^ m)
      (((B x).card : ℝ) / (2 : ℝ) ^ m) := fun _ ↦
    logicalSemanticEntropy_nonneg (by positivity) (by positivity)
  have hsumm_ent := summable_pmf_mul_bounded μ _ 2 hEnt_nn fun x ↦
    (logicalSemanticEntropy_le_add (by positivity) (by positivity)).trans
      ((add_le_add (hcard_le (A x)) (hcard_le (B x))).trans_eq (by norm_num))
  have hsumm_A := summable_pmf_mul_bounded μ _ 1 (fun _ ↦ by positivity) (fun x ↦ hcard_le (A x))
  have hsumm_B := summable_pmf_mul_bounded μ _ 1 (fun _ ↦ by positivity) (fun x ↦ hcard_le (B x))
  refine ⟨hsumm_ent, ?_⟩
  let clamp : ℕ → Fin (2 ^ m + 1) :=
    fun n ↦ ⟨min n (2 ^ m), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hclamp : ∀ S : Finset (Assignment m), (clamp S.card).1 = S.card := fun S ↦
    min_eq_left (card_finset_assignment_le m S)
  let g : Formula m × Formula m × Formula m → Fin (2 ^ m + 1) × Fin (2 ^ m + 1) :=
    fun x ↦ (clamp (A x).card, clamp (B x).card)
  let a : Fin (2 ^ m + 1) × Fin (2 ^ m + 1) → ℝ := fun p ↦ (p.1.1 : ℝ) / (2 : ℝ) ^ m
  let b : Fin (2 ^ m + 1) × Fin (2 ^ m + 1) → ℝ := fun p ↦ (p.2.1 : ℝ) / (2 : ℝ) ^ m
  have hjensen := sum_mul_logicalSemanticEntropy_le Finset.univ
    (fun p ↦ ∑' x, if g x = p then (μ x).toReal else 0) a b
    (fun p _ ↦ tsum_nonneg fun x ↦
      by split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl)
    ((tsum_eq_sum_fintype_fiber g (fun x ↦ (μ x).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) (ENNReal.summable_toReal μ.tsum_coe_ne_top)).symm.trans
      (tsum_pmf_toReal_eq_one μ))
    (fun p _ ↦ by dsimp [a]; positivity) (fun p _ ↦ by dsimp [b]; positivity)
  rwa [tsum_fiber_weight_mul μ g _ (fun p ↦ logicalSemanticEntropy (a p) (b p)) hEnt_nn hsumm_ent
      (fun x ↦ by simp [a, b, g, hclamp]),
    tsum_fiber_weight_mul μ g _ a (fun _ ↦ by positivity) hsumm_A (fun x ↦ by simp [a, g, hclamp]),
    tsum_fiber_weight_mul μ g _ b (fun _ ↦ by positivity) hsumm_B (fun x ↦ by simp [b, g, hclamp])]
    at hjensen

private lemma tsum_pmf_mul_sdiff_kernel_eq {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    (φ ψ : Formula m × Formula m × Formula m → Formula m)
    (hsub : ∀ x ∈ μ.support, PropositionalLogic.Entails (φ x) (ψ x)) :
    (∑' x, (μ x).toReal * (((kernel (ψ x) \ kernel (φ x)).card : ℝ) / (2 : ℝ) ^ m)) =
      expectedNormKernelSize μ ψ - expectedNormKernelSize μ φ := by
  rw [expectedNormKernelSize_def, expectedNormKernelSize_def,
    ← (summable_expectedNormKernelSize μ ψ).tsum_sub (summable_expectedNormKernelSize μ φ)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ μ.support
  · have hdiff : kernel (.and (ψ x) (.neg (φ x))) = kernel (ψ x) \ kernel (φ x) := by
      ext v; simp [Finset.mem_sdiff]
    have hnorm := normKernelSize_and_compl (hsub x hx)
    rw [normKernelSize_def, hdiff] at hnorm; rw [hnorm, mul_sub]
  · simp [(μ.apply_eq_zero_iff x).mpr hx]

private lemma expectation_div_pow_le_of_pointwise {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    (cost : Formula m × Formula m × Formula m → ℝ)
    (A B : Formula m × Formula m × Formula m → Finset (Assignment m))
    (extra : Formula m × Formula m × Formula m → ℝ)
    {E_A E_B c : ℝ}
    (hcost_nn : ∀ x, 0 ≤ cost x)
    (hsumm_extra : Summable extra)
    (hextra_le : ∑' x, extra x ≤ 1)
    (hpoint : ∀ x, (μ x).toReal * cost x ≤
      (2 : ℝ) ^ m * ((μ x).toReal *
        logicalSemanticEntropy (((A x).card : ℝ) / (2 : ℝ) ^ m)
          (((B x).card : ℝ) / (2 : ℝ) ^ m)) +
        c * (μ x).toReal + extra x)
    (hEA : (∑' x, (μ x).toReal * (((A x).card : ℝ) / (2 : ℝ) ^ m)) = E_A)
    (hEB : (∑' x, (μ x).toReal * (((B x).card : ℝ) / (2 : ℝ) ^ m)) = E_B) :
    Summable (fun x ↦ (μ x).toReal * cost x) ∧
      (∑' x, (μ x).toReal * cost x) / (2 : ℝ) ^ m ≤
        logicalSemanticEntropy E_A E_B + (c + 1) / (2 : ℝ) ^ m := by
  obtain ⟨hsumm_ent, hjensen⟩ := tsum_logicalSemanticEntropy_finset_le μ A B
  have hsumm_mu := ENNReal.summable_toReal μ.tsum_coe_ne_top
  have hsumm_rhs := ((hsumm_ent.mul_left ((2 : ℝ) ^ m)).add (hsumm_mu.mul_left c)).add hsumm_extra
  have hsumm_cost := Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hcost_nn x)) hpoint hsumm_rhs
  refine ⟨hsumm_cost, ?_⟩
  have h1 := hsumm_cost.tsum_le_tsum hpoint hsumm_rhs
  rw [((hsumm_ent.mul_left ((2 : ℝ) ^ m)).add (hsumm_mu.mul_left c)).tsum_add hsumm_extra,
    (hsumm_ent.mul_left ((2 : ℝ) ^ m)).tsum_add (hsumm_mu.mul_left c),
    tsum_mul_left, tsum_mul_left, tsum_pmf_toReal_eq_one μ, mul_one] at h1
  rw [hEA, hEB] at hjensen
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpow_pos, add_mul, div_mul_cancel₀ _ hpow_pos.ne']
  linarith [mul_le_mul_of_nonneg_left hjensen hpow_pos.le]

end Helpers

/-! ### Greedy Weighted-Average Approximating-Kernel Codebook -/

section GreedyCodebook

private lemma rpow_neg_logicalSemanticEntropy_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let p : ℝ := (a : ℝ) / ((a : ℝ) + (b : ℝ))
    p ^ a * (1 - p) ^ b = (2 : ℝ) ^ (-logicalSemanticEntropy (a : ℝ) (b : ℝ)) := by
  dsimp only
  have ha0 : (0 : ℝ) < a := by positivity
  have hb0 : (0 : ℝ) < b := by positivity
  have hab0 : (0 : ℝ) < (a : ℝ) + (b : ℝ) := add_pos ha0 hb0
  have h1p_eq : 1 - (a : ℝ) / ((a : ℝ) + (b : ℝ)) = (b : ℝ) / ((a : ℝ) + (b : ℝ)) := by
    rw [one_sub_div hab0.ne', add_sub_cancel_left]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by rw [h1p_eq]; positivity))
    (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (by norm_num) _))
  rw [h1p_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_rpow (by norm_num), logicalSemanticEntropy_def]
  simp only [Real.logb, Real.log_div ha0.ne' hab0.ne', Real.log_div hb0.ne' hab0.ne',
    Real.log_div hab0.ne' ha0.ne', Real.log_div hab0.ne' hb0.ne']
  field_simp [hlog2]; ring

private lemma exists_greedy_covering_step {m : ℕ} (R : Finset (Assignment m)) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (U : Finset (Finset (Assignment m) × Finset (Assignment m)))
    (hU : ∀ AB ∈ U, AB.1 ⊆ R ∧ AB.2 ⊆ R ∧ AB.1.card = a ∧ AB.2.card = b ∧ Disjoint AB.1 AB.2) :
    let q : ℝ := (2 : ℝ) ^ (-logicalSemanticEntropy (a : ℝ) (b : ℝ))
    ∃ C : Finset (Assignment m), C ⊆ R ∧
      ((U.filter (fun AB ↦ ¬ (AB.1 ⊆ C ∧ Disjoint AB.2 C))).card : ℝ) ≤
        (U.card : ℝ) * (1 - q) := by
  classical
  dsimp only
  let α := {v : Assignment m // v ∈ R}
  let p : ℝ := (a : ℝ) / ((a : ℝ) + (b : ℝ))
  have ha0 : (0 : ℝ) < a := by positivity
  have hb0 : (0 : ℝ) < b := by positivity
  have hab0 : (0 : ℝ) < (a : ℝ) + (b : ℝ) := add_pos ha0 hb0
  have hp0 : 0 < p := div_pos ha0 hab0
  have h1p0 : 0 < 1 - p := by rw [sub_pos, div_lt_one hab0]; linarith
  let coin : Bool → ℝ := fun bit ↦ if bit then p else 1 - p
  have hcoin_nn : ∀ bit : Bool, 0 ≤ coin bit := fun bit ↦ by
    cases bit <;> simp [coin, hp0.le, h1p0.le]
  let weight : (α → Bool) → ℝ := fun f ↦ ∏ x : α, coin (f x)
  have hweight_sum : ∑ f : α → Bool, weight f = 1 := by
    dsimp [weight]; rw [← Fintype.prod_sum (fun (_ : α) (bit : Bool) ↦ coin bit)]; simp [coin]
  let subsetOf : (α → Bool) → Finset (Assignment m) := fun f ↦
    (Finset.univ.filter (fun x : α ↦ f x = true)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmem_subsetOf : ∀ (f : α → Bool) (x : α), x.1 ∈ subsetOf f ↔ f x = true := fun _ _ ↦ by
    simp [subsetOf]
  have hpair_prob : ∀ AB ∈ U,
      (∑ f : α → Bool,
        if AB.1 ⊆ subsetOf f ∧ Disjoint AB.2 (subsetOf f) then weight f else 0) =
        p ^ a * (1 - p) ^ b := by
    intro AB hAB
    obtain ⟨hA_sub, hB_sub, hA_card, hB_card, hdisj⟩ := hU AB hAB
    let g : α → Bool → ℝ := fun x bit ↦
      if x.1 ∈ AB.1 then (if bit then p else 0)
      else if x.1 ∈ AB.2 then (if bit then 0 else 1 - p) else coin bit
    have hprod_eq : ∀ f : α → Bool,
        (if AB.1 ⊆ subsetOf f ∧ Disjoint AB.2 (subsetOf f) then weight f else 0) =
          ∏ x : α, g x (f x) := by
      intro f
      by_cases hcov : AB.1 ⊆ subsetOf f ∧ Disjoint AB.2 (subsetOf f)
      · rw [ite_eq_left hcov]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        by_cases hxA : x.1 ∈ AB.1
        · simp [g, hxA, (hmem_subsetOf f x).mp (hcov.1 hxA), coin]
        · by_cases hxB : x.1 ∈ AB.2
          · have hfx : f x = false := by
              cases hval : f x
              · rfl
              · exact absurd ((hmem_subsetOf f x).mpr hval) (Finset.disjoint_left.mp hcov.2 hxB)
            simp [g, hxA, hxB, hfx, coin]
          · simp [g, hxA, hxB]
      · rw [ite_eq_right hcov, eq_comm, Finset.prod_eq_zero_iff]
        rcases not_and_or.mp hcov with hnotA | hnotB
        · rcases Finset.not_subset.mp hnotA with ⟨v, hvA, hvnot⟩
          refine ⟨⟨v, hA_sub hvA⟩, Finset.mem_univ _, ?_⟩
          have hfv : f ⟨v, hA_sub hvA⟩ = false := by
            cases hval : f ⟨v, hA_sub hvA⟩
            · rfl
            · exact absurd ((hmem_subsetOf f ⟨v, hA_sub hvA⟩).mpr hval) hvnot
          simp [g, hvA, hfv]
        · rcases Finset.not_disjoint_iff.mp hnotB with ⟨v, hvB, hvsub⟩
          exact ⟨⟨v, hB_sub hvB⟩, Finset.mem_univ _, by
            simp [g, Finset.disjoint_right.mp hdisj hvB, hvB,
              (hmem_subsetOf f ⟨v, hB_sub hvB⟩).mp hvsub]⟩
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum g]
    have hg_sum : ∀ x : α, ∑ bit : Bool, g x bit =
        if x.1 ∈ AB.1 then p else if x.1 ∈ AB.2 then 1 - p else 1 := by
      intro x; rw [Fintype.sum_bool]
      by_cases hxA : x.1 ∈ AB.1
      · simp [g, hxA]
      · by_cases hxB : x.1 ∈ AB.2 <;> simp [g, hxA, hxB, coin]
    simp_rw [hg_sum]
    have hcard1 : (Finset.univ.filter (fun x : α ↦ x.1 ∈ AB.1)).card = a := by
      rw [← hA_card]
      exact Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, hA_sub hv⟩, by simp [hv], rfl⟩)
    have hcard2 : (Finset.univ.filter (fun x : α ↦ x.1 ∉ AB.1 ∧ x.1 ∈ AB.2)).card = b := by
      rw [← hB_card]
      exact Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ (Finset.mem_filter.mp hx).2.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, hB_sub hv⟩, by simp [hv, Finset.disjoint_right.mp hdisj hv], rfl⟩)
    rw [Finset.prod_ite, Finset.prod_const, hcard1, Finset.prod_ite, Finset.prod_const,
      Finset.filter_filter, hcard2]; simp
  let covCount : (α → Bool) → ℕ :=
    fun f ↦ (U.filter (fun AB ↦ AB.1 ⊆ subsetOf f ∧ Disjoint AB.2 (subsetOf f))).card
  have havg_sum : ∑ f : α → Bool, weight f * (covCount f : ℝ) =
      (U.card : ℝ) * (p ^ a * (1 - p) ^ b) := by
    have hterm : ∀ f : α → Bool, weight f * (covCount f : ℝ) =
        ∑ AB ∈ U, if AB.1 ⊆ subsetOf f ∧ Disjoint AB.2 (subsetOf f) then weight f else 0 := by
      intro f; dsimp [covCount]; rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun AB _ ↦ by split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.sum_congr rfl hpair_prob]; simp
  obtain ⟨f_max, _, hf_max⟩ := Finset.exists_max_image Finset.univ covCount
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  have hmax_le : (U.card : ℝ) * (p ^ a * (1 - p) ^ b) ≤ (covCount f_max : ℝ) :=
    havg_sum.symm.trans_le ((Finset.sum_le_sum fun f hf ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hf_max f hf)) (Finset.prod_nonneg fun x _ ↦ hcoin_nn (f x))).trans_eq
      (by rw [← Finset.sum_mul, hweight_sum, one_mul]))
  refine ⟨subsetOf f_max, fun v hv ↦ by rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2, ?_⟩
  have hpart : (covCount f_max : ℝ) +
      ((U.filter (fun AB ↦ ¬ (AB.1 ⊆ subsetOf f_max ∧
        Disjoint AB.2 (subsetOf f_max)))).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast (by
      rw [add_comm, show U.filter (fun AB ↦ ¬ (AB.1 ⊆ subsetOf f_max ∧
          Disjoint AB.2 (subsetOf f_max))) =
          U \ U.filter (fun AB ↦ AB.1 ⊆ subsetOf f_max ∧ Disjoint AB.2 (subsetOf f_max)) by
        ext AB; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U) :
      covCount f_max + (U.filter (fun AB ↦ ¬ (AB.1 ⊆ subsetOf f_max ∧
        Disjoint AB.2 (subsetOf f_max)))).card = U.card)
  rw [rpow_neg_logicalSemanticEntropy_eq ha hb] at hmax_le
  linarith [show (U.card : ℝ) * (1 - (2 : ℝ) ^ (-logicalSemanticEntropy (a : ℝ) (b : ℝ))) =
    (U.card : ℝ) - (U.card : ℝ) * (2 : ℝ) ^ (-logicalSemanticEntropy (a : ℝ) (b : ℝ)) by ring]

/-- Existence of an approximating-kernel codebook `code ⊆ R.powerset` of size at most
$\lfloor 2^m \ln 4 \cdot 2^{2^m \Lambda(a/2^m, b/2^m)} \rfloor + 1$ separating every pair of
disjoint subsets `A, B ⊆ R` with `|A| = a` and `|B| = b`. -/
theorem exists_covering_codebook {m : ℕ} (R : Finset (Assignment m)) (a b : ℕ)
    (hab : a + b ≤ R.card) :
    ∃ code : Finset (Finset (Assignment m)),
      (∀ C ∈ code, C ⊆ R) ∧
      code.card ≤ Nat.floor ((2 : ℝ) ^ m * Real.log 4 *
        (2 : ℝ) ^ ((2 : ℝ) ^ m *
          logicalSemanticEntropy ((a : ℝ) / (2 : ℝ) ^ m) ((b : ℝ) / (2 : ℝ) ^ m))) + 1 ∧
      ∀ A B, A ⊆ R → B ⊆ R → A.card = a → B.card = b → Disjoint A B →
        ∃ C ∈ code, A ⊆ C ∧ Disjoint B C := by
  classical
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨{∅}, fun C hC ↦ (Finset.mem_singleton.mp hC).symm ▸ Finset.empty_subset R, by simp,
      fun A B _ _ hA _ _ ↦ ⟨∅, Finset.mem_singleton_self ∅,
        (Finset.card_eq_zero.mp hA).symm ▸ Finset.Subset.refl ∅, Finset.disjoint_empty_right B⟩⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine ⟨{R}, fun C hC ↦ (Finset.mem_singleton.mp hC).symm ▸ Finset.Subset.refl R, by simp,
      fun A B hAR _ _ hB _ ↦ ⟨R, Finset.mem_singleton_self R, hAR,
        (Finset.card_eq_zero.mp hB).symm ▸ Finset.disjoint_empty_left R⟩⟩
  let pairs : Finset (Finset (Assignment m) × Finset (Assignment m)) :=
    (R.powerset ×ˢ R.powerset).filter
      (fun AB ↦ AB.1.card = a ∧ AB.2.card = b ∧ Disjoint AB.1 AB.2)
  let uncov : Finset (Finset (Assignment m)) →
      Finset (Finset (Assignment m) × Finset (Assignment m)) :=
    fun code ↦ pairs.filter (fun AB ↦ ∀ C ∈ code, ¬ (AB.1 ⊆ C ∧ Disjoint AB.2 C))
  let q : ℝ := (2 : ℝ) ^ (-logicalSemanticEntropy (a : ℝ) (b : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have h1mq_nn : 0 ≤ 1 - q := sub_nonneg.mpr <| by
    have hent_nn : 0 ≤ logicalSemanticEntropy (a : ℝ) (b : ℝ) :=
      logicalSemanticEntropy_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_zero 2)
  have hiter : ∀ k : ℕ, ∃ code : Finset (Finset (Assignment m)), (∀ C ∈ code, C ⊆ R) ∧
      code.card ≤ k ∧ ((uncov code).card : ℝ) ≤ (pairs.card : ℝ) * (1 - q) ^ k := by
    intro k; induction k with
    | zero =>
      refine ⟨∅, by simp, le_rfl, ?_⟩
      rw [show uncov ∅ = pairs by ext AB; simp [uncov]]; simp
    | succ k ih =>
      obtain ⟨code, hsub, hcard, hunc⟩ := ih
      have hU : ∀ AB ∈ uncov code,
          AB.1 ⊆ R ∧ AB.2 ⊆ R ∧ AB.1.card = a ∧ AB.2.card = b ∧ Disjoint AB.1 AB.2 := by
        intro AB hAB
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hAB).1 with ⟨hpow, ha', hb', hdisj⟩
        rcases Finset.mem_product.mp hpow with ⟨h1, h2⟩
        exact ⟨Finset.mem_powerset.mp h1, Finset.mem_powerset.mp h2, ha', hb', hdisj⟩
      obtain ⟨C, hCR, hstep⟩ := exists_greedy_covering_step R ha hb (uncov code) hU
      refine ⟨insert C code, fun D hD ↦ ?_,
        (Finset.card_insert_le C code).trans (Nat.succ_le_succ hcard), ?_⟩
      · rcases Finset.mem_insert.mp hD with rfl | hD'
        · exact hCR
        · exact hsub D hD'
      · rw [show uncov (insert C code) =
          (uncov code).filter (fun AB ↦ ¬ (AB.1 ⊆ C ∧ Disjoint AB.2 C)) by
          ext AB; simp only [uncov, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]; tauto]
        exact hstep.trans
          ((mul_le_mul_of_nonneg_right hunc h1mq_nn).trans_eq (by rw [pow_succ]; ring))
  let T : ℝ := (2 : ℝ) ^ m * Real.log 4 *
    (2 : ℝ) ^ ((2 : ℝ) ^ m *
      logicalSemanticEntropy ((a : ℝ) / (2 : ℝ) ^ m) ((b : ℝ) / (2 : ℝ) ^ m))
  let K : ℕ := Nat.floor T + 1
  obtain ⟨code, hsub, hcard, hunc⟩ := hiter K
  have hKq : (2 : ℝ) ^ m * Real.log 4 < (K : ℝ) * q := by
    have hscale : (2 : ℝ) ^ m *
        logicalSemanticEntropy ((a : ℝ) / (2 : ℝ) ^ m) ((b : ℝ) / (2 : ℝ) ^ m) =
        logicalSemanticEntropy (a : ℝ) (b : ℝ) := by
      rw [← logicalSemanticEntropy_smul (by positivity) (by positivity) (by positivity),
        mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
    rw [show (2 : ℝ) ^ m * Real.log 4 = T * q by
      dsimp [T, q]; rw [hscale, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        add_neg_cancel, Real.rpow_zero, mul_one]]
    exact mul_lt_mul_of_pos_right (by dsimp [K]; push_cast; exact Nat.lt_floor_add_one T) hq_pos
  have hexp_bound : (1 - q) ^ K < ((4 : ℝ) ^ (2 ^ m))⁻¹ := by
    have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
    have h2 : (1 - q) ^ K ≤ Real.exp (-(K : ℝ) * q) :=
      (pow_le_pow_left₀ h1mq_nn h1 K).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have h4 : Real.exp (-((2 : ℝ) ^ m * Real.log 4)) = ((4 : ℝ) ^ (2 ^ m))⁻¹ := by
      rw [Real.exp_neg, mul_comm ((2 : ℝ) ^ m),
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.rpow_natCast (4 : ℝ) (2 ^ m)]
      norm_num
    exact lt_of_le_of_lt h2 ((Real.exp_lt_exp.mpr (by linarith)).trans_eq h4)
  have hpairs_le : (pairs.card : ℝ) ≤ (4 : ℝ) ^ (2 ^ m) := by
    have hsub_pow : pairs.card ≤ (R.powerset ×ˢ R.powerset).card := Finset.card_filter_le _ _
    rw [Finset.card_product, Finset.card_powerset] at hsub_pow
    exact_mod_cast hsub_pow.trans ((by rw [← Nat.mul_pow] : 2 ^ R.card * 2 ^ R.card = 4 ^ R.card) ▸
      Nat.pow_le_pow_right (by decide : 1 ≤ 4) (card_finset_assignment_le m R))
  have hunc_lt_nat : (uncov code).card < 1 := by
    have hpow4_pos : (0 : ℝ) < (4 : ℝ) ^ (2 ^ m) := by positivity
    exact_mod_cast (by
      calc ((uncov code).card : ℝ) ≤ (pairs.card : ℝ) * (1 - q) ^ K := hunc
        _ ≤ (4 : ℝ) ^ (2 ^ m) * (1 - q) ^ K :=
            mul_le_mul_of_nonneg_right hpairs_le (pow_nonneg h1mq_nn K)
        _ < (4 : ℝ) ^ (2 ^ m) * ((4 : ℝ) ^ (2 ^ m))⁻¹ := mul_lt_mul_of_pos_left hexp_bound hpow4_pos
        _ = 1 := mul_inv_cancel₀ hpow4_pos.ne' : ((uncov code).card : ℝ) < 1)
  refine ⟨code, hsub, hcard, fun A B hAR hBR hA hB hdisj ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hpos : 0 < (uncov code).card := Finset.card_pos.mpr ⟨(A, B), by
    simp only [uncov, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨⟨hAR, hBR⟩, hA, hB, hdisj⟩, fun C hC hAC ↦ hnot C hC hAC.1 hAC.2⟩⟩
  omega

end GreedyCodebook

/-! ### Known-Receiver One-Way Protocol and Achievability -/

section KnownReceiver

/-- Size upper bound
$M(m, a, b) = \lfloor 2^m \ln 4 \cdot 2^{2^m \Lambda(a/2^m, b/2^m)} \rfloor + 1$ for the
known-receiver approximating-kernel codebook. -/
noncomputable def codebookBound (m a b : ℕ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ m * Real.log 4 *
    (2 : ℝ) ^ ((2 : ℝ) ^ m *
      logicalSemanticEntropy ((a : ℝ) / (2 : ℝ) ^ m) ((b : ℝ) / (2 : ℝ) ^ m))) + 1

/-- Definitional unfolding of `codebookBound`. -/
lemma codebookBound_def (m a b : ℕ) :
    codebookBound m a b =
      Nat.floor ((2 : ℝ) ^ m * Real.log 4 *
        (2 : ℝ) ^ ((2 : ℝ) ^ m *
          logicalSemanticEntropy ((a : ℝ) / (2 : ℝ) ^ m) ((b : ℝ) / (2 : ℝ) ^ m))) + 1 :=
  rfl

/-- Fixed bit-length $\lceil \log_2 M(m, a, b) \rceil$ used to index the known-receiver codebook. -/
noncomputable def codebookLen (m a b : ℕ) : ℕ :=
  Nat.clog 2 (codebookBound m a b)

/-- Definitional unfolding of `codebookLen`. -/
lemma codebookLen_def (m a b : ℕ) :
    codebookLen m a b = Nat.clog 2 (codebookBound m a b) :=
  rfl

private lemma codebookBound_pos (m a b : ℕ) : 1 ≤ codebookBound m a b := Nat.le_add_left 1 _

private lemma codebookBound_le_pow_codebookLen (m a b : ℕ) :
    codebookBound m a b ≤ 2 ^ codebookLen m a b :=
  Nat.le_pow_clog (by decide : 1 < 2) (codebookBound m a b)

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  exact (Real.log_lt_log (by norm_num) hexp).le.trans_eq (Real.log_exp 2)

private lemma codebookLen_le (m a b : ℕ) :
    (codebookLen m a b : ℝ) ≤
      (2 : ℝ) ^ m *
        logicalSemanticEntropy ((a : ℝ) / (2 : ℝ) ^ m) ((b : ℝ) / (2 : ℝ) ^ m) +
        (m : ℝ) + 2 := by
  let ent : ℝ := logicalSemanticEntropy ((a : ℝ) / (2 : ℝ) ^ m) ((b : ℝ) / (2 : ℝ) ^ m)
  have hent_nn : 0 ≤ ent := logicalSemanticEntropy_nonneg (by positivity) (by positivity)
  let Z : ℝ := (2 : ℝ) ^ m * Real.log 4 * (2 : ℝ) ^ ((2 : ℝ) ^ m * ent)
  have hZ_nn : 0 ≤ Z := by have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity
  have hZ_le : Z ≤ (2 : ℝ) ^ ((m : ℝ) + 1 + (2 : ℝ) ^ m * ent) := by
    calc Z ≤ (2 : ℝ) ^ m * 2 * (2 : ℝ) ^ ((2 : ℝ) ^ m * ent) := by
          dsimp [Z]; gcongr; exact log_four_le_two
      _ = (2 : ℝ) ^ ((m : ℝ) + 1 + (2 : ℝ) ^ m * ent) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_one]
  have hsub : ((codebookBound m a b - 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) + 1 + (2 : ℝ) ^ m * ent) := by
    rw [show codebookBound m a b - 1 = Nat.floor Z from Nat.add_sub_cancel _ 1]
    exact (Nat.floor_le hZ_nn).trans hZ_le
  have hclog := clog_two_le_of_sub_one_le_two_rpow (codebookBound_pos m a b) (by positivity) hsub
  rw [codebookLen_def]; dsimp [ent] at hclog; linarith

/-- Canonical approximating-kernel codebook selected for receiver kernel `R` and parameters
`(a, b)`. -/
noncomputable def coveringCodebook (m : ℕ) (R : Finset (Assignment m)) (a b : ℕ) :
    Finset (Finset (Assignment m)) :=
  if hab : a + b ≤ R.card then (exists_covering_codebook R a b hab).choose else ∅

/-- Definitional unfolding of `coveringCodebook`. -/
lemma coveringCodebook_def (m : ℕ) (R : Finset (Assignment m)) (a b : ℕ) :
    coveringCodebook m R a b =
      if hab : a + b ≤ R.card then (exists_covering_codebook R a b hab).choose else ∅ :=
  rfl

private lemma coveringCodebook_spec {m : ℕ} {R : Finset (Assignment m)} {a b : ℕ}
    (hab : a + b ≤ R.card) :
    (∀ C ∈ coveringCodebook m R a b, C ⊆ R) ∧
      (coveringCodebook m R a b).card ≤ codebookBound m a b ∧
      ∀ A B, A ⊆ R → B ⊆ R → A.card = a → B.card = b → Disjoint A B →
        ∃ C ∈ coveringCodebook m R a b, A ⊆ C ∧ Disjoint B C := by
  rw [coveringCodebook_def, dite_eq_left hab]
  exact (exists_covering_codebook R a b hab).choose_spec

/-- Known-receiver one-way encoder `f(q, s, r)` transmitting `(a, b, idx)` in fixed-length binary
blocks of lengths `m + 1`, `m + 1`, and `codebookLen m a b`. -/
noncomputable def knownReceiverEncoder (m : ℕ) (q s r : Formula m) : List Bool :=
  let a := (kernel s).card
  let b := (kernel r \ kernel q).card
  let code := coveringCodebook m (kernel r) a b
  let idx :=
    if h : ∃ C ∈ code, kernel s ⊆ C ∧ Disjoint (kernel r \ kernel q) C then
      code.toList.idxOf h.choose
    else 0
  natToBits (m + 1) a ++ (natToBits (m + 1) b ++ natToBits (codebookLen m a b) idx)

/-- Definitional unfolding of `knownReceiverEncoder`. -/
lemma knownReceiverEncoder_def (m : ℕ) (q s r : Formula m) :
    knownReceiverEncoder m q s r =
      let a := (kernel s).card
      let b := (kernel r \ kernel q).card
      let code := coveringCodebook m (kernel r) a b
      let idx :=
        if h : ∃ C ∈ code, kernel s ⊆ C ∧ Disjoint (kernel r \ kernel q) C then
          code.toList.idxOf h.choose
        else 0
      natToBits (m + 1) a ++ (natToBits (m + 1) b ++ natToBits (codebookLen m a b) idx) :=
  rfl

/-- Known-receiver one-way decoder `g(r, w)` parsing `(a, b, idx)` and reconstructing the
exemplary formula `formulaOfKernel C` for the `idx`-th codebook set. -/
noncomputable def knownReceiverDecoder (m : ℕ) (r : Formula m) (w : List Bool) : Formula m :=
  let a := bitsToNat (w.take (m + 1))
  let rest := w.drop (m + 1)
  let b := bitsToNat (rest.take (m + 1))
  let idx := bitsToNat (rest.drop (m + 1))
  let C := ((coveringCodebook m (kernel r) a b).toList[idx]?).getD ∅
  formulaOfKernel C

/-- Definitional unfolding of `knownReceiverDecoder`. -/
lemma knownReceiverDecoder_def (m : ℕ) (r : Formula m) (w : List Bool) :
    knownReceiverDecoder m r w =
      let a := bitsToNat (w.take (m + 1))
      let rest := w.drop (m + 1)
      let b := bitsToNat (rest.take (m + 1))
      let idx := bitsToNat (rest.drop (m + 1))
      let C := ((coveringCodebook m (kernel r) a b).toList[idx]?).getD ∅
      formulaOfKernel C :=
  rfl

/-- `knownReceiverEncoder m` is prefix-free on all triples `(s, q, r)`. -/
theorem knownReceiver_prefixFree_univ (m : ℕ) :
    IsOneWayPrefixFree m (knownReceiverEncoder m) Set.univ := by
  intro r _ ⟨s₁, q₁, _, hw₁⟩ _ ⟨s₂, q₂, _, hw₂⟩ hpref
  rw [← hw₁, ← hw₂] at hpref ⊢
  rw [knownReceiverEncoder_def, knownReceiverEncoder_def] at hpref ⊢
  dsimp only at hpref ⊢
  rcases hpref with ⟨t, ht⟩
  rw [List.append_assoc] at ht
  obtain ⟨hu_eq, hvw⟩ := List.append_inj ht (by simp [natToBits_length])
  have ha_eq := natToBits_injective (card_finset_assignment_lt_pow_succ m (kernel s₁))
    (card_finset_assignment_lt_pow_succ m (kernel s₂)) hu_eq
  rw [List.append_assoc] at hvw
  obtain ⟨hv_eq, hw⟩ := List.append_inj hvw (by simp [natToBits_length])
  have hb_eq := natToBits_injective (card_finset_assignment_lt_pow_succ m (kernel r \ kernel q₁))
    (card_finset_assignment_lt_pow_succ m (kernel r \ kernel q₂)) hv_eq
  have hlen := congrArg List.length hw
  simp only [List.length_append, natToBits_length, ha_eq, hb_eq] at hlen
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ht0; simpa using ht

/-- `knownReceiverEncoder m` satisfies `IsOneWayPrefixFree` on the entailment-chain support
`{x | x.1 ⊢ x.2.1 ∧ x.2.1 ⊢ x.2.2}`. -/
theorem knownReceiver_prefixFree (m : ℕ) :
    IsOneWayPrefixFree m (knownReceiverEncoder m)
      {x | PropositionalLogic.Entails x.1 x.2.1 ∧ PropositionalLogic.Entails x.2.1 x.2.2} := by
  intro r _ ⟨s₁, q₁, _, hw₁⟩ _ ⟨s₂, q₂, _, hw₂⟩ hpref
  exact knownReceiver_prefixFree_univ m r _ ⟨s₁, q₁, Set.mem_univ _, hw₁⟩
    _ ⟨s₂, q₂, Set.mem_univ _, hw₂⟩ hpref

/-- Strong one-way correctness of `(knownReceiverEncoder m, knownReceiverDecoder m)` whenever
`s ⊢ q` and `q ⊢ r`. -/
theorem knownReceiver_correct (m : ℕ) {s q r : Formula m}
    (hsq : PropositionalLogic.Entails s q) (hqr : PropositionalLogic.Entails q r) :
    IsOneWayCorrect m (knownReceiverEncoder m) (knownReceiverDecoder m) s q r := by
  have hsub_sq : kernel s ⊆ kernel q := (entails_iff_kernel_subset s q).mp hsq
  have hsub_sr : kernel s ⊆ kernel r := hsub_sq.trans ((entails_iff_kernel_subset q r).mp hqr)
  have hdisj : Disjoint (kernel r \ kernel q) (kernel s) :=
    Finset.disjoint_left.mpr fun _ hv_diff hv_s ↦ (Finset.mem_sdiff.mp hv_diff).2 (hsub_sq hv_s)
  have hab : (kernel s).card + (kernel r \ kernel q).card ≤ (kernel r).card := by
    rw [← Finset.card_union_of_disjoint hdisj.symm]
    exact Finset.card_le_card (Finset.union_subset hsub_sr Finset.sdiff_subset)
  obtain ⟨hcode_sub, hcode_card, hcode_cov⟩ := coveringCodebook_spec (m := m) hab
  have hex :=
    hcode_cov (kernel s) (kernel r \ kernel q) hsub_sr Finset.sdiff_subset rfl rfl hdisj.symm
  let C := hex.choose
  have hC_mem := hex.choose_spec.1
  let code := coveringCodebook m (kernel r) (kernel s).card (kernel r \ kernel q).card
  let idx := code.toList.idxOf C
  have hidx_lt_len : idx < code.toList.length :=
    List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hC_mem)
  have hidx_lt_pow : idx < 2 ^ codebookLen m (kernel s).card (kernel r \ kernel q).card :=
    lt_of_lt_of_le (by simpa [Finset.length_toList] using hidx_lt_len)
      (hcode_card.trans (codebookBound_le_pow_codebookLen _ _ _))
  have hdec : knownReceiverDecoder m r (knownReceiverEncoder m q s r) = formulaOfKernel C := by
    rw [knownReceiverEncoder_def]; dsimp only; rw [dite_eq_left hex, knownReceiverDecoder_def]
    dsimp only
    rw [take_natToBits_append,
      bitsToNat_natToBits (card_finset_assignment_lt_pow_succ m (kernel s)),
      drop_natToBits_append, take_natToBits_append,
      bitsToNat_natToBits (card_finset_assignment_lt_pow_succ m (kernel r \ kernel q)),
      drop_natToBits_append, bitsToNat_natToBits hidx_lt_pow]
    change formulaOfKernel ((code.toList[idx]?).getD ∅) = formulaOfKernel C
    rw [List.getElem?_eq_getElem hidx_lt_len, Option.getD_some, List.getElem_idxOf]
  rw [isOneWayCorrect_def, hdec]
  refine ⟨?_, ?_⟩
  · rw [entails_iff_kernel_subset, kernel_formulaOfKernel]; exact hex.choose_spec.2.1
  · rw [entails_iff_kernel_subset, kernel_formulaOfKernel]
    exact fun v hvC ↦ by_contra fun hvq ↦ Finset.disjoint_right.mp hex.choose_spec.2.2 hvC
      (Finset.mem_sdiff.mpr ⟨hcode_sub C hC_mem hvC, hvq⟩)

private lemma knownReceiverEncoder_length_le (m : ℕ) (q s r : Formula m) :
    ((knownReceiverEncoder m q s r).length : ℝ) ≤
      (2 : ℝ) ^ m *
        logicalSemanticEntropy (((kernel s).card : ℝ) / (2 : ℝ) ^ m)
          (((kernel r \ kernel q).card : ℝ) / (2 : ℝ) ^ m) +
        (3 * (m : ℝ) + 4) := by
  have hlen : (knownReceiverEncoder m q s r).length =
      (m + 1) + ((m + 1) + codebookLen m (kernel s).card (kernel r \ kernel q).card) := by
    rw [knownReceiverEncoder_def]; dsimp only; simp [List.length_append, natToBits_length]
  rw [hlen]; push_cast
  linarith [codebookLen_le m (kernel s).card (kernel r \ kernel q).card]

/-- One-way achievability for the known-receiver setting (`s ⊢ q` and `q ⊢ r` on `μ.support`):
`knownReceiverEncoder` and `knownReceiverDecoder` achieve expected communication cost bounded by
$\Lambda(p_s, p_r - p_q) + (3m + 5)/2^m$. -/
theorem knownReceiver_achievability (m : ℕ) (μ : PMF (Formula m × Formula m × Formula m))
    (hsupp : ∀ x ∈ μ.support,
      PropositionalLogic.Entails x.1 x.2.1 ∧ PropositionalLogic.Entails x.2.1 x.2.2) :
    ∃ (f : Formula m → Formula m → Formula m → List Bool)
      (g : Formula m → List Bool → Formula m),
      IsOneWayPrefixFree m f μ.support ∧
      (∀ x ∈ μ.support, IsOneWayCorrect m f g x.1 x.2.1 x.2.2) ∧
      Summable (fun x ↦ (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) ∧
      (∑' x, (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) / (2 : ℝ) ^ m ≤
        logicalSemanticEntropy (expectedNormKernelSize μ Prod.fst)
          (expectedNormKernelSize μ (fun x ↦ x.2.2) - expectedNormKernelSize μ (fun x ↦ x.2.1)) +
          (3 * (m : ℝ) + 5) / (2 : ℝ) ^ m := by
  have hexp := expectation_div_pow_le_of_pointwise μ
    (fun x ↦ ((knownReceiverEncoder m x.2.1 x.1 x.2.2).length : ℝ))
    (fun x ↦ kernel x.1) (fun x ↦ kernel x.2.2 \ kernel x.2.1) (fun x ↦ (μ x).toReal)
    (fun _ ↦ Nat.cast_nonneg _) (ENNReal.summable_toReal μ.tsum_coe_ne_top)
    (tsum_pmf_toReal_eq_one μ).le
    (fun x ↦ (mul_le_of_le_mul_add (ENNReal.toReal_nonneg : 0 ≤ (μ x).toReal)
      (knownReceiverEncoder_length_le m x.2.1 x.1 x.2.2)).trans
      (le_add_of_nonneg_right ENNReal.toReal_nonneg))
    rfl (tsum_pmf_mul_sdiff_kernel_eq μ (fun x ↦ x.2.1) (fun x ↦ x.2.2)
      (fun x hx ↦ (hsupp x hx).2))
  refine ⟨knownReceiverEncoder m, knownReceiverDecoder m,
    fun r _ ⟨s₁, q₁, _, hw₁⟩ _ ⟨s₂, q₂, _, hw₂⟩ hpref ↦ knownReceiver_prefixFree_univ m r
      _ ⟨s₁, q₁, Set.mem_univ _, hw₁⟩ _ ⟨s₂, q₂, Set.mem_univ _, hw₂⟩ hpref,
    fun x hx ↦ knownReceiver_correct m (hsupp x hx).1 (hsupp x hx).2, hexp.1, ?_⟩
  have h := hexp.2
  rwa [show (3 * (m : ℝ) + 4 + 1) / (2 : ℝ) ^ m = (3 * (m : ℝ) + 5) / (2 : ℝ) ^ m by ring] at h

end KnownReceiver

/-! ### Unknown-Receiver Hash-Binning Protocol and 5-Round Interactive Achievability -/

section UnknownReceiver

/-- Number of hash bins $\max(1, \lceil 2^m \binom{k_r}{k_s} \rceil)$ for kernel sizes
`(k_s, k_r)`. -/
noncomputable def numBins (m k_s k_r : ℕ) : ℕ :=
  max 1 (Nat.ceil ((2 : ℝ) ^ m * (Nat.choose k_r k_s : ℝ)))

/-- Definitional unfolding of `numBins`. -/
lemma numBins_def (m k_s k_r : ℕ) :
    numBins m k_s k_r = max 1 (Nat.ceil ((2 : ℝ) ^ m * (Nat.choose k_r k_s : ℝ))) :=
  rfl

/-- Fixed bit-length $\lceil \log_2 \mathrm{numBins}(m, k_s, k_r) \rceil$ of a hash bin index. -/
noncomputable def hashBinLen (m k_s k_r : ℕ) : ℕ :=
  Nat.clog 2 (numBins m k_s k_r)

/-- Definitional unfolding of `hashBinLen`. -/
lemma hashBinLen_def (m k_s k_r : ℕ) :
    hashBinLen m k_s k_r = Nat.clog 2 (numBins m k_s k_r) :=
  rfl

private lemma numBins_pos (m k_s k_r : ℕ) : 1 ≤ numBins m k_s k_r := le_max_left 1 _

private lemma numBins_le_pow_hashBinLen (m k_s k_r : ℕ) :
    numBins m k_s k_r ≤ 2 ^ hashBinLen m k_s k_r :=
  Nat.le_pow_clog (by decide : 1 < 2) (numBins m k_s k_r)

private lemma hashBinLen_le {m k_s k_r : ℕ} (hkr : k_s ≤ k_r) :
    (hashBinLen m k_s k_r : ℝ) ≤
      (m : ℝ) + 1 + logicalSemanticEntropy (k_s : ℝ) ((k_r - k_s : ℕ) : ℝ) := by
  let ent : ℝ := logicalSemanticEntropy (k_s : ℝ) ((k_r - k_s : ℕ) : ℝ)
  have hent_nn : 0 ≤ ent := logicalSemanticEntropy_nonneg (Nat.cast_nonneg k_s) (Nat.cast_nonneg _)
  have hsub : ((numBins m k_s k_r - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) + ent) := by
    let X : ℝ := (2 : ℝ) ^ m * (Nat.choose k_r k_s : ℝ)
    by_cases hceil : Nat.ceil X ≤ 1
    · rw [show numBins m k_s k_r = 1 from max_eq_left hceil]
      simp [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · push Not at hceil
      rw [Nat.cast_sub (numBins_pos m k_s k_r),
        show numBins m k_s k_r = Nat.ceil X from max_eq_right hceil.le, Nat.cast_one]
      have hch_le : (Nat.choose k_r k_s : ℝ) ≤ (2 : ℝ) ^ ent := by
        conv_lhs => rw [(Nat.add_sub_of_le hkr).symm]
        exact choose_le_two_rpow_logicalSemanticEntropy k_s (k_r - k_s)
      calc (Nat.ceil X : ℝ) - 1 ≤ X := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ X)]
        _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ ent := by dsimp [X]; gcongr
        _ = (2 : ℝ) ^ ((m : ℝ) + ent) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hclog := clog_two_le_of_sub_one_le_two_rpow (numBins_pos m k_s k_r) (by positivity) hsub
  rw [hashBinLen_def]; dsimp [ent] at hclog; linarith

/-- Predicate asserting that `h_single` causes a hash collision for `K_s` among subsets of `K_r`
of cardinality `k_s`. -/
def HashCollides {m k_s k_r : ℕ}
    (h_single : {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r))
    (K_s : {K : Finset (Assignment m) // K.card = k_s}) (K_r : Finset (Assignment m)) : Prop :=
  ∃ K' : {K : Finset (Assignment m) // K.card = k_s},
    K'.1 ⊆ K_r ∧ K' ≠ K_s ∧ h_single K' = h_single K_s

/-- Definitional unfolding of `HashCollides`. -/
lemma hashCollides_def {m k_s k_r : ℕ}
    (h_single : {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r))
    (K_s : {K : Finset (Assignment m) // K.card = k_s}) (K_r : Finset (Assignment m)) :
    HashCollides h_single K_s K_r =
      ∃ K' : {K : Finset (Assignment m) // K.card = k_s},
        K'.1 ⊆ K_r ∧ K' ≠ K_s ∧ h_single K' = h_single K_s :=
  rfl

/-- Decidability of `HashCollides` via finite enumeration over `{K // K.card = k_s}`. -/
noncomputable instance instDecidableHashCollides {m k_s k_r : ℕ}
    (h_single : {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r))
    (K_s : {K : Finset (Assignment m) // K.card = k_s}) (K_r : Finset (Assignment m)) :
    Decidable (HashCollides h_single K_s K_r) :=
  Fintype.decidableExistsFintype

private lemma card_hashCollides_le (m k_s k_r : ℕ)
    (K_s : {K : Finset (Assignment m) // K.card = k_s}) (K_r : Finset (Assignment m))
    (hKr : K_r.card = k_r) :
    ((Finset.univ.filter (fun h_single :
        {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r) ↦
        HashCollides h_single K_s K_r)).card : ℝ) ≤
      (Fintype.card ({K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r)) : ℝ) *
        (2 : ℝ) ^ (-(m : ℝ)) := by
  let Dom := {K : Finset (Assignment m) // K.card = k_s}
  let Bin := Fin (numBins m k_s k_r)
  let B := numBins m k_s k_r
  let D := Fintype.card Dom
  have hD_pos : 1 ≤ D := Fintype.card_pos_iff.mpr ⟨K_s⟩
  let otherSubsets : Finset Dom := Finset.univ.filter (fun K' : Dom ↦ K'.1 ⊆ K_r ∧ K' ≠ K_s)
  have hother_card : otherSubsets.card ≤ Nat.choose k_r k_s := by
    rw [← hKr, ← Finset.card_powersetCard k_s K_r]
    exact Finset.card_le_card_of_injOn (fun K' : Dom ↦ K'.1)
      (fun K' hK' ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hK').2.1, K'.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  have hfiber_card : ∀ K' : Dom, K' ≠ K_s →
      (Finset.univ.filter (fun h_single : Dom → Bin ↦ h_single K' = h_single K_s)).card =
        B ^ (D - 1) := by
    intro K' hne
    have hRest_card : Fintype.card {x : Dom // x ≠ K'} = D - 1 := by
      rw [Fintype.card_subtype,
        show Finset.univ.filter (fun x : Dom ↦ x ≠ K') = Finset.univ.erase K' by ext x; simp,
        Finset.card_erase_of_mem (Finset.mem_univ K'), Finset.card_univ]
    let e : ({x : Dom // x ≠ K'} → Bin) ≃ {h_single : Dom → Bin // h_single K' = h_single K_s} :=
      { toFun := fun g ↦
          ⟨fun x ↦ if hx : x = K' then g ⟨K_s, hne.symm⟩ else g ⟨x, hx⟩, by simp [hne.symm]⟩
        invFun := fun h_single y ↦ h_single.1 y.1
        left_inv := fun g ↦ by funext y; simp [y.2]
        right_inv := fun h_single ↦ by
          apply Subtype.ext; funext x
          by_cases hx : x = K'
          · subst hx; simp [h_single.2]
          · simp [hx] }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      hRest_card]
  have hunion : Finset.univ.filter (fun h_single : Dom → Bin ↦ HashCollides h_single K_s K_r) =
      otherSubsets.biUnion (fun K' ↦
        Finset.univ.filter (fun h_single : Dom → Bin ↦ h_single K' = h_single K_s)) := by
    ext h_single
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨K', h1, h2, h3⟩
      exact ⟨K', by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h1, h2⟩,
        by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h3⟩⟩
    · rintro ⟨K', hK', h3⟩
      rw [Finset.mem_filter] at hK' h3
      exact ⟨K', hK'.2.1, hK'.2.2, h3.2⟩
  have hcard_le : (Finset.univ.filter (fun h_single : Dom → Bin ↦
      HashCollides h_single K_s K_r)).card ≤ Nat.choose k_r k_s * B ^ (D - 1) := by
    rw [hunion]
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_congr rfl fun K' hK' ↦ hfiber_card K' (Finset.mem_filter.mp hK').2.2]
    simpa using Nat.mul_le_mul_right _ hother_card
  have hB_ge : (2 : ℝ) ^ m * (Nat.choose k_r k_s : ℝ) ≤ (B : ℝ) := by
    dsimp [B, numBins]; exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hch_le : (Nat.choose k_r k_s : ℝ) ≤ (B : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hB_ge
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(m : ℝ)))
    rwa [mul_comm ((2 : ℝ) ^ m), mul_assoc, ← Real.rpow_natCast (2 : ℝ) m,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, mul_one] at hmul
  rw [show (Fintype.card (Dom → Bin) : ℝ) = ((B ^ D : ℕ) : ℝ) by
      rw [Fintype.card_fun, Fintype.card_fin],
    show D = (D - 1) + 1 by omega, pow_succ]
  push_cast
  calc ((Finset.univ.filter (fun h_single : Dom → Bin ↦
        HashCollides h_single K_s K_r)).card : ℝ)
      ≤ (Nat.choose k_r k_s : ℝ) * (B : ℝ) ^ (D - 1) := by exact_mod_cast hcard_le
    _ ≤ ((B : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) * (B : ℝ) ^ (D - 1) :=
        mul_le_mul_of_nonneg_right hch_le (by positivity)
    _ = (B : ℝ) ^ (D - 1) * (B : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by ring

private lemma exists_good_hash_single (m : ℕ) (μ : PMF (Formula m × Formula m × Formula m))
    (k_s k_r : ℕ) :
    ∃ h_single : {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r),
      (∑' x, if h_ev : (kernel x.1).card = k_s ∧ (kernel x.2.2).card = k_r ∧
          kernel x.1 ⊆ kernel x.2.2 then
        if HashCollides h_single ⟨kernel x.1, h_ev.1⟩ (kernel x.2.2) then (μ x).toReal else 0
      else 0) ≤
        (2 : ℝ) ^ (-(m : ℝ)) *
          (∑' x, if (kernel x.1).card = k_s ∧ (kernel x.2.2).card = k_r ∧
              kernel x.1 ⊆ kernel x.2.2 then (μ x).toReal else 0) := by
  let Dom := {K : Finset (Assignment m) // K.card = k_s}
  let Bin := Fin (numBins m k_s k_r)
  let zeroBin : Bin := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (numBins_pos m k_s k_r)⟩
  let W : (Dom → Bin) → ℝ := fun h_single ↦
    ∑' x, if h_ev : (kernel x.1).card = k_s ∧ (kernel x.2.2).card = k_r ∧
        kernel x.1 ⊆ kernel x.2.2 then
      if HashCollides h_single ⟨kernel x.1, h_ev.1⟩ (kernel x.2.2) then (μ x).toReal else 0
    else 0
  have hsumm_mu := ENNReal.summable_toReal μ.tsum_coe_ne_top
  have hsumm_W : ∀ h_single : Dom → Bin, Summable (fun x ↦
      if h_ev : (kernel x.1).card = k_s ∧ (kernel x.2.2).card = k_r ∧
          kernel x.1 ⊆ kernel x.2.2 then
        if HashCollides h_single ⟨kernel x.1, h_ev.1⟩ (kernel x.2.2) then (μ x).toReal else 0
      else 0) := fun _ ↦ Summable.of_nonneg_of_le
    (fun x ↦ by split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl)
    (fun x ↦ by split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg) hsumm_mu
  have hsumm_ev := summable_pmf_ite μ (fun x ↦
    (kernel x.1).card = k_s ∧ (kernel x.2.2).card = k_r ∧ kernel x.1 ⊆ kernel x.2.2)
  have hsum_W : ∑ h_single : Dom → Bin, W h_single ≤
      (Fintype.card (Dom → Bin) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) *
        (∑' x, if (kernel x.1).card = k_s ∧ (kernel x.2.2).card = k_r ∧
            kernel x.1 ⊆ kernel x.2.2 then (μ x).toReal else 0) := by
    dsimp [W]
    rw [sum_tsum_eq_tsum_sum Finset.univ _ (fun h_single _ ↦ hsumm_W h_single), ← tsum_mul_left]
    refine (summable_sum (fun h_single _ ↦ hsumm_W h_single)).tsum_le_tsum (fun x ↦ ?_)
      (hsumm_ev.mul_left _)
    by_cases h_ev : (kernel x.1).card = k_s ∧ (kernel x.2.2).card = k_r ∧ kernel x.1 ⊆ kernel x.2.2
    · simp only [dite_eq_left h_ev, ite_eq_left h_ev]
      rw [show ∑ h_single : Dom → Bin,
          (if HashCollides h_single ⟨kernel x.1, h_ev.1⟩ (kernel x.2.2) then (μ x).toReal else 0) =
          ((Finset.univ.filter (fun h_single : Dom → Bin ↦
              HashCollides h_single ⟨kernel x.1, h_ev.1⟩ (kernel x.2.2))).card : ℝ) *
            (μ x).toReal by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp]
      exact mul_le_mul_of_nonneg_right
        (card_hashCollides_le m k_s k_r ⟨kernel x.1, h_ev.1⟩ (kernel x.2.2) h_ev.2.1)
        ENNReal.toReal_nonneg
    · simp [dite_eq_right h_ev, ite_eq_right h_ev]
  obtain ⟨h_min, _, hmin_le⟩ := Finset.exists_min_image Finset.univ W
    ⟨fun _ ↦ zeroBin, Finset.mem_univ _⟩
  refine ⟨h_min, ?_⟩
  have hle : (Fintype.card (Dom → Bin) : ℝ) * W h_min ≤
      (Fintype.card (Dom → Bin) : ℝ) * ((2 : ℝ) ^ (-(m : ℝ)) * _) :=
    (by simpa using Finset.sum_le_sum fun h_s (hh : h_s ∈ Finset.univ) ↦ hmin_le h_s hh :
      (Fintype.card (Dom → Bin) : ℝ) * W h_min ≤ ∑ h_single : Dom → Bin, W h_single).trans
      (by rw [mul_assoc] at hsum_W; exact hsum_W)
  exact le_of_mul_le_mul_left hle (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ ↦ zeroBin⟩)

/-- Existence of a family of hash functions `h k_s k_r` with conditional collision probability at
most $2^{-m}$ for every kernel-size pair `(k_s, k_r)` under `μ`. -/
theorem exists_good_hash_family (m : ℕ) (μ : PMF (Formula m × Formula m × Formula m)) :
    ∃ h : ∀ k_s k_r : ℕ,
      {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r),
      ∀ k_s k_r : ℕ,
        (∑' x, if h_ev : (kernel x.1).card = k_s ∧ (kernel x.2.2).card = k_r ∧
            kernel x.1 ⊆ kernel x.2.2 then
          if HashCollides (h k_s k_r) ⟨kernel x.1, h_ev.1⟩ (kernel x.2.2) then
            (μ x).toReal
          else 0
        else 0) ≤
          (2 : ℝ) ^ (-(m : ℝ)) *
            (∑' x, if (kernel x.1).card = k_s ∧ (kernel x.2.2).card = k_r ∧
                kernel x.1 ⊆ kernel x.2.2 then
              (μ x).toReal
            else 0) := by
  choose h hh using exists_good_hash_single m μ
  exact ⟨h, hh⟩

/-- Fixed `2^m`-bit indicator encoding of a kernel `K : Finset (Assignment m)`. -/
noncomputable def kernelToBits (m : ℕ) (K : Finset (Assignment m)) : List Bool :=
  let e : Assignment m ≃ Fin (2 ^ m) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
  (List.finRange (2 ^ m)).map (fun i ↦ decide (e.symm i ∈ K))

/-- Decodes a `2^m`-bit indicator word back into a subset of `Assignment m`. -/
noncomputable def bitsToKernel (m : ℕ) (bs : List Bool) : Finset (Assignment m) :=
  let e : Assignment m ≃ Fin (2 ^ m) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
  Finset.univ.filter (fun v : Assignment m ↦ (bs[(e v).1]?).getD false = true)

private lemma kernelToBits_length (m : ℕ) (K : Finset (Assignment m)) :
    (kernelToBits m K).length = 2 ^ m := by
  simp [kernelToBits]

private lemma bitsToKernel_kernelToBits (m : ℕ) (K : Finset (Assignment m)) :
    bitsToKernel m (kernelToBits m K) = K := by
  rw [bitsToKernel]
  ext v
  rw [Finset.mem_filter]
  have hlt : (Fintype.equivFinOfCardEq
      (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] :
        Fintype.card (Assignment m) = 2 ^ m) v).1 < (kernelToBits m K).length := by
    rw [kernelToBits_length]; exact (Fintype.equivFinOfCardEq _ v).2
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  simp [kernelToBits]

/-- Candidate subsets `K' ⊆ kernel r` of cardinality `k_s` matching hash bin index `binNat`. -/
noncomputable def hashCandidates (m : ℕ)
    (h : ∀ k_s k_r : ℕ,
      {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r))
    (r : Formula m) (k_s binNat : ℕ) :
    Finset {K : Finset (Assignment m) // K.card = k_s} :=
  (Finset.univ : Finset {K : Finset (Assignment m) // K.card = k_s}).filter
    (fun K' ↦ K'.1 ⊆ kernel r ∧ (h k_s (kernel r).card K').1 = binNat)

/-- 5-round interactive hash-binning protocol for the unknown-receiver regime:
- Round `0` (Alice): `[]` (`0` bits);
- Round `1` (Bob): `|kernel r|` (`m + 1` bits);
- Round `2` (Alice): `|kernel s|` (`m + 1` bits) concatenated with the hash bin index
  (`hashBinLen m k_s k_r` bits);
- Round `3` (Bob): `[false]` if a unique `K' ⊆ kernel r` of size `k_s` hashes to the received
  bin, and `[true]` otherwise (`1` bit);
- Round `4` (Alice): `[]` if round `3` is `[false]`, or the `2^m`-bit indicator of `kernel s`
  otherwise. -/
noncomputable def unknownReceiverProtocol (m : ℕ)
    (h : ∀ k_s k_r : ℕ,
      {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r)) :
    InteractiveProtocol m 5 where
  aliceSend t _ s _ τ :=
    if h0 : t.1 = 0 then []
    else if h2 : t.1 = 2 then
      let k_r := bitsToNat (τ ⟨1, by omega⟩)
      let k_s := (kernel s).card
      let bin := h k_s k_r ⟨kernel s, rfl⟩
      natToBits (m + 1) k_s ++ natToBits (hashBinLen m k_s k_r) bin.1
    else if h4 : t.1 = 4 then
      if τ ⟨3, by omega⟩ = [false] then [] else kernelToBits m (kernel s)
    else []
  bobSend t _ r τ :=
    if h1 : t.1 = 1 then natToBits (m + 1) (kernel r).card
    else if h3 : t.1 = 3 then
      let w₂ := τ ⟨2, by omega⟩
      let k_s := bitsToNat (w₂.take (m + 1))
      let binNat := bitsToNat (w₂.drop (m + 1))
      if (hashCandidates m h r k_s binNat).card = 1 then [false] else [true]
    else []
  decode r τ :=
    if τ ⟨3, by decide⟩ = [false] then
      let w₂ := τ ⟨2, by decide⟩
      let k_s := bitsToNat (w₂.take (m + 1))
      let binNat := bitsToNat (w₂.drop (m + 1))
      (((hashCandidates m h r k_s binNat).toList[0]?).map (fun K' ↦ formulaOfKernel K'.1)).getD .top
    else formulaOfKernel (bitsToKernel m (τ ⟨4, by decide⟩))

/-- `unknownReceiverProtocol m h` satisfies `IsInteractivePrefixFree` on all triples. -/
theorem unknownReceiverProtocol_prefixFree_univ (m : ℕ)
    (h : ∀ k_s k_r : ℕ,
      {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r)) :
    IsInteractivePrefixFree (unknownReceiverProtocol m h) Set.univ := by
  intro t τ
  have ht_cases : t = ⟨0, by decide⟩ ∨ t = ⟨1, by decide⟩ ∨ t = ⟨2, by decide⟩ ∨
      t = ⟨3, by decide⟩ ∨ t = ⟨4, by decide⟩ := by
    rcases t with ⟨_ | _ | _ | _ | _ | n, hn⟩ <;>
      [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl));
       exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl)));
       omega]
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun ht r _ ⟨s₁, q₁, _, _, hw₁⟩ _ ⟨s₂, q₂, _, _, hw₂⟩ _ ↦ ?_,
      fun ht _ _ ↦ absurd (by decide : Even 0) ht⟩
    simp only [unknownReceiverProtocol, ↓reduceDIte] at hw₁ hw₂; rw [← hw₁, ← hw₂]
  · refine ⟨fun ht _ ↦ absurd ht (by decide),
      fun ht s q _ ⟨r₁, _, _, hw₁⟩ _ ⟨r₂, _, _, hw₂⟩ hpref ↦ ?_⟩
    simp only [unknownReceiverProtocol, ↓reduceDIte] at hw₁ hw₂
    rw [← hw₁, ← hw₂] at hpref ⊢
    exact eq_of_prefix_of_length_eq hpref (by simp [natToBits_length])
  · refine ⟨fun ht r _ ⟨s₁, q₁, _, _, hw₁⟩ _ ⟨s₂, q₂, _, _, hw₂⟩ hpref ↦ ?_,
      fun ht _ _ ↦ absurd (by decide : Even 2) ht⟩
    simp only [unknownReceiverProtocol, show (2 : ℕ) ≠ 0 by decide, ↓reduceDIte] at hw₁ hw₂
    rw [← hw₁, ← hw₂] at hpref ⊢
    rcases hpref with ⟨rest, hrest⟩
    rw [List.append_assoc] at hrest
    obtain ⟨hu_eq, hv_eq⟩ := List.append_inj hrest (by simp [natToBits_length])
    have hk_eq : (kernel s₁).card = (kernel s₂).card :=
      natToBits_injective (card_finset_assignment_lt_pow_succ m (kernel s₁))
        (card_finset_assignment_lt_pow_succ m (kernel s₂)) hu_eq
    have hlen := congrArg List.length hv_eq
    simp only [List.length_append, natToBits_length, hk_eq] at hlen
    have hrest0 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrest0
    simpa using hrest
  · refine ⟨fun ht _ ↦ absurd ht (by decide),
      fun ht s q _ ⟨r₁, _, _, hw₁⟩ _ ⟨r₂, _, _, hw₂⟩ hpref ↦ ?_⟩
    simp only [unknownReceiverProtocol, show (3 : ℕ) ≠ 1 by decide, ↓reduceDIte] at hw₁ hw₂
    rw [← hw₁, ← hw₂] at hpref ⊢
    exact eq_of_prefix_of_length_eq hpref (by split_ifs <;> rfl)
  · refine ⟨fun ht r _ ⟨s₁, q₁, _, _, hw₁⟩ _ ⟨s₂, q₂, _, _, hw₂⟩ hpref ↦ ?_,
      fun ht _ _ ↦ absurd (by decide : Even 4) ht⟩
    dsimp only [unknownReceiverProtocol] at hw₁ hw₂
    rw [dite_eq_right (by decide : (4 : ℕ) ≠ 0),
      dite_eq_right (by decide : (4 : ℕ) ≠ 2), dite_eq_left rfl] at hw₁ hw₂
    rw [← hw₁, ← hw₂] at hpref ⊢
    by_cases h3 : τ ⟨3, by decide⟩ = [false]
    · rw [ite_eq_left h3, ite_eq_left h3]
    · simp only [ite_eq_right h3] at hpref ⊢
      exact eq_of_prefix_of_length_eq hpref (by simp [kernelToBits_length])

private lemma unknownReceiverProtocol_transcript_eval (m : ℕ)
    (h : ∀ k_s k_r : ℕ,
      {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r))
    (s q r : Formula m) :
    let P := unknownReceiverProtocol m h
    let k_s := (kernel s).card
    let k_r := (kernel r).card
    let bin := h k_s k_r ⟨kernel s, rfl⟩
    let cands := hashCandidates m h r k_s bin.1
    P.fullTranscript s q r ⟨1, by decide⟩ = natToBits (m + 1) k_r ∧
    P.fullTranscript s q r ⟨2, by decide⟩ =
      natToBits (m + 1) k_s ++ natToBits (hashBinLen m k_s k_r) bin.1 ∧
    P.fullTranscript s q r ⟨3, by decide⟩ = (if cands.card = 1 then [false] else [true]) ∧
    P.fullTranscript s q r ⟨4, by decide⟩ =
      (if cands.card = 1 then [] else kernelToBits m (kernel s)) ∧
    P.totalBits s q r =
      2 * m + 3 + hashBinLen m k_s k_r + (if cands.card = 1 then 0 else 2 ^ m) := by
  dsimp only
  let P := unknownReceiverProtocol m h
  let k_s := (kernel s).card
  let k_r := (kernel r).card
  let bin := h k_s k_r ⟨kernel s, rfl⟩
  let cands := hashCandidates m h r k_s bin.1
  have hr0 : P.fullTranscript s q r ⟨0, by decide⟩ = [] := by
    rw [P.fullTranscript_apply_even s q r ⟨0, by decide⟩ (by decide)]
    change (unknownReceiverProtocol m h).aliceSend ⟨0, by decide⟩ (by decide) s q _ = []
    dsimp only [unknownReceiverProtocol]; rw [dite_eq_left rfl]
  have hr1 : P.fullTranscript s q r ⟨1, by decide⟩ = natToBits (m + 1) k_r := by
    rw [P.fullTranscript_apply_odd s q r ⟨1, by decide⟩ (by decide)]
    change (unknownReceiverProtocol m h).bobSend ⟨1, by decide⟩ (by decide) r _ = _
    dsimp only [unknownReceiverProtocol]; rw [dite_eq_left rfl]
  have hr2 : P.fullTranscript s q r ⟨2, by decide⟩ =
      natToBits (m + 1) k_s ++ natToBits (hashBinLen m k_s k_r) bin.1 := by
    rw [P.fullTranscript_apply_even s q r ⟨2, by decide⟩ (by decide)]
    change (unknownReceiverProtocol m h).aliceSend ⟨2, by decide⟩ (by decide) s q _ = _
    dsimp only [unknownReceiverProtocol]
    rw [dite_eq_right (by decide : (2 : ℕ) ≠ 0), dite_eq_left rfl,
      P.transcript_eq_fullTranscript_comp s q r 2 (by decide) ⟨1, by omega⟩, hr1,
      bitsToNat_natToBits (card_finset_assignment_lt_pow_succ m (kernel r))]
  have hks_rec : bitsToNat ((P.fullTranscript s q r ⟨2, by decide⟩).take (m + 1)) = k_s := by
    rw [hr2, take_natToBits_append,
      bitsToNat_natToBits (card_finset_assignment_lt_pow_succ m (kernel s))]
  have hbin_rec : bitsToNat ((P.fullTranscript s q r ⟨2, by decide⟩).drop (m + 1)) = bin.1 := by
    rw [hr2, drop_natToBits_append,
      bitsToNat_natToBits (lt_of_lt_of_le bin.2 (numBins_le_pow_hashBinLen m k_s k_r))]
  have hr3 : P.fullTranscript s q r ⟨3, by decide⟩ =
      (if cands.card = 1 then [false] else [true]) := by
    rw [P.fullTranscript_apply_odd s q r ⟨3, by decide⟩ (by decide)]
    change (unknownReceiverProtocol m h).bobSend ⟨3, by decide⟩ (by decide) r _ = _
    dsimp only [unknownReceiverProtocol]
    rw [dite_eq_right (by decide : (3 : ℕ) ≠ 1), dite_eq_left rfl,
      P.transcript_eq_fullTranscript_comp s q r 3 (by decide) ⟨2, by omega⟩, hks_rec, hbin_rec]
  have hr4 : P.fullTranscript s q r ⟨4, by decide⟩ =
      (if cands.card = 1 then [] else kernelToBits m (kernel s)) := by
    rw [P.fullTranscript_apply_even s q r ⟨4, by decide⟩ (by decide)]
    change (unknownReceiverProtocol m h).aliceSend ⟨4, by decide⟩ (by decide) s q _ = _
    dsimp only [unknownReceiverProtocol]
    rw [dite_eq_right (by decide : (4 : ℕ) ≠ 0), dite_eq_right (by decide : (4 : ℕ) ≠ 2),
      dite_eq_left rfl, P.transcript_eq_fullTranscript_comp s q r 4 (by decide) ⟨3, by omega⟩, hr3]
    by_cases hc : cands.card = 1 <;> simp [hc]
  have htot : P.totalBits s q r =
      2 * m + 3 + hashBinLen m k_s k_r + (if cands.card = 1 then 0 else 2 ^ m) := by
    rw [P.totalBits_def, Fin.sum_univ_five]
    change (P.fullTranscript s q r ⟨0, by decide⟩).length +
        (P.fullTranscript s q r ⟨1, by decide⟩).length +
        (P.fullTranscript s q r ⟨2, by decide⟩).length +
        (P.fullTranscript s q r ⟨3, by decide⟩).length +
        (P.fullTranscript s q r ⟨4, by decide⟩).length = _
    rw [hr0, hr1, hr2, hr3, hr4]; simp only [List.length_nil, natToBits_length, List.length_append]
    by_cases hc : cands.card = 1 <;> simp [hc, kernelToBits_length] <;> omega
  exact ⟨hr1, hr2, hr3, hr4, htot⟩

/-- Strong interactive correctness of `unknownReceiverProtocol m h` whenever `q = s` and `s ⊢ r`.
-/
theorem unknownReceiverProtocol_correct (m : ℕ)
    (h : ∀ k_s k_r : ℕ,
      {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r))
    {s q r : Formula m} (hqs : q = s) (hsr : PropositionalLogic.Entails s r) :
    IsInteractiveCorrect (unknownReceiverProtocol m h) s q r := by
  subst q
  let P := unknownReceiverProtocol m h
  let k_s := (kernel s).card
  let bin := h k_s (kernel r).card ⟨kernel s, rfl⟩
  let cands := hashCandidates m h r k_s bin.1
  obtain ⟨_, hr2, hr3, hr4, _⟩ := unknownReceiverProtocol_transcript_eval m h s s r
  have hsub : kernel s ⊆ kernel r := (entails_iff_kernel_subset s r).mp hsr
  have hself_mem : ⟨kernel s, rfl⟩ ∈ cands := by simp [cands, hashCandidates, hsub, bin]
  have hks_rec : bitsToNat ((P.fullTranscript s s r ⟨2, by decide⟩).take (m + 1)) = k_s := by
    rw [hr2, take_natToBits_append,
      bitsToNat_natToBits (card_finset_assignment_lt_pow_succ m (kernel s))]
  have hbin_rec : bitsToNat ((P.fullTranscript s s r ⟨2, by decide⟩).drop (m + 1)) = bin.1 := by
    rw [hr2, drop_natToBits_append,
      bitsToNat_natToBits (lt_of_lt_of_le bin.2 (numBins_le_pow_hashBinLen m k_s (kernel r).card))]
  have hout : P.output s s r = formulaOfKernel (kernel s) := by
    rw [P.output_def]
    change (if P.fullTranscript s s r ⟨3, by decide⟩ = [false] then
      let w₂ := P.fullTranscript s s r ⟨2, by decide⟩
      (((hashCandidates m h r (bitsToNat (w₂.take (m + 1)))
          (bitsToNat (w₂.drop (m + 1)))).toList[0]?).map (fun K' ↦ formulaOfKernel K'.1)).getD
        .top
    else formulaOfKernel (bitsToKernel m (P.fullTranscript s s r ⟨4, by decide⟩))) = _
    by_cases hc : cands.card = 1
    · rw [ite_eq_left (hr3.trans (ite_eq_left hc))]; dsimp only; rw [hks_rec, hbin_rec]
      obtain ⟨K₀, hK₀⟩ := Finset.card_eq_one.mp hc
      have hK₀_eq : K₀ = ⟨kernel s, rfl⟩ := by
        have hm := hself_mem; rw [hK₀, Finset.mem_singleton] at hm; exact hm.symm
      change (((cands.toList[0]?).map (fun K' ↦ formulaOfKernel K'.1)).getD .top) =
        formulaOfKernel (kernel s)
      rw [hK₀, hK₀_eq, Finset.toList_singleton]; simp
    · rw [ite_eq_right (by rw [hr3, ite_eq_right hc]; decide),
        hr4.trans (ite_eq_right hc), bitsToKernel_kernelToBits]
  rw [isInteractiveCorrect_def, hout]
  refine ⟨?_, ?_⟩ <;> rw [entails_iff_kernel_subset, kernel_formulaOfKernel]

private lemma sum_pairsFin_kernel_dite {m : ℕ} (x : Formula m × Formula m × Formula m)
    (val : ∀ k₁ k₂, (kernel x.1).card = k₁ → (kernel x.2.2).card = k₂ → ℝ) :
    (∑ p ∈ Finset.Iic (2 ^ m) ×ˢ Finset.Iic (2 ^ m),
      if h_ev : (kernel x.1).card = p.1 ∧ (kernel x.2.2).card = p.2 ∧
          kernel x.1 ⊆ kernel x.2.2 then
        val p.1 p.2 h_ev.1 h_ev.2.1 else 0) =
      if kernel x.1 ⊆ kernel x.2.2 then
        val (kernel x.1).card (kernel x.2.2).card rfl rfl else 0 := by
  by_cases hsub : kernel x.1 ⊆ kernel x.2.2
  · rw [ite_eq_left hsub, Finset.sum_eq_single ((kernel x.1).card, (kernel x.2.2).card)]
    · rw [dite_eq_left ⟨rfl, rfl, hsub⟩]
    · intro p _ hpne; rw [dite_eq_right (fun ⟨h1, h2, _⟩ ↦ hpne (Prod.ext h1.symm h2.symm))]
    · exact fun hnot ↦ absurd (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr
        (card_finset_assignment_le m _), Finset.mem_Iic.mpr (card_finset_assignment_le m _)⟩) hnot
  · rw [ite_eq_right hsub]
    exact Finset.sum_eq_zero fun _ _ ↦ dite_eq_right (fun ⟨_, _, hsub'⟩ ↦ hsub hsub')

private noncomputable def collEvent (m : ℕ)
    (h : ∀ k_s k_r : ℕ,
      {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r))
    (x : Formula m × Formula m × Formula m) : Prop :=
  kernel x.1 ⊆ kernel x.2.2 ∧
    HashCollides (h (kernel x.1).card (kernel x.2.2).card) ⟨kernel x.1, rfl⟩ (kernel x.2.2)

private noncomputable instance instDecidableCollEvent (m : ℕ)
    (h : ∀ k_s k_r : ℕ,
      {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r)) :
    DecidablePred (collEvent m h) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private lemma unknownReceiver_collTerm_tsum_le {m : ℕ}
    (μ : PMF (Formula m × Formula m × Formula m))
    (h : ∀ k_s k_r : ℕ,
      {K : Finset (Assignment m) // K.card = k_s} → Fin (numBins m k_s k_r))
    (hh : ∀ k_s k_r : ℕ,
      (∑' x, if h_ev : (kernel x.1).card = k_s ∧ (kernel x.2.2).card = k_r ∧
          kernel x.1 ⊆ kernel x.2.2 then
        if HashCollides (h k_s k_r) ⟨kernel x.1, h_ev.1⟩ (kernel x.2.2) then (μ x).toReal else 0
      else 0) ≤
        (2 : ℝ) ^ (-(m : ℝ)) *
          (∑' x, if (kernel x.1).card = k_s ∧ (kernel x.2.2).card = k_r ∧
              kernel x.1 ⊆ kernel x.2.2 then (μ x).toReal else 0)) :
    Summable (fun x ↦ if collEvent m h x then (μ x).toReal else 0) ∧
      ∑' x, (2 : ℝ) ^ m * (if collEvent m h x then (μ x).toReal else 0) ≤ 1 := by
  have hsumm_mu := ENNReal.summable_toReal μ.tsum_coe_ne_top
  refine ⟨summable_pmf_ite μ (collEvent m h), ?_⟩
  let pairsFin : Finset (ℕ × ℕ) := Finset.Iic (2 ^ m) ×ˢ Finset.Iic (2 ^ m)
  have hsumm_p : ∀ p ∈ pairsFin, Summable (fun x ↦
      if h_ev : (kernel x.1).card = p.1 ∧ (kernel x.2.2).card = p.2 ∧
          kernel x.1 ⊆ kernel x.2.2 then
        if HashCollides (h p.1 p.2) ⟨kernel x.1, h_ev.1⟩ (kernel x.2.2) then (μ x).toReal else 0
      else 0) := fun _ _ ↦ Summable.of_nonneg_of_le
    (fun x ↦ by split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl)
    (fun x ↦ by split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg) hsumm_mu
  have hfib : (∑' x, if collEvent m h x then (μ x).toReal else 0) = ∑ p ∈ pairsFin,
      ∑' x, if h_ev : (kernel x.1).card = p.1 ∧ (kernel x.2.2).card = p.2 ∧
          kernel x.1 ⊆ kernel x.2.2 then
        if HashCollides (h p.1 p.2) ⟨kernel x.1, h_ev.1⟩ (kernel x.2.2) then (μ x).toReal else 0
      else 0 := by
    rw [sum_tsum_eq_tsum_sum pairsFin _ hsumm_p]
    exact tsum_congr fun x ↦ by
      rw [sum_pairsFin_kernel_dite x (fun k₁ k₂ h1 _ ↦
        if HashCollides (h k₁ k₂) ⟨kernel x.1, h1⟩ (kernel x.2.2) then (μ x).toReal else 0)]
      by_cases hsub : kernel x.1 ⊆ kernel x.2.2 <;> simp [collEvent, hsub]
  have hsum_ev : ∑ p ∈ pairsFin, (∑' x,
      if (kernel x.1).card = p.1 ∧ (kernel x.2.2).card = p.2 ∧ kernel x.1 ⊆ kernel x.2.2 then
        (μ x).toReal else 0) ≤ 1 := by
    rw [sum_tsum_eq_tsum_sum pairsFin _ (fun _ _ ↦ summable_pmf_ite μ _),
      ← tsum_pmf_toReal_eq_one μ]
    refine (summable_sum (fun _ _ ↦ summable_pmf_ite μ _)).tsum_le_tsum (fun x ↦ ?_) hsumm_mu
    rw [show (∑ p ∈ pairsFin,
        if (kernel x.1).card = p.1 ∧ (kernel x.2.2).card = p.2 ∧ kernel x.1 ⊆ kernel x.2.2 then
          (μ x).toReal else 0) = if kernel x.1 ⊆ kernel x.2.2 then (μ x).toReal else 0 by
      rw [← sum_pairsFin_kernel_dite x (fun _ _ _ _ ↦ (μ x).toReal)]
      exact Finset.sum_congr rfl fun p _ ↦ by
        by_cases h_ev : (kernel x.1).card = p.1 ∧ (kernel x.2.2).card = p.2 ∧
            kernel x.1 ⊆ kernel x.2.2 <;> simp [h_ev]]
    split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg
  have hcoll_le : (∑' x, if collEvent m h x then (μ x).toReal else 0) ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [hfib]
    exact (Finset.sum_le_sum fun p _ ↦ hh p.1 p.2).trans ((Finset.mul_sum _ _ _).symm.le.trans
      ((mul_le_mul_of_nonneg_left hsum_ev
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(m : ℝ)))).trans_eq (mul_one _)))
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hcoll_le (by positivity)).trans_eq (by
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      add_neg_cancel, Real.rpow_zero])

/-- 5-round interactive achievability for the unknown-receiver setting (`q = s` and `s ⊢ r` on
`μ.support`): `unknownReceiverProtocol m h` achieves expected total communication cost bounded by
$\Lambda(p_s, p_r - p_s) + (3m + 5)/2^m$. -/
theorem unknownReceiver_achievability (m : ℕ) (μ : PMF (Formula m × Formula m × Formula m))
    (hsupp : ∀ x ∈ μ.support, x.2.1 = x.1 ∧ PropositionalLogic.Entails x.1 x.2.2) :
    ∃ P : InteractiveProtocol m 5,
      IsInteractivePrefixFree P μ.support ∧
      (∀ x ∈ μ.support, IsInteractiveCorrect P x.1 x.2.1 x.2.2) ∧
      Summable (fun x ↦ (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ)) ∧
      (∑' x, (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ)) / (2 : ℝ) ^ m ≤
        logicalSemanticEntropy (expectedNormKernelSize μ Prod.fst)
          (expectedNormKernelSize μ (fun x ↦ x.2.2) - expectedNormKernelSize μ Prod.fst) +
          (3 * (m : ℝ) + 5) / (2 : ℝ) ^ m := by
  obtain ⟨h, hh⟩ := exists_good_hash_family m μ
  let P := unknownReceiverProtocol m h
  let collTerm : Formula m × Formula m × Formula m → ℝ :=
    fun x ↦ if collEvent m h x then (μ x).toReal else 0
  obtain ⟨hsumm_coll, hextra_le⟩ := unknownReceiver_collTerm_tsum_le μ h hh
  have hpoint : ∀ x : Formula m × Formula m × Formula m,
      (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ) ≤
        (2 : ℝ) ^ m * ((μ x).toReal *
          logicalSemanticEntropy (((kernel x.1).card : ℝ) / (2 : ℝ) ^ m)
            (((kernel x.2.2 \ kernel x.1).card : ℝ) / (2 : ℝ) ^ m)) +
          (3 * (m : ℝ) + 4) * (μ x).toReal + (2 : ℝ) ^ m * collTerm x := by
    intro x
    by_cases hx : x ∈ μ.support
    · have hsub : kernel x.1 ⊆ kernel x.2.2 :=
        (entails_iff_kernel_subset x.1 x.2.2).mp (hsupp x hx).2
      obtain ⟨_, _, _, _, htot⟩ := unknownReceiverProtocol_transcript_eval m h x.1 x.2.1 x.2.2
      let k_s := (kernel x.1).card
      let bin := h k_s (kernel x.2.2).card ⟨kernel x.1, rfl⟩
      let cands := hashCandidates m h x.2.2 k_s bin.1
      have hbin_le := hashBinLen_le (m := m) (Finset.card_le_card hsub)
      have hscale : logicalSemanticEntropy (k_s : ℝ) (((kernel x.2.2).card - k_s : ℕ) : ℝ) =
          (2 : ℝ) ^ m * logicalSemanticEntropy (((kernel x.1).card : ℝ) / (2 : ℝ) ^ m)
            (((kernel x.2.2 \ kernel x.1).card : ℝ) / (2 : ℝ) ^ m) := by
        rw [Finset.card_sdiff_of_subset hsub,
          ← logicalSemanticEntropy_smul (by positivity) (by positivity) (by positivity),
          mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
      have hcoll_bound : (if cands.card = 1 then (0 : ℝ) else (2 : ℝ) ^ m) ≤
          (2 : ℝ) ^ m * (if collEvent m h x then 1 else 0) := by
        by_cases hc : cands.card = 1
        · rw [ite_eq_left hc]; positivity
        · rw [ite_eq_right hc]
          have hc_pos : 0 < cands.card := Finset.card_pos.mpr
            ⟨⟨kernel x.1, rfl⟩, by simp [cands, hashCandidates, hsub, bin]⟩
          obtain ⟨K₁, hK₁, K₂, hK₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < cands.card)
          have hcoll : collEvent m h x := ⟨hsub, by
            by_cases h1 : K₁ = ⟨kernel x.1, rfl⟩
            · exact ⟨K₂, (Finset.mem_filter.mp hK₂).2.1, fun h2 ↦ hne (h1.trans h2.symm),
                Fin.ext (Finset.mem_filter.mp hK₂).2.2⟩
            · exact ⟨K₁, (Finset.mem_filter.mp hK₁).2.1, h1,
                Fin.ext (Finset.mem_filter.mp hK₁).2.2⟩⟩
          simp [hcoll]
      have htot_real : (P.totalBits x.1 x.2.1 x.2.2 : ℝ) ≤
          (2 : ℝ) ^ m * logicalSemanticEntropy (((kernel x.1).card : ℝ) / (2 : ℝ) ^ m)
            (((kernel x.2.2 \ kernel x.1).card : ℝ) / (2 : ℝ) ^ m) +
            (3 * (m : ℝ) + 4) + (2 : ℝ) ^ m * (if collEvent m h x then 1 else 0) := by
        rw [show (P.totalBits x.1 x.2.1 x.2.2 : ℝ) = 2 * (m : ℝ) + 3 +
            (hashBinLen m k_s (kernel x.2.2).card : ℝ) +
            (if cands.card = 1 then (0 : ℝ) else (2 : ℝ) ^ m) by
          rw [htot]; push_cast; split_ifs with hc <;> ring]
        linarith
      rw [show collTerm x = (μ x).toReal * (if collEvent m h x then 1 else 0) by
        dsimp [collTerm]; split_ifs <;> simp]
      exact (mul_le_mul_of_nonneg_left htot_real ENNReal.toReal_nonneg).trans_eq (by ring)
    · simp [(μ.apply_eq_zero_iff x).mpr hx, collTerm]
  have hexp := expectation_div_pow_le_of_pointwise μ
    (fun x ↦ (P.totalBits x.1 x.2.1 x.2.2 : ℝ))
    (fun x ↦ kernel x.1) (fun x ↦ kernel x.2.2 \ kernel x.1)
    (fun x ↦ (2 : ℝ) ^ m * collTerm x)
    (fun _ ↦ Nat.cast_nonneg _) (hsumm_coll.mul_left ((2 : ℝ) ^ m)) hextra_le hpoint rfl
    (tsum_pmf_mul_sdiff_kernel_eq μ Prod.fst (fun x ↦ x.2.2) (fun x hx ↦ (hsupp x hx).2))
  refine ⟨P, fun t τ ↦
    ⟨fun ht r w₁ ⟨s₁, q₁, _, hτ₁, hw₁⟩ w₂ ⟨s₂, q₂, _, hτ₂, hw₂⟩ hpref ↦
      (unknownReceiverProtocol_prefixFree_univ m h t τ).1 ht r
        w₁ ⟨s₁, q₁, Set.mem_univ _, hτ₁, hw₁⟩ w₂ ⟨s₂, q₂, Set.mem_univ _, hτ₂, hw₂⟩ hpref,
    fun ht s q w₁ ⟨r₁, _, hτ₁, hw₁⟩ w₂ ⟨r₂, _, hτ₂, hw₂⟩ hpref ↦
      (unknownReceiverProtocol_prefixFree_univ m h t τ).2 ht s q
        w₁ ⟨r₁, Set.mem_univ _, hτ₁, hw₁⟩ w₂ ⟨r₂, Set.mem_univ _, hτ₂, hw₂⟩ hpref⟩,
    fun x hx ↦ unknownReceiverProtocol_correct m h (hsupp x hx).1 (hsupp x hx).2, hexp.1, ?_⟩
  have h := hexp.2
  rwa [show (3 * (m : ℝ) + 4 + 1) / (2 : ℝ) ^ m = (3 * (m : ℝ) + 5) / (2 : ℝ) ^ m by ring] at h

end UnknownReceiver

/-! ### Cooperative Misinformation Protocol and Achievability -/

section Misinformation

/-- One-way encoder `misinfoEncoder m s r` for the cooperative misinformation regime
($\kappa(s) \cap \kappa(r) = \emptyset$), encoding `s` relative to Bob's negated belief `.neg r`.
-/
noncomputable def misinfoEncoder (m : ℕ) (s r : Formula m) : List Bool :=
  knownReceiverEncoder m s s (.neg r)

/-- Definitional unfolding of `misinfoEncoder`. -/
lemma misinfoEncoder_def (m : ℕ) (s r : Formula m) :
    misinfoEncoder m s r = knownReceiverEncoder m s s (.neg r) :=
  rfl

/-- One-way decoder `misinfoDecoder m r w` for the cooperative misinformation regime, decoding `w`
against `.neg r`. -/
noncomputable def misinfoDecoder (m : ℕ) (r : Formula m) (w : List Bool) : Formula m :=
  knownReceiverDecoder m (.neg r) w

/-- Definitional unfolding of `misinfoDecoder`. -/
lemma misinfoDecoder_def (m : ℕ) (r : Formula m) (w : List Bool) :
    misinfoDecoder m r w = knownReceiverDecoder m (.neg r) w :=
  rfl

/-- One-way achievability for the cooperative misinformation setting (`q = s` and
`Disjoint (kernel s) (kernel r)` on `μ.support`): `misinfoEncoder` and `misinfoDecoder` achieve
expected communication cost bounded by $\Lambda(p_s, 1 - p_r - p_s) + (3m + 5)/2^m$. -/
theorem misinformation_achievability (m : ℕ) (μ : PMF (Formula m × Formula m × Formula m))
    (hsupp : ∀ x ∈ μ.support, x.2.1 = x.1 ∧ Disjoint (kernel x.1) (kernel x.2.2)) :
    ∃ (f : Formula m → Formula m → Formula m → List Bool)
      (g : Formula m → List Bool → Formula m),
      IsOneWayPrefixFree m f μ.support ∧
      (∀ x ∈ μ.support, IsOneWayCorrect m f g x.1 x.2.1 x.2.2) ∧
      Summable (fun x ↦ (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) ∧
      (∑' x, (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) / (2 : ℝ) ^ m ≤
        logicalSemanticEntropy (expectedNormKernelSize μ Prod.fst)
          (1 - expectedNormKernelSize μ (fun x ↦ x.2.2) - expectedNormKernelSize μ Prod.fst) +
          (3 * (m : ℝ) + 5) / (2 : ℝ) ^ m := by
  have hneg_exp : expectedNormKernelSize μ (fun x ↦ .neg x.2.2) =
      1 - expectedNormKernelSize μ (fun x ↦ x.2.2) := by
    rw [expectedNormKernelSize_def, expectedNormKernelSize_def, ← tsum_pmf_toReal_eq_one μ,
      ← (ENNReal.summable_toReal μ.tsum_coe_ne_top).tsum_sub
        (summable_expectedNormKernelSize μ (fun x ↦ x.2.2))]
    exact tsum_congr fun x ↦ by rw [normKernelSize_neg]; ring
  have hEB : (∑' x, (μ x).toReal *
      (((kernel (.neg x.2.2) \ kernel x.1).card : ℝ) / (2 : ℝ) ^ m)) =
      1 - expectedNormKernelSize μ (fun x ↦ x.2.2) - expectedNormKernelSize μ Prod.fst := by
    rw [tsum_pmf_mul_sdiff_kernel_eq μ Prod.fst (fun x ↦ .neg x.2.2) (fun x hx ↦ by
      rw [entails_iff_kernel_subset, kernel_neg]
      exact Finset.subset_compl_iff_disjoint_right.mpr (hsupp x hx).2), hneg_exp]
  have hexp := expectation_div_pow_le_of_pointwise μ
    (fun x ↦ ((misinfoEncoder m x.1 x.2.2).length : ℝ))
    (fun x ↦ kernel x.1) (fun x ↦ kernel (.neg x.2.2) \ kernel x.1) (fun x ↦ (μ x).toReal)
    (fun _ ↦ Nat.cast_nonneg _) (ENNReal.summable_toReal μ.tsum_coe_ne_top)
    (tsum_pmf_toReal_eq_one μ).le
    (fun x ↦ (mul_le_of_le_mul_add (ENNReal.toReal_nonneg : 0 ≤ (μ x).toReal)
      (knownReceiverEncoder_length_le m x.1 x.1 (.neg x.2.2))).trans
      (le_add_of_nonneg_right ENNReal.toReal_nonneg))
    rfl hEB
  refine ⟨fun _ s r ↦ misinfoEncoder m s r, misinfoDecoder m,
    fun r _ ⟨s₁, q₁, _, hw₁⟩ _ ⟨s₂, q₂, _, hw₂⟩ hpref ↦ knownReceiver_prefixFree_univ m (.neg r)
      _ ⟨s₁, s₁, Set.mem_univ _, hw₁⟩ _ ⟨s₂, s₂, Set.mem_univ _, hw₂⟩ hpref,
    ?_, hexp.1, ?_⟩
  · intro x hx
    obtain ⟨hq_eq, hdisj⟩ := hsupp x hx
    have hcorr := knownReceiver_correct m (PropositionalLogic.Entails.refl x.1) (by
      rw [entails_iff_kernel_subset, kernel_neg]
      exact Finset.subset_compl_iff_disjoint_right.mpr hdisj)
    rw [isOneWayCorrect_def] at hcorr ⊢
    dsimp [misinfoEncoder, misinfoDecoder]; rw [hq_eq]; exact hcorr
  · have h := hexp.2
    rwa [show (3 * (m : ℝ) + 4 + 1) / (2 : ℝ) ^ m = (3 * (m : ℝ) + 5) / (2 : ℝ) ^ m by ring] at h

end Misinformation

end Papers.arxiv_2501_00612
