module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "Samplability makes learning easier", arXiv:2512.01276,
   https://arxiv.org/abs/2512.01276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Complexity
public import Papers.arxiv_2512_01276.Defs
public import Papers.arxiv_2512_01276.SpacVsPac

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.KWiseIndependent.Trinomial
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_01276.FastPRG
import Papers.arxiv_2512_01276.Prelims
import Papers.arxiv_2512_01276.SSS

/-!
# Limited-Independence Evasiveness and Threshold PRG (`arXiv:2512.01276`)

This module formalizes the threshold `d`-wise independent PRG and Section 5.1 helper claims
(`SPAC-v-SPAC.tex:51-110`):

- `exists_explicit_dwise_threshold_prg`: arbitrary-bias `T / 2^M` `d`-wise independent subset PRG
  with `O(c_d * t * n * log^2(t + 2))` membership circuit size.
- `counterexample_evasiveness_limited_independence` & `claim_evasiveness_for_limited_independence`:
  Case-1 disproof of `claim:evasiveness for limited independence` (`SPAC-v-SPAC.tex:51-58`) without
  `k * ε ≤ d`, and its sharp repair under `k * ε ≤ d`.
- `cor_cantelli`: Cantelli density lower bound (`SPAC-v-SPAC.tex:107-110`).
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Probability
open Cslib.MachineLearning.PACLearning
open scoped BigOperators ENNReal

/-! ### Private Helpers: Fixed-Threshold Comparator Circuit and Arbitrary-Bias Subset PRG -/

/-- Synthesize the fixed-threshold comparator `y : BitString M ↦ decide ((equivFin M y).val < T)`
in at most `2 * M + 1` De Morgan gates. -/
private theorem complexity_bitString_lt_const (M T : ℕ) :
    complexity Boolean.interpretation
      (single fun y : BitString M => decide ((BitString.equivFin M y).val < T)) ≤ 2 * M + 1 := by
  by_cases hT : 2 ^ M ≤ T
  · have heq : (fun y : BitString M => decide ((BitString.equivFin M y).val < T)) =
        fun _ => true := by
      funext y
      simp [(BitString.equivFin M y).isLt.trans_le hT]
    rw [heq]
    exact ((Synthesis.const (n := M) true).mono Set.Subset.rfl Set.Subset.rfl
      (by omega)).complexity_le
  · push Not at hT
    have hmod_succ : ∀ (k a : ℕ),
        a % 2 ^ (k + 1) = a % 2 ^ k + if a.testBit k then 2 ^ k else 0 := by
      intro k
      induction k with
      | zero =>
        intro a
        rw [pow_zero, pow_one, Nat.mod_one, zero_add, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
      | succ k ih =>
        intro a
        rw [Nat.testBit_succ]
        have h1 := ih (a / 2)
        have hmod1 : a % 2 ^ (k + 2) = a % 2 + 2 * ((a / 2) % 2 ^ (k + 1)) := by
          have := Nat.div_add_mod a 2
          have := Nat.div_add_mod (a / 2) (2 ^ (k + 1))
          have hlt : a % 2 + 2 * ((a / 2) % 2 ^ (k + 1)) < 2 ^ (k + 2) := by
            have := Nat.mod_lt a (by decide : 0 < 2)
            have := Nat.mod_lt (a / 2) (by positivity : 0 < 2 ^ (k + 1))
            rw [pow_succ' 2 (k + 1)]; omega
          have heq : a = 2 ^ (k + 2) * ((a / 2) / 2 ^ (k + 1)) +
              (a % 2 + 2 * ((a / 2) % 2 ^ (k + 1))) := by
            rw [pow_succ' 2 (k + 1)]; linarith
          conv_lhs => rw [heq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have hmod0 : a % 2 ^ (k + 1) = a % 2 + 2 * ((a / 2) % 2 ^ k) := by
          have := Nat.div_add_mod a 2
          have := Nat.div_add_mod (a / 2) (2 ^ k)
          have hlt : a % 2 + 2 * ((a / 2) % 2 ^ k) < 2 ^ (k + 1) := by
            have := Nat.mod_lt a (by decide : 0 < 2)
            have := Nat.mod_lt (a / 2) (by positivity : 0 < 2 ^ k)
            rw [pow_succ' 2 k]; omega
          have heq : a = 2 ^ (k + 1) * ((a / 2) / 2 ^ k) + (a % 2 + 2 * ((a / 2) % 2 ^ k)) := by
            rw [pow_succ' 2 k]; linarith
          conv_lhs => rw [heq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hmod1, h1, hmod0, pow_succ' 2 k]
        cases (a / 2).testBit k <;> simp
        omega
    -- Synthesize `lt_k y := decide ((equivFin M y).val % 2^k < T % 2^k)` by induction on `k ≤ M`.
    have hstep : ∀ k : ℕ, k ≤ M →
        Synthesis Boolean.interpretation (inputs M)
          {fun y : BitString M => decide ((BitString.equivFin M y).val % 2 ^ k < T % 2 ^ k)}
          (2 * k + 1) := by
      intro k
      induction k with
      | zero =>
        intro _
        have heq : (fun y : BitString M =>
            decide ((BitString.equivFin M y).val % 2 ^ 0 < T % 2 ^ 0)) =
            fun _ => false := by funext y; simp [Nat.mod_one]
        rw [heq]
        exact Synthesis.const false
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hbit_rec (y : BitString M) :
            decide ((BitString.equivFin M y).val % 2 ^ (k + 1) < T % 2 ^ (k + 1)) =
              if T.testBit k then
                (!y ⟨k, hk⟩) || decide ((BitString.equivFin M y).val % 2 ^ k < T % 2 ^ k)
              else
                (!y ⟨k, hk⟩) && decide ((BitString.equivFin M y).val % 2 ^ k < T % 2 ^ k) := by
          have hy_tb : (BitString.equivFin M y).val.testBit k = y ⟨k, hk⟩ :=
            BitString.testBit_equivFin y ⟨k, hk⟩
          have hy_mod : (BitString.equivFin M y).val % 2 ^ (k + 1) =
              (BitString.equivFin M y).val % 2 ^ k + if y ⟨k, hk⟩ then 2 ^ k else 0 := by
            rw [← hy_tb, hmod_succ]
          have hT_mod : T % 2 ^ (k + 1) = T % 2 ^ k + if T.testBit k then 2 ^ k else 0 :=
            hmod_succ k T
          have hy_lt : (BitString.equivFin M y).val % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
          have hT_lt : T % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
          rw [hy_mod, hT_mod]
          cases hTk : T.testBit k <;> cases hyk : y ⟨k, hk⟩ <;> simp <;> omega
        have hnot : Synthesis Boolean.interpretation (inputs M) {fun y => !y ⟨k, hk⟩} 1 :=
          Synthesis.not (Synthesis.of_mem ⟨⟨k, hk⟩, rfl⟩)
        by_cases hTk : T.testBit k
        · have hor := Synthesis.or hnot hprev
          have heq : (fun y : BitString M =>
              !y ⟨k, hk⟩ || decide ((BitString.equivFin M y).val % 2 ^ k < T % 2 ^ k)) =
              fun y => decide ((BitString.equivFin M y).val % 2 ^ (k + 1) < T % 2 ^ (k + 1)) := by
            funext y; rw [hbit_rec y, ite_eq_left hTk]
          rw [heq] at hor
          exact hor.mono Set.Subset.rfl Set.Subset.rfl (by omega)
        · have hand := Synthesis.and hnot hprev
          have heq : (fun y : BitString M =>
              !y ⟨k, hk⟩ && decide ((BitString.equivFin M y).val % 2 ^ k < T % 2 ^ k)) =
              fun y => decide ((BitString.equivFin M y).val % 2 ^ (k + 1) < T % 2 ^ (k + 1)) := by
            funext y; rw [hbit_rec y, ite_eq_right hTk]
          rw [heq] at hand
          exact hand.mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hM := hstep M le_rfl
    have heq : (fun y : BitString M => decide ((BitString.equivFin M y).val % 2 ^ M < T % 2 ^ M)) =
        fun y => decide ((BitString.equivFin M y).val < T) := by
      funext y
      rw [Nat.mod_eq_of_lt (BitString.equivFin M y).isLt, Nat.mod_eq_of_lt hT]
    rw [heq] at hM
    exact hM.complexity_le

/-- Coordinate-wise postcomposition preserves `d`-wise independence. -/
private theorem isDWiseIndependent_postcomp {ι α β : Type*}
    [Fintype α] [Fintype β] {d : ℕ} {μ : PMF (ι → α)}
    (hμ : IsDWiseIndependent d μ) (g : α → β) :
    IsDWiseIndependent d (μ.map fun f x => g (f x)) := by
  classical
  intro S hS
  rw [PMF.map_comp]
  have hcomp : S.restrict ∘ (fun (f : ι → α) x => g (f x)) =
      (fun (y : S → α) (i : S) => g (y i)) ∘ S.restrict := rfl
  rw [hcomp, ← PMF.map_comp, hμ S hS]
  ext z
  rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
  have hfactor : ∀ i : S, ((μ.map fun f x => g (f x)).map fun ω => ω i.1) (z i) =
      ∑ a : α, if z i = g a then (μ.map fun ω => ω i.1) a else 0 := by
    intro i
    rw [PMF.map_comp]
    have : (fun (ω : ι → β) => ω i.1) ∘ (fun (f : ι → α) x => g (f x)) =
        g ∘ (fun f => f i.1) := rfl
    rw [this, ← PMF.map_comp, PMF.map_apply, tsum_fintype]
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Cslib.Probability.PMF.pi_apply]
  by_cases hzy : z = fun i : S => g (y i)
  · rw [ite_eq_left hzy]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : z i = g (y i) := congrFun hzy i
    simp [hi]
  · rw [ite_eq_right hzy]
    have ⟨i, hi⟩ : ∃ i : S, z i ≠ g (y i) := by
      by_contra h
      push Not at h
      exact hzy (funext h)
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

/-- Explicit `d`-wise independent subset PRG with arbitrary rational bias `T / 2^M` (`T ≤ 2^M`,
`M = n + 3`) and `O(c_d * t * n * log^2(t + 2))` membership circuit size. -/
theorem exists_explicit_dwise_threshold_prg :
    ∃ C_prg : ℕ, 1 ≤ C_prg ∧
      ∀ {n t d T c_d : ℕ}, 1 ≤ n → n ≤ t → 1 ≤ d → 1 ≤ c_d → T ≤ 2 ^ (n + 3) →
        (d : ℝ) ≤ (c_d : ℝ) * (t : ℝ) * Real.log ((t : ℝ) + 2) →
        ∃ μ : PMF (BitString n → Bool),
          IsDWiseIndependent d μ ∧
          IsDeltaBiased ((T : ℝ) / (2 : ℝ) ^ (n + 3)) μ ∧
          ∀ ω ∈ μ.support,
            (complexity Boolean.interpretation (single ω) : ℝ) ≤
              (C_prg : ℝ) * (c_d : ℝ) * (t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
  obtain ⟨C0, hC0, hpoly⟩ := complexity_trinomialPolyEval_tnlog2t
  refine ⟨64 * C0 + 64, by omega, fun {n t d T c_d} hn hnt hd hc hT hd_le => ?_⟩
  let M := n + 3
  let t' := t + 3
  let k := trinomialStepAux M
  have hM_k : M ≤ 2 * 3 ^ k := le_two_mul_three_pow_trinomialStepAux M
  have hn_M : n ≤ M := by omega
  have hn_k : n ≤ 2 * 3 ^ k := hn_M.trans hM_k
  let proj : TrinomialField k →+ BitString M :=
    (BitString.restrictBitsAddHom hM_k).comp (TrinomialField.equivBits k).toAddMonoidHom
  have hproj_surj : Function.Surjective proj :=
    (BitString.restrictBitsAddHom_surjective hM_k).comp (TrinomialField.equivBits k).surjective
  let evalFn (seed : Fin d → TrinomialField k) (x : BitString n) : BitString M :=
    proj (polynomialHash seed (TrinomialField.embed hn_k x))
  have hhash : IsKWiseIndependentHash d evalFn :=
    ((isKWiseIndependentHash_polynomialHash (F := TrinomialField k) d).comp
      (TrinomialField.embed hn_k).injective).comp_surjective_addMonoidHom proj hproj_surj
  let μ_bits : PMF (BitString n → BitString M) :=
    (PMF.uniformOfFintype (Fin d → TrinomialField k)).map evalFn
  obtain ⟨hbits_ind, hbits_unif⟩ := isDWiseIndependent_of_isKWiseIndependentHash hd hhash
  let cmp (y : BitString M) : Bool := decide ((BitString.equivFin M y).val < T)
  let μ : PMF (BitString n → Bool) := μ_bits.map fun f x => cmp (f x)
  refine ⟨μ, isDWiseIndependent_postcomp hbits_ind cmp, ?_, ?_⟩
  · -- Bias `T / 2^M`.
    intro x
    have hmarg : μ.map (fun ω => ω x) = (PMF.uniformOfFintype (BitString M)).map cmp := by
      have : (fun (ω : BitString n → Bool) => ω x) ∘ (fun (f : BitString n → BitString M) y =>
          cmp (f y)) = cmp ∘ (fun f => f x) := rfl
      rw [PMF.map_comp, this, ← PMF.map_comp, hbits_unif x]
    rw [hmarg, PMF.map_apply, tsum_fintype]
    have hcard_lt : (Finset.univ.filter fun y : BitString M => cmp y = true).card = T := by
      have hbij : (Finset.univ.filter fun y : BitString M => cmp y = true).card =
          (Finset.univ.filter fun u : Fin (2 ^ M) => u.val < T).card := by
        refine Finset.card_bij (fun y _ => BitString.equivFin M y) (fun y hy => ?_)
          (fun _ _ _ _ heq => (BitString.equivFin M).injective heq)
          (fun u hu => ⟨(BitString.equivFin M).symm u, ?_, by simp⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, cmp, decide_eq_true_eq] at hy ⊢
          exact hy
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, cmp, decide_eq_true_eq,
            Equiv.apply_symm_apply] at hu ⊢
          exact hu
      rw [hbij, Fin.card_filter_val_lt, min_eq_right hT]
    trans (((T : ℝ≥0∞) / ((2 ^ M : ℕ) : ℝ≥0∞)).toReal)
    · congr 1
      trans (∑ _y ∈ Finset.univ.filter (fun y : BitString M => cmp y = true),
          ((2 ^ M : ℕ) : ℝ≥0∞)⁻¹)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : cmp y = true
        · simp [h, PMF.uniformOfFintype_apply, BitString]
        · simp [h, eq_comm]
      · rw [Finset.sum_const, hcard_lt, nsmul_eq_mul, div_eq_mul_inv]
    · rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow,
        Nat.cast_ofNat]
  · -- Circuit size bound.
    intro ω hω
    obtain ⟨f, hf, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hω
    obtain ⟨seed, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hf
    have ht1 : 1 ≤ t := hn.trans hnt
    have hd_le' : (d : ℝ) ≤ (c_d : ℝ) * (t' : ℝ) * Real.log ((t' : ℝ) + 2) := by
      have ht_le : (t : ℝ) ≤ t' := by exact_mod_cast (by omega : t ≤ t')
      have hlog_le : Real.log ((t : ℝ) + 2) ≤ Real.log ((t' : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog_nn : 0 ≤ Real.log ((t : ℝ) + 2) :=
        Real.log_nonneg (by linarith : (1 : ℝ) ≤ (t : ℝ) + 2)
      exact hd_le.trans (by gcongr)
    have hbound1 := hpoly (by omega : 1 ≤ M) (by omega : M ≤ t') hd hc hn_M hM_k hd_le' seed
    dsimp only at hbound1
    have heval_eq : evalFn seed = fun x j =>
        TrinomialField.equivBits k
          (polynomialHash seed (TrinomialField.embed hn_k x)) ⟨j.1, j.2.trans_le hM_k⟩ := rfl
    rw [← heval_eq] at hbound1
    have hcomp_le : complexity Boolean.interpretation (single fun x => cmp (evalFn seed x)) ≤
        complexity Boolean.interpretation (evalFn seed) + (2 * M + 1) :=
      (complexity_comp_le (I := Boolean.interpretation) (evalFn seed) (single cmp)).trans
        (Nat.add_le_add_left (complexity_bitString_lt_const M T) _)
    -- Relate `t' * M * log^2(t' + 2)` to `t * n * log^2(t + 2)`.
    have hLt_ge : (2 / 3 : ℝ) ≤ Real.log ((t : ℝ) + 2) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)
      rw [Real.log_inv] at h
      have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      exact (by linarith : (2 / 3 : ℝ) ≤ Real.log 3).trans
        (Real.log_le_log (by norm_num) (by linarith))
    have hLt'_le : Real.log ((t' : ℝ) + 2) ≤ 2 * Real.log ((t : ℝ) + 2) := by
      have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      have hsq : (t' : ℝ) + 2 ≤ ((t : ℝ) + 2) ^ 2 := by
        dsimp only [t']; push_cast; nlinarith
      calc Real.log ((t' : ℝ) + 2) ≤ Real.log (((t : ℝ) + 2) ^ 2) :=
            Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log ((t : ℝ) + 2) := by rw [Real.log_pow]; push_cast; ring
    have ht'_le : (t' : ℝ) ≤ 4 * (t : ℝ) := by
      have : t' ≤ 4 * t := by omega
      exact_mod_cast this
    have hM_le : (M : ℝ) ≤ 4 * (n : ℝ) := by
      have : M ≤ 4 * n := by omega
      exact_mod_cast this
    have h1 : (C0 : ℝ) * (c_d : ℝ) * (t' : ℝ) * (M : ℝ) * (Real.log ((t' : ℝ) + 2)) ^ 2 ≤
        64 * (C0 : ℝ) * (c_d : ℝ) * (t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
      have ht'_nn : (0 : ℝ) ≤ t' := by positivity
      have hsq : (Real.log ((t' : ℝ) + 2)) ^ 2 ≤ (2 * Real.log ((t : ℝ) + 2)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hLt'_le 2
      have hprod : (t' : ℝ) * (M : ℝ) * (Real.log ((t' : ℝ) + 2)) ^ 2 ≤
          (4 * t) * (4 * n) * (2 * Real.log ((t : ℝ) + 2)) ^ 2 :=
        mul_le_mul (mul_le_mul ht'_le hM_le (by positivity) (by positivity)) hsq
          (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (C0 : ℝ) * (c_d : ℝ))
      linarith
    have h2 : ((2 * M + 1 : ℕ) : ℝ) ≤
        64 * (c_d : ℝ) * (t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
      have h1_le : (1 : ℝ) ≤ 4 * (Real.log ((t : ℝ) + 2)) ^ 2 := by nlinarith
      have hct : (1 : ℝ) ≤ (c_d : ℝ) * (t : ℝ) := by
        have hc_r : (1 : ℝ) ≤ c_d := by exact_mod_cast hc
        have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
        nlinarith
      have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2M1 : ((2 * M + 1 : ℕ) : ℝ) ≤ 9 * n := by
        have : 2 * M + 1 ≤ 9 * n := by omega
        exact_mod_cast this
      have hprod : (1 : ℝ) ≤ 4 * (c_d : ℝ) * (t : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
        nlinarith only [h1_le, hct]
      nlinarith only [hprod, h2M1, hn_r]
    have hcomp_r : (complexity Boolean.interpretation (single fun x => cmp (evalFn seed x)) : ℝ) ≤
        (complexity Boolean.interpretation (evalFn seed) : ℝ) + ((2 * M + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcomp_le
    push_cast
    linarith

/-! ### Counterexample and Sharp Repair for `claim:evasiveness for limited independence` -/

/-- Helper: for any `n ≥ 1`, there exists a `2`-wise independent `2^{-n}`-biased subset
distribution `μ` placing probability `2^{-2n}` on the all-ones indicator. -/
private theorem exists_pairwise_allOnes_pmf (n : ℕ) (hn : 1 ≤ n) :
    ∃ μ : PMF (BitString n → Bool),
      IsDWiseIndependent 2 μ ∧
      IsDeltaBiased (((2 ^ n : ℕ) : ℝ)⁻¹) μ ∧
      μ (fun _ => true) = (((2 ^ n * 2 ^ n : ℕ) : ℝ≥0∞))⁻¹ := by
  classical
  set N : ℕ := 2 ^ n
  have hN2 : 2 ≤ N := by
    dsimp only [N]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNN_ne0 : ((N * N : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by nlinarith : N * N ≠ 0)
  have hN_card : Fintype.card (BitString n) = N := by simp [BitString, N]
  let univInd : BitString n → Bool := fun _ => true
  let emptyInd : BitString n → Bool := fun _ => false
  let singInd (x : BitString n) : BitString n → Bool := fun y => decide (y = x)
  let weight (ω : BitString n → Bool) : ℝ≥0∞ :=
    if ω = univInd then ((N * N : ℕ) : ℝ≥0∞)⁻¹
    else if ω = emptyInd then ((N - 1 : ℕ) : ℝ≥0∞) / ((N * N : ℕ) : ℝ≥0∞)
    else if ∃ x : BitString n, ω = singInd x then ((N - 1 : ℕ) : ℝ≥0∞) / ((N * N : ℕ) : ℝ≥0∞)
    else 0
  have hsing_inj : Function.Injective singInd := fun x₁ x₂ h => by
    have := congrFun h x₁
    simpa [singInd] using this
  have huniv_ne_empty : univInd ≠ emptyInd := fun h => by
    have := congrFun h (fun _ => false); simp [univInd, emptyInd] at this
  have hsing_ne_univ (x : BitString n) : singInd x ≠ univInd := fun h => by
    let y : BitString n := fun i => !x i
    have hxy : y ≠ x := fun hyx => by
      have := congrFun hyx ⟨0, by omega⟩; simp [y] at this
    have := congrFun h y
    simp [singInd, univInd, hxy] at this
  have hsing_ne_empty (x : BitString n) : singInd x ≠ emptyInd := fun h => by
    have := congrFun h x; simp [singInd, emptyInd] at this
  have hw_univ : weight univInd = ((N * N : ℕ) : ℝ≥0∞)⁻¹ := by simp [weight]
  have hw_empty : weight emptyInd = ((N - 1 : ℕ) : ℝ≥0∞) / ((N * N : ℕ) : ℝ≥0∞) := by
    simp [weight, huniv_ne_empty.symm]
  have hw_sing_pt (x : BitString n) :
      weight (singInd x) = ((N - 1 : ℕ) : ℝ≥0∞) / ((N * N : ℕ) : ℝ≥0∞) := by
    simp [weight, hsing_ne_univ x, hsing_ne_empty x]
  have hsum_weight : ∑ ω : BitString n → Bool, weight ω = 1 := by
    let S_sing : Finset (BitString n → Bool) := Finset.univ.image singInd
    let S_all : Finset (BitString n → Bool) := insert univInd (insert emptyInd S_sing)
    have hzero : ∀ ω ∉ S_all, weight ω = 0 := by
      intro ω hω
      simp only [S_all, S_sing, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        not_or, not_exists] at hω
      have h3 : ¬ ∃ x, ω = singInd x := fun ⟨x, hx⟩ => hω.2.2 x hx.symm
      simp [weight, hω.1, hω.2.1, h3]
    rw [← Finset.sum_subset (Finset.subset_univ S_all) (fun ω _ hω => hzero ω hω)]
    have huniv_not : univInd ∉ insert emptyInd S_sing := by
      simp only [Finset.mem_insert, S_sing, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists]
      exact ⟨huniv_ne_empty, fun x hx => hsing_ne_univ x hx⟩
    have hempty_not : emptyInd ∉ S_sing := by
      simp only [S_sing, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun x hx => hsing_ne_empty x hx
    rw [Finset.sum_insert huniv_not, Finset.sum_insert hempty_not]
    have hw_sing : ∑ ω ∈ S_sing, weight ω =
        ((N * (N - 1) : ℕ) : ℝ≥0∞) / ((N * N : ℕ) : ℝ≥0∞) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hsing_inj h)]
      simp_rw [hw_sing_pt]
      rw [Finset.sum_const, Finset.card_univ, hN_card, nsmul_eq_mul, ← mul_div_assoc,
        ← Nat.cast_mul]
    rw [hw_univ, hw_empty, hw_sing, ← one_div, ← ENNReal.add_div, ← ENNReal.add_div, ← add_assoc]
    have hnum : (1 : ℝ≥0∞) + ((N - 1 : ℕ) : ℝ≥0∞) + ((N * (N - 1) : ℕ) : ℝ≥0∞) =
        ((N * N : ℕ) : ℝ≥0∞) := by
      have hnat : 1 + (N - 1) + N * (N - 1) = N * N := by
        obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
        rw [hk]
        simp only [Nat.add_sub_cancel]
        ring
      exact_mod_cast hnat
    rw [hnum]
    exact ENNReal.div_self hNN_ne0 (ENNReal.natCast_ne_top _)
  let μ : PMF (BitString n → Bool) := ⟨weight, hsum_weight ▸ hasSum_fintype weight⟩
  have hμ_apply (ω : BitString n → Bool) : μ ω = weight ω := rfl
  have hmarg_true (x : BitString n) : (μ.map fun ω => ω x) true = ((N : ℝ≥0∞))⁻¹ := by
    rw [PMF.map_apply, tsum_fintype]
    let S_pair : Finset (BitString n → Bool) := {univInd, singInd x}
    refine (Finset.sum_subset (Finset.subset_univ S_pair) fun ω _ hω => ?_).symm.trans ?_
    · simp only [S_pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hω
      by_cases h1 : ω = emptyInd
      · subst h1; simp [emptyInd]
      · by_cases h2 : ∃ y, ω = singInd y
        · obtain ⟨y, rfl⟩ := h2
          have hxy : x ≠ y := fun h => hω.2 (by rw [h])
          simp [singInd, hxy]
        · simp [hμ_apply, weight, hω.1, h1, h2]
    · rw [Finset.sum_pair (hsing_ne_univ x).symm]
      trans (((N * N : ℕ) : ℝ≥0∞)⁻¹ + ((N - 1 : ℕ) : ℝ≥0∞) / ((N * N : ℕ) : ℝ≥0∞))
      · congr 1
        · simp [univInd, hμ_apply, hw_univ]
        · simp [singInd, hμ_apply, hw_sing_pt]
      · rw [← one_div, ← ENNReal.add_div]
        have hnum : (1 : ℝ≥0∞) + ((N - 1 : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) := by
          have : 1 + (N - 1) = N := by omega
          exact_mod_cast this
        rw [hnum, div_eq_mul_inv, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl hN_ne0) (Or.inl (ENNReal.natCast_ne_top _)),
          ← mul_assoc, ENNReal.mul_inv_cancel hN_ne0 (ENNReal.natCast_ne_top _), one_mul]
  have hmarg_false (x : BitString n) :
      (μ.map fun ω => ω x) false = ((N - 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) := by
    have htot := (μ.map fun ω => ω x).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, hmarg_true x] at htot
    have h1 : (N : ℝ≥0∞)⁻¹ + ((N - 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) = 1 := by
      rw [← one_div, ← ENNReal.add_div]
      have hnum : (1 : ℝ≥0∞) + ((N - 1 : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) := by
        have : 1 + (N - 1) = N := by omega
        exact_mod_cast this
      rw [hnum]
      exact ENNReal.div_self hN_ne0 (ENNReal.natCast_ne_top _)
    have hne : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hN_ne0
    exact (ENNReal.add_right_inj hne).mp (htot.trans h1.symm)
  have hbiased : IsDeltaBiased ((N : ℝ)⁻¹) μ := fun x => by
    rw [hmarg_true x, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hind2 : IsDWiseIndependent 2 μ := by
    intro S hS
    ext f
    rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
    interval_cases hcard : S.card
    · obtain rfl := Finset.card_eq_zero.mp hcard
      rw [Fintype.prod_empty]
      trans (∑ ω : BitString n → Bool, μ ω)
      · refine Finset.sum_congr rfl fun ω _ => ?_
        have htriv : f = (∅ : Finset (BitString n)).restrict ω :=
          funext fun i => (Finset.notMem_empty _ i.2).elim
        simp [htriv]
      · exact hsum_weight
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      have hprod : ∏ i : ({x} : Finset (BitString n)), (μ.map fun ω => ω i.1) (f i) =
          (μ.map fun ω => ω x) (f ⟨x, Finset.mem_singleton_self x⟩) := by
        have h1 : (Finset.univ : Finset ({x} : Finset (BitString n))) =
            {⟨x, Finset.mem_singleton_self x⟩} := by
          ext ⟨y, hy⟩
          simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          exact Finset.mem_singleton.mp hy
        rw [h1, Finset.prod_singleton]
      rw [hprod, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : f = ({x} : Finset (BitString n)).restrict ω ↔
          f ⟨x, Finset.mem_singleton_self x⟩ = ω x := by
        constructor
        · intro h; exact congrFun h ⟨x, Finset.mem_singleton_self x⟩
        · intro h; funext ⟨y, hy⟩
          obtain rfl := Finset.mem_singleton.mp hy
          exact h
      by_cases h : f ⟨x, Finset.mem_singleton_self x⟩ = ω x
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hf => h (hiff.mp hf)), ite_eq_right h]
    · obtain ⟨x₁, x₂, hx, rfl⟩ := Finset.card_eq_two.mp hcard
      let b₁ := f ⟨x₁, Finset.mem_insert_self _ _⟩
      let b₂ := f ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hprod : ∏ i : ({x₁, x₂} : Finset (BitString n)), (μ.map fun ω => ω i.1) (f i) =
          (μ.map fun ω => ω x₁) b₁ * (μ.map fun ω => ω x₂) b₂ := by
        have h1 : (Finset.univ : Finset ({x₁, x₂} : Finset (BitString n))) =
            {⟨x₁, Finset.mem_insert_self _ _⟩,
             ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩} := by
          ext ⟨y, hy⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
            true_iff]
          exact Finset.mem_insert.mp hy |>.imp id Finset.mem_singleton.mp
        rw [h1, Finset.prod_pair (fun h => hx (congrArg Subtype.val h))]
      rw [hprod]
      have hiff (ω : BitString n → Bool) :
          f = ({x₁, x₂} : Finset (BitString n)).restrict ω ↔ ω x₁ = b₁ ∧ ω x₂ = b₂ := by
        constructor
        · intro h
          exact ⟨(congrFun h ⟨x₁, Finset.mem_insert_self _ _⟩).symm,
            (congrFun h ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).symm⟩
        · rintro ⟨h1, h2⟩
          funext ⟨y, hy⟩
          rcases Finset.mem_insert.mp hy with rfl | hy2
          · exact h1.symm
          · obtain rfl := Finset.mem_singleton.mp hy2
            exact h2.symm
      cases hb₁ : b₁ <;> cases hb₂ : b₂
      · rw [hmarg_false x₁, hmarg_false x₂]
        let S_ff : Finset (BitString n → Bool) :=
          insert emptyInd ((Finset.univ.erase x₁ |>.erase x₂).image singInd)
        refine (Finset.sum_subset (Finset.subset_univ S_ff) fun ω _ hω => ?_).symm.trans ?_
        · by_cases heq : f = ({x₁, x₂} : Finset (BitString n)).restrict ω
          · obtain ⟨h1, h2⟩ := (hiff ω).mp heq
            rw [hb₁] at h1; rw [hb₂] at h2
            by_cases hU : ω = univInd
            · subst hU; simp [univInd] at h1
            · by_cases hE : ω = emptyInd
              · exact (hω (hE ▸ Finset.mem_insert_self _ _)).elim
              · by_cases hS : ∃ z, ω = singInd z
                · obtain ⟨z, rfl⟩ := hS
                  have hz1 : z ≠ x₁ := fun h => by subst h; simp [singInd] at h1
                  have hz2 : z ≠ x₂ := fun h => by subst h; simp [singInd] at h2
                  exact (hω (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                    ⟨z, Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr ⟨hz1, Finset.mem_univ _⟩⟩,
                      rfl⟩))).elim
                · rw [ite_eq_left heq]; simp [hμ_apply, weight, hU, hE, hS]
          · rw [ite_eq_right heq]
        · have hempty_not : emptyInd ∉ (Finset.univ.erase x₁ |>.erase x₂).image singInd := by
            simp only [Finset.mem_image, not_exists, not_and]
            exact fun z _ h => hsing_ne_empty z h
          rw [Finset.sum_insert hempty_not, Finset.sum_image (fun _ _ _ _ h => hsing_inj h)]
          have hE_ok : f = ({x₁, x₂} : Finset (BitString n)).restrict emptyInd :=
            (hiff emptyInd).mpr ⟨by simp [emptyInd, hb₁], by simp [emptyInd, hb₂]⟩
          rw [ite_eq_left hE_ok]
          trans (μ emptyInd + ∑ _z ∈ (Finset.univ.erase x₁ |>.erase x₂),
              ((N - 1 : ℕ) : ℝ≥0∞) / ((N * N : ℕ) : ℝ≥0∞))
          · congr 1
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz2 : z ≠ x₂ := (Finset.mem_erase.mp hz).1
            have hz1 : z ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
            have hok : f = ({x₁, x₂} : Finset (BitString n)).restrict (singInd z) :=
              (hiff (singInd z)).mpr ⟨by simp [singInd, hz1.symm, hb₁],
                by simp [singInd, hz2.symm, hb₂]⟩
            rw [ite_eq_left hok, hμ_apply, hw_sing_pt]
          · rw [Finset.sum_const]
            have hcard_er : (Finset.univ.erase x₁ |>.erase x₂).card = N - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx.symm, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hN_card]
              omega
            rw [hcard_er, nsmul_eq_mul, ← mul_div_assoc, hμ_apply, hw_empty, ← ENNReal.add_div,
              div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul,
              ENNReal.mul_inv (Or.inl hN_ne0) (Or.inl (ENNReal.natCast_ne_top _))]
            have hnat : ((N - 1 : ℕ) : ℝ≥0∞) + ((N - 2 : ℕ) : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞) =
                ((N - 1 : ℕ) : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞) := by
              have : (N - 1) + (N - 2) * (N - 1) = (N - 1) * (N - 1) := by
                obtain ⟨k, hk⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
                rw [hk]
                simp only [Nat.add_sub_cancel]
                have : k + 2 - 1 = k + 1 := by omega
                rw [this]; ring
              exact_mod_cast this
            rw [hnat]; ring
      · rw [hmarg_false x₁, hmarg_true x₂]
        rw [Finset.sum_eq_single (singInd x₂)]
        · have hok : f = ({x₁, x₂} : Finset (BitString n)).restrict (singInd x₂) :=
            (hiff _).mpr ⟨by simp [singInd, hx, hb₁], by simp [singInd, hb₂]⟩
          rw [ite_eq_left hok, hμ_apply, hw_sing_pt, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl hN_ne0) (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
        · intro ω _ hne
          by_cases heq : f = ({x₁, x₂} : Finset (BitString n)).restrict ω
          · obtain ⟨h1, h2⟩ := (hiff ω).mp heq
            rw [hb₁] at h1; rw [hb₂] at h2
            by_cases hU : ω = univInd
            · subst hU; simp [univInd] at h1
            · by_cases hE : ω = emptyInd
              · subst hE; simp [emptyInd] at h2
              · by_cases hS : ∃ z, ω = singInd z
                · obtain ⟨z, rfl⟩ := hS
                  have hz2 : x₂ = z := by simpa [singInd] using h2
                  exact (hne (by rw [hz2])).elim
                · rw [ite_eq_left heq]; simp [hμ_apply, weight, hU, hE, hS]
          · rw [ite_eq_right heq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [hmarg_true x₁, hmarg_false x₂]
        rw [Finset.sum_eq_single (singInd x₁)]
        · have hok : f = ({x₁, x₂} : Finset (BitString n)).restrict (singInd x₁) :=
            (hiff _).mpr ⟨by simp [singInd, hb₁], by simp [singInd, hx.symm, hb₂]⟩
          rw [ite_eq_left hok, hμ_apply, hw_sing_pt, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl hN_ne0) (Or.inl (ENNReal.natCast_ne_top _))]
          ring
        · intro ω _ hne
          by_cases heq : f = ({x₁, x₂} : Finset (BitString n)).restrict ω
          · obtain ⟨h1, h2⟩ := (hiff ω).mp heq
            rw [hb₁] at h1; rw [hb₂] at h2
            by_cases hU : ω = univInd
            · subst hU; simp [univInd] at h2
            · by_cases hE : ω = emptyInd
              · subst hE; simp [emptyInd] at h1
              · by_cases hS : ∃ z, ω = singInd z
                · obtain ⟨z, rfl⟩ := hS
                  have hz1 : x₁ = z := by simpa [singInd] using h1
                  exact (hne (by rw [hz1])).elim
                · rw [ite_eq_left heq]; simp [hμ_apply, weight, hU, hE, hS]
          · rw [ite_eq_right heq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [hmarg_true x₁, hmarg_true x₂]
        rw [Finset.sum_eq_single univInd]
        · have hok : f = ({x₁, x₂} : Finset (BitString n)).restrict univInd :=
            (hiff _).mpr ⟨by simp [univInd, hb₁], by simp [univInd, hb₂]⟩
          rw [ite_eq_left hok, hμ_apply, hw_univ, Nat.cast_mul,
            ENNReal.mul_inv (Or.inl hN_ne0) (Or.inl (ENNReal.natCast_ne_top _))]
        · intro ω _ hne
          by_cases heq : f = ({x₁, x₂} : Finset (BitString n)).restrict ω
          · obtain ⟨h1, h2⟩ := (hiff ω).mp heq
            rw [hb₁] at h1; rw [hb₂] at h2
            by_cases hE : ω = emptyInd
            · subst hE; simp [emptyInd] at h1
            · by_cases hS : ∃ z, ω = singInd z
              · obtain ⟨z, rfl⟩ := hS
                have hz1 : x₁ = z := by simpa [singInd] using h1
                have hz2 : x₂ = z := by simpa [singInd] using h2
                exact (hx (hz1.trans hz2.symm)).elim
              · rw [ite_eq_left heq]; simp [hμ_apply, weight, hne, hE, hS]
          · rw [ite_eq_right heq]
        · intro h; exact (h (Finset.mem_univ _)).elim
  exact ⟨μ, hind2, hbiased, by rw [hμ_apply]; exact hw_univ⟩

/-- **Case-1 counterexample to un-repaired `claim:evasiveness for limited independence`**
(`SPAC-v-SPAC.tex:51-58`): the source claim omitted the deviation factor `γ` in the independence
condition `k ≤ min{d / (2 δ), 2^n / 2}`. At `n = 10`, `δ = 2^{-10}`, `d = 2`, `ε = 1/2`,
`k = 512`, all hypotheses of the source claim hold, yet there exist a `2`-wise independent
`δ`-biased subset distribution `μ` and a distribution `D` whose hitting probability is at least
`2^{-20} > exp(-k * ε / 6)`. -/
theorem counterexample_evasiveness_limited_independence :
    ∃ (n d k : ℕ) (δ ε : ℝ) (μ : PMF (BitString n → Bool)) (D : PMF (BitString n)),
      0 < δ ∧ δ < 1 / 2 ∧ 2 * δ ≤ ε ∧
      (k : ℝ) ≤ (d : ℝ) / (2 * δ) ∧ (k : ℝ) ≤ (2 : ℝ) ^ n / 2 ∧
      IsDWiseIndependent d μ ∧ IsDeltaBiased δ μ ∧
      Real.exp (-((k : ℝ) * ε / 6)) <
        (μ.toOuterMeasure {ω | EpsKHit D (setOfIndicator ω) ε k}).toReal := by
  classical
  obtain ⟨μ, hind2, hbiased, hμ_univ⟩ := exists_pairwise_allOnes_pmf 10 (by decide)
  let D : PMF (BitString 10) := PMF.uniformOfFintype (BitString 10)
  refine ⟨10, 2, 512, ((2 ^ 10 : ℕ) : ℝ)⁻¹, 1 / 2, μ, D,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hind2, hbiased, ?_⟩
  have hhit_univ : EpsKHit D (setOfIndicator (fun _ => true)) (1 / 2) 512 := by
    intro Hstar hHstar
    have hset : setOfIndicator (fun _ : BitString 10 => true) = Finset.univ := by
      ext x; simp [mem_setOfIndicator]
    rw [hset, probOfSet_uniform_eq_density]
    have hcard_ge : 512 ≤ (Finset.univ \ Hstar).card := by
      have h1 := Finset.le_card_sdiff Hstar (Finset.univ : Finset (BitString 10))
      have hcard : Fintype.card (BitString 10) = 1024 := by simp [BitString]
      rw [Finset.card_univ, hcard] at h1
      omega
    have hcard_r : (512 : ℝ) ≤ ((Finset.univ \ Hstar).card : ℝ) := by exact_mod_cast hcard_ge
    rw [density_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hprob_ge : ((2 ^ 10 * 2 ^ 10 : ℕ) : ℝ)⁻¹ ≤
      (μ.toOuterMeasure {ω | EpsKHit D (setOfIndicator ω) (1 / 2) 512}).toReal := by
    have hle : μ (fun _ => true) ≤
        μ.toOuterMeasure {ω | EpsKHit D (setOfIndicator ω) (1 / 2) 512} := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact μ.toOuterMeasure.mono (Set.singleton_subset_iff.mpr hhit_univ)
    have hto := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle
    simpa [hμ_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast] using hto
  have hexp_lt : Real.exp (-((512 : ℝ) * (1 / 2) / 6)) < ((2 ^ 10 * 2 ^ 10 : ℕ) : ℝ)⁻¹ := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpow20 : ((2 ^ 10 * 2 ^ 10 : ℕ) : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by norm_num
    rw [hpow20, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (20 : ℕ)),
      ← Real.exp_neg, Real.log_pow]
    refine Real.exp_lt_exp.mpr ?_
    push_cast; linarith
  exact hexp_lt.trans_le hprob_ge

/-- **Sharp repaired `claim:evasiveness for limited independence`** (`SPAC-v-SPAC.tex:51-58`):
for any `d`-wise independent `δ`-biased subset distribution `μ` over `{0, 1}^n` (`0 < δ`), any
distribution `D` over `{0, 1}^n`, any `k ≥ 1`, and any `ε ≥ 2 * δ` with `k * ε ≤ d`,
`Pr[D (ε, k)-hits H] ≤ exp(-k * ε / 6)`. -/
theorem claim_evasiveness_for_limited_independence {n d k : ℕ} {δ ε : ℝ}
    {μ : PMF (BitString n → Bool)} (hδ : 0 < δ) (hε : 2 * δ ≤ ε) (hk : 1 ≤ k)
    (hd_ge : (k : ℝ) * ε ≤ (d : ℝ)) (hind : IsDWiseIndependent d μ) (hbias : IsDeltaBiased δ μ)
    (D : PMF (BitString n)) :
    (μ.toOuterMeasure {ω | EpsKHit D (setOfIndicator ω) ε k}).toReal ≤
      Real.exp (-((k : ℝ) * ε / 6)) := by
  classical
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let Hstar : Finset (BitString n) :=
    Finset.univ.filter fun x => 1 / (k : ℝ) ≤ (D x).toReal
  have hHstar_card : Hstar.card ≤ k := by
    have hsum : (Hstar.card : ℝ) * (1 / (k : ℝ)) ≤ 1 := by
      calc (Hstar.card : ℝ) * (1 / (k : ℝ))
          = ∑ _x ∈ Hstar, (1 / (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Hstar, (D x).toReal :=
            Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x : BitString n, (D x).toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        _ = 1 := Cslib.Probability.PMF.sum_toReal D
    have hle : (Hstar.card : ℝ) ≤ (k : ℝ) := by
      rw [mul_one_div, div_le_one hk_pos] at hsum; exact hsum
    exact_mod_cast hle
  let w : BitString n → ℝ := fun x => if x ∈ Hstar then 0 else (k : ℝ) * (D x).toReal
  have hw_Icc : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    dsimp only [w]
    split_ifs with hx
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨by positivity, ?_⟩
      have hlt : (D x).toReal < 1 / (k : ℝ) := by
        simpa [Hstar] using hx
      rw [lt_div_iff₀ hk_pos] at hlt
      linarith
  have hsub : {ω | EpsKHit D (setOfIndicator ω) ε k} ⊆
      {ω | (k : ℝ) * ε ≤ ∑ x : BitString n, if ω x then w x else 0} := by
    intro ω hω
    have hhit := hω Hstar hHstar_card
    have hsum_eq : ∑ x : BitString n, (if ω x then w x else 0) =
        (k : ℝ) * probOfSet D (setOfIndicator ω \ Hstar) := by
      rw [probOfSet_eq_sum, Finset.mul_sum]
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm.trans
        (Finset.sum_congr rfl fun x hx => ?_)
      · simp only [Finset.mem_sdiff, mem_setOfIndicator] at hx
        by_cases h1 : ω x = true
        · have h2 : x ∈ Hstar := by tauto
          simp [h1, w, h2]
        · simp [h1]
      · simp only [Finset.mem_sdiff, mem_setOfIndicator] at hx
        simp [hx.1, hx.2, w]
    change (k : ℝ) * ε ≤ _
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left hhit hk_pos.le
  set mean := ∑ x : BitString n, ((μ.map fun ω => ω x) true).toReal * w x
  have hmean_le : mean ≤ (k : ℝ) * δ := by
    have h1 : mean = δ * ∑ x : BitString n, w x := by
      dsimp only [mean]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hbias x]
    rw [h1]
    have hw_sum : ∑ x : BitString n, w x ≤ (k : ℝ) := by
      calc ∑ x : BitString n, w x
          ≤ ∑ x : BitString n, (k : ℝ) * (D x).toReal :=
            Finset.sum_le_sum fun x _ => by
              dsimp only [w]; split_ifs <;> [positivity; exact le_rfl]
        _ = (k : ℝ) * ∑ x : BitString n, (D x).toReal := (Finset.mul_sum ..).symm
        _ = (k : ℝ) := by rw [Cslib.Probability.PMF.sum_toReal, mul_one]
    nlinarith
  by_cases hmean_pos : 0 < mean
  · let γ : ℝ := (k : ℝ) * ε / mean - 1
    have hγ_ge1 : 1 ≤ γ := by
      dsimp only [γ]
      have : 2 * mean ≤ (k : ℝ) * ε := by nlinarith
      rw [le_sub_iff_add_le, le_div_iff₀ hmean_pos]
      linarith
    have hγ_pos : 0 < γ := by linarith
    have h1γ_mean : (1 + γ) * mean = (k : ℝ) * ε := by
      dsimp only [γ]; field_simp [hmean_pos.ne']; ring
    have hmean_γ : mean * γ ≤ (d : ℝ) := by nlinarith
    have hsss := sss_tail_bound_weighted_exp_div hind w hw_Icc hγ_pos hmean_pos hmean_γ
    rw [h1γ_mean] at hsss
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub).trans (hsss.trans ?_)
    refine Real.exp_le_exp.mpr ?_
    have h2γ_pos : 0 < 2 + γ := by linarith
    have hkey : (1 + γ) / 6 ≤ γ ^ 2 / (2 + γ) := by
      rw [div_le_div_iff₀ (by norm_num) h2γ_pos]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hkey hmean_pos.le
    rw [div_mul_eq_mul_div, h1γ_mean, div_mul_eq_mul_div] at hmul
    linarith
  · -- `mean = 0`, so `w x = 0` for all `x`, hence `{ω | EpsKHit ...} = ∅`.
    have hmean_nn : 0 ≤ mean :=
      Finset.sum_nonneg fun x _ => mul_nonneg (by rw [hbias]; exact hδ.le) (hw_Icc x).1
    have hmean_zero : mean = 0 := le_antisymm (not_lt.mp hmean_pos) hmean_nn
    have hw_zero : ∀ x, w x = 0 := fun x => by
      have h0 : ((μ.map fun ω => ω x) true).toReal * w x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
          mul_nonneg (by rw [hbias]; exact hδ.le) (hw_Icc y).1)).mp hmean_zero x (Finset.mem_univ _)
      rw [hbias] at h0
      exact (mul_eq_zero.mp h0).resolve_left hδ.ne'
    have hempty : {ω | EpsKHit D (setOfIndicator ω) ε k} = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      have hge := hsub hω
      change (k : ℝ) * ε ≤ ∑ x : BitString n, if ω x then w x else 0 at hge
      simp only [hw_zero, ite_self, Finset.sum_const_zero] at hge
      nlinarith
    rw [hempty, show μ.toOuterMeasure ∅ = 0 from μ.toOuterMeasure.empty, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le

/-- Generalized exponential tail for `claim_evasiveness_for_limited_independence` when
`ε ≥ (32/17) δ`
(needed in `lem_PRG_evasive_formal` to support arbitrary non-dyadic real `δ`). -/
theorem claim_evasiveness_for_limited_independence_sharp {n d k : ℕ} {δ ε : ℝ}
    {μ : PMF (BitString n → Bool)} (hδ : 0 < δ) (hε : (32 / 17 : ℝ) * δ ≤ ε) (hk : 1 ≤ k)
    (hd_ge : (k : ℝ) * ε ≤ (d : ℝ)) (hind : IsDWiseIndependent d μ) (hbias : IsDeltaBiased δ μ)
    (D : PMF (BitString n)) :
    (μ.toOuterMeasure {ω | EpsKHit D (setOfIndicator ω) ε k}).toReal ≤
      Real.exp (-((k : ℝ) * ε / 7)) := by
  classical
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let Hstar : Finset (BitString n) := Finset.univ.filter fun x => 1 / (k : ℝ) ≤ (D x).toReal
  have hHstar_card : Hstar.card ≤ k := by
    have hsum : (Hstar.card : ℝ) * (1 / (k : ℝ)) ≤ 1 := by
      calc (Hstar.card : ℝ) * (1 / (k : ℝ))
          = ∑ _x ∈ Hstar, (1 / (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Hstar, (D x).toReal :=
            Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x : BitString n, (D x).toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        _ = 1 := Cslib.Probability.PMF.sum_toReal D
    have hle : (Hstar.card : ℝ) ≤ (k : ℝ) := by
      rw [mul_one_div, div_le_one hk_pos] at hsum; exact hsum
    exact_mod_cast hle
  let w : BitString n → ℝ := fun x => if x ∈ Hstar then 0 else (k : ℝ) * (D x).toReal
  have hw_Icc : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    dsimp only [w]
    split_ifs with hx
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨by positivity, ?_⟩
      have hlt : (D x).toReal < 1 / (k : ℝ) := by simpa [Hstar] using hx
      rw [lt_div_iff₀ hk_pos] at hlt; linarith
  have hsub : {ω | EpsKHit D (setOfIndicator ω) ε k} ⊆
      {ω | (k : ℝ) * ε ≤ ∑ x : BitString n, if ω x then w x else 0} := by
    intro ω hω
    have hhit := hω Hstar hHstar_card
    have hsum_eq : ∑ x : BitString n, (if ω x then w x else 0) =
        (k : ℝ) * probOfSet D (setOfIndicator ω \ Hstar) := by
      rw [probOfSet_eq_sum, Finset.mul_sum]
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm.trans
        (Finset.sum_congr rfl fun x hx => ?_)
      · simp only [Finset.mem_sdiff, mem_setOfIndicator] at hx
        by_cases h1 : ω x = true
        · have h2 : x ∈ Hstar := by tauto
          simp [h1, w, h2]
        · simp [h1]
      · simp only [Finset.mem_sdiff, mem_setOfIndicator] at hx
        simp [hx.1, hx.2, w]
    change (k : ℝ) * ε ≤ _; rw [hsum_eq]; exact mul_le_mul_of_nonneg_left hhit hk_pos.le
  set mean := ∑ x : BitString n, ((μ.map fun ω => ω x) true).toReal * w x
  have hmean_le : mean ≤ (k : ℝ) * δ := by
    have h1 : mean = δ * ∑ x : BitString n, w x := by
      dsimp only [mean]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hbias x]
    rw [h1]
    have hw_sum : ∑ x : BitString n, w x ≤ (k : ℝ) := by
      calc ∑ x : BitString n, w x
          ≤ ∑ x : BitString n, (k : ℝ) * (D x).toReal :=
            Finset.sum_le_sum fun x _ => by dsimp only [w]; split_ifs <;> [positivity; exact le_rfl]
        _ = (k : ℝ) * ∑ x : BitString n, (D x).toReal := (Finset.mul_sum ..).symm
        _ = (k : ℝ) := by rw [Cslib.Probability.PMF.sum_toReal, mul_one]
    nlinarith
  by_cases hmean_pos : 0 < mean
  · let γ : ℝ := (k : ℝ) * ε / mean - 1
    have hγ_ge : (15 / 17 : ℝ) ≤ γ := by
      dsimp only [γ]
      have : (32 / 17 : ℝ) * mean ≤ (k : ℝ) * ε := by nlinarith
      rw [le_sub_iff_add_le, le_div_iff₀ hmean_pos]; linarith
    have hγ_pos : 0 < γ := by linarith
    have h1γ_mean : (1 + γ) * mean = (k : ℝ) * ε := by
      dsimp only [γ]; field_simp [hmean_pos.ne']; ring
    have hmean_γ : mean * γ ≤ (d : ℝ) := by nlinarith
    have hsss := sss_tail_bound_weighted_exp_div hind w hw_Icc hγ_pos hmean_pos hmean_γ
    rw [h1γ_mean] at hsss
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub).trans (hsss.trans ?_)
    refine Real.exp_le_exp.mpr ?_
    have h2γ_pos : 0 < 2 + γ := by linarith
    have hkey : (1 + γ) / 7 ≤ γ ^ 2 / (2 + γ) := by
      rw [div_le_div_iff₀ (by norm_num) h2γ_pos]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hkey hmean_pos.le
    rw [div_mul_eq_mul_div, h1γ_mean, div_mul_eq_mul_div] at hmul
    linarith
  · have hmean_nn : 0 ≤ mean :=
      Finset.sum_nonneg fun x _ => mul_nonneg (by rw [hbias]; exact hδ.le) (hw_Icc x).1
    have hmean_zero : mean = 0 := le_antisymm (not_lt.mp hmean_pos) hmean_nn
    have hw_zero : ∀ x, w x = 0 := fun x => by
      have h0 : ((μ.map fun ω => ω x) true).toReal * w x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
          mul_nonneg (by rw [hbias]; exact hδ.le) (hw_Icc y).1)).mp hmean_zero x (Finset.mem_univ _)
      rw [hbias] at h0
      exact (mul_eq_zero.mp h0).resolve_left hδ.ne'
    have hempty : {ω | EpsKHit D (setOfIndicator ω) ε k} = ∅ := by
      ext ω; simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      have hge := hsub hω
      change (k : ℝ) * ε ≤ ∑ x : BitString n, if ω x then w x else 0 at hge
      simp only [hw_zero, ite_self, Finset.sum_const_zero] at hge
      nlinarith
    rw [hempty, show μ.toOuterMeasure ∅ = 0 from μ.toOuterMeasure.empty, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le

/-! ### Corollary `cor:cantelli` (`SPAC-v-SPAC.tex:107-110`) -/

private theorem sum_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b, ((μ.map f) b).toReal * g b = ∑ a, (μ a).toReal * g (f a) := by
  classical
  simp_rw [Cslib.Probability.PMF.map_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Corollary `cor:cantelli`** (`SPAC-v-SPAC.tex:107-110`): if `{1[x ∈ H]}_{x ∈ {0, 1}^n}` is
`d`-wise independent (`d ≥ 2`) and `δ`-biased with `δ ≥ 2^{-n}`, then `|H| > δ * 2^{n-1}` with
probability at least `1/5`. -/
theorem cor_cantelli {n d : ℕ} {δ : ℝ} {μ : PMF (BitString n → Bool)}
    (hd : 2 ≤ d) (hδ_lo : (2 : ℝ) ^ (-(n : ℤ)) ≤ δ)
    (hind : IsDWiseIndependent d μ) (hbias : IsDeltaBiased δ μ) :
    (1 / 5 : ℝ) ≤
      (μ.toOuterMeasure {ω | δ * (2 : ℝ) ^ n / 2 < ((setOfIndicator ω).card : ℝ)}).toReal := by
  classical
  have hδ_pos : 0 < δ := (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))).trans_le hδ_lo
  have hδ_le1 : δ ≤ 1 := by
    have h0 := hbias (fun _ => false)
    rw [← h0]
    have hle := PMF.coe_le_one (μ.map fun ω => ω (fun _ => false)) true
    exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).mpr hle
  let X (ω : BitString n → Bool) : ℝ := -(((setOfIndicator ω).card : ℝ))
  let mean : ℝ := δ * (2 : ℝ) ^ n
  have hmean_ge1 : 1 ≤ mean := by
    have h2 : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    dsimp only [mean]; nlinarith
  have hcard_eq (ω : BitString n → Bool) :
      ((setOfIndicator ω).card : ℝ) = ∑ x : BitString n, if ω x then (1 : ℝ) else 0 := by
    rw [card_setOfIndicator, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => by cases ω x <;> simp
  have hEX : ∑ ω, (μ ω).toReal * ((setOfIndicator ω).card : ℝ) = mean := by
    simp_rw [hcard_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (x : BitString n) :
        ∑ ω : BitString n → Bool, (μ ω).toReal * (if ω x then (1 : ℝ) else 0) = δ := by
      have hmap := sum_map_mul μ (fun ω => ω x) (fun b => if b then (1 : ℝ) else 0)
      rw [Fintype.sum_bool] at hmap
      simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero,
        hbias x] at hmap
      exact hmap.symm
    simp_rw [hinner, Finset.sum_const, Finset.card_univ]
    simp [BitString, mean, mul_comm]
  have hEX_neg : ∑ ω, (μ ω).toReal * X ω = -mean := by
    simp only [X, mul_neg, Finset.sum_neg_distrib, hEX]
  -- Pairwise second moment `E[|H|^2] = δ * 2^n + δ^2 * 2^n * (2^n - 1)`, so `Var(|H|) ≤ mean`.
  have hEX2 : ∑ ω, (μ ω).toReal * (((setOfIndicator ω).card : ℝ)) ^ 2 =
      mean + δ ^ 2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) := by
    have hsq (ω : BitString n → Bool) :
        (((setOfIndicator ω).card : ℝ)) ^ 2 =
        ∑ x : BitString n, ∑ y : BitString n,
          (if ω x then (1 : ℝ) else 0) * (if ω y then (1 : ℝ) else 0) := by
      rw [hcard_eq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.mul_sum ..
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap (x : BitString n) :
        ∑ ω : BitString n → Bool, ∑ y : BitString n,
          (μ ω).toReal * ((if ω x then (1 : ℝ) else 0) * (if ω y then (1 : ℝ) else 0)) =
        ∑ y : BitString n, if x = y then δ else δ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left rfl]
        have hmap := sum_map_mul μ (fun ω => ω x)
          (fun b => (if b then (1 : ℝ) else 0) * (if b then (1 : ℝ) else 0))
        rw [Fintype.sum_bool] at hmap
        simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero,
          hbias x] at hmap
        exact hmap.symm
      · rw [ite_eq_right hxy]
        have hind_pair := hind {x, y} (by rw [Finset.card_pair hxy]; exact hd)
        have hmap := sum_map_mul μ ({x, y} : Finset (BitString n)).restrict
          (fun v => (if v ⟨x, by simp⟩ then (1 : ℝ) else 0) * (if v ⟨y,
            by simp⟩ then (1 : ℝ) else 0))
        rw [hind_pair] at hmap
        have hprod_eval :
            ∑ v : ({x, y} : Finset (BitString n)) → Bool,
              ((Cslib.Probability.PMF.pi fun i : ({x, y} : Finset (BitString n)) =>
                μ.map fun ω => ω i.1) v).toReal *
              ((if v ⟨x, by simp⟩ then (1 : ℝ) else 0) * (if v ⟨y, by simp⟩ then (1 : ℝ) else 0)) =
            δ ^ 2 := by
          rw [Finset.sum_eq_single (fun _ => true)]
          · rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
            have huniv : (Finset.univ : Finset ({x, y} : Finset (BitString n))) =
                {⟨x, by simp⟩, ⟨y, by simp⟩} := by
              ext ⟨z, hz⟩
              simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
                true_iff]
              exact Finset.mem_insert.mp hz |>.imp id Finset.mem_singleton.mp
            rw [huniv, Finset.prod_pair (fun h => hxy (congrArg Subtype.val h))]
            simp only [ite_true, mul_one, hbias x, hbias y, sq]
          · intro v _ hne
            have ⟨i, hi⟩ : ∃ i, v i = false := by
              by_contra h; push Not at h
              exact hne (funext fun i => by
                cases hv : v i with
                | false => exact (h i hv).elim
                | true => rfl)
            have hi' : i = ⟨x, by simp⟩ ∨ i = ⟨y, by simp⟩ := by
              rcases Finset.mem_insert.mp i.2 with hx' | hy'
              · exact Or.inl (Subtype.ext hx')
              · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hy'))
            rcases hi' with rfl | rfl <;> simp [hi]
          · intro h; exact (h (Finset.mem_univ _)).elim
        dsimp only [Finset.restrict_def] at hmap
        exact hmap.symm.trans hprod_eval
    simp_rw [hswap]
    have hinner2 (x : BitString n) :
        ∑ y : BitString n, (if x = y then δ else δ ^ 2) = δ + δ ^ 2 * ((2 : ℝ) ^ n - 1) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun y : BitString n => if x =
        y then δ else δ ^ 2)
        (Finset.mem_univ x)
      rw [← hsplit, ite_eq_left rfl]
      congr 1
      have hcongr : ∑ y ∈ Finset.univ.erase x, (if x = y then δ else δ ^ 2) =
          ∑ _y ∈ Finset.univ.erase x, δ ^ 2 :=
        Finset.sum_congr rfl fun y hy => ite_eq_right (Finset.ne_of_mem_erase hy).symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hcard : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
      rw [hcard, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_pow _ _ two_pos), Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one, mul_comm]
    simp_rw [hinner2, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
    rw [hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    dsimp only [mean]; ring
  have hvar : ∑ ω, (μ ω).toReal * (X ω - -mean) ^ 2 ≤ mean := by
    have hcongr : ∑ ω, (μ ω).toReal * (X ω - -mean) ^ 2 =
        (∑ ω, (μ ω).toReal * (((setOfIndicator ω).card : ℝ)) ^ 2) -
        2 * mean * (∑ ω, (μ ω).toReal * ((setOfIndicator ω).card : ℝ)) +
        mean ^ 2 * (∑ ω, (μ ω).toReal) := by
      have : ∀ ω, (μ ω).toReal * (X ω - -mean) ^ 2 =
          (μ ω).toReal * (((setOfIndicator ω).card : ℝ)) ^ 2 -
          2 * mean * ((μ ω).toReal * ((setOfIndicator ω).card : ℝ)) +
          mean ^ 2 * (μ ω).toReal := fun ω => by dsimp only [X]; ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcongr, hEX2, hEX, Cslib.Probability.PMF.sum_toReal]
    have h2nn : (0 : ℝ) ≤ δ ^ 2 * (2 : ℝ) ^ n := by positivity
    dsimp only [mean]; nlinarith
  have hcant := cantelli_mul_le μ X (t := mean / 2) (by positivity)
  rw [hEX_neg] at hcant
  dsimp only at hcant
  have hset_eq : {ω | mean / 2 ≤ X ω - -mean} =
      {ω | ((setOfIndicator ω).card : ℝ) ≤ δ * (2 : ℝ) ^ n / 2} := by
    ext ω; simp only [Set.mem_ofPred_eq]; dsimp only [X, mean]; constructor <;> intro h <;> linarith
  rw [hset_eq] at hcant
  set v := ∑ ω, (μ ω).toReal * (X ω - -mean) ^ 2
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hprob_le : (μ.toOuterMeasure {ω | ((setOfIndicator ω).card : ℝ) ≤
    δ * (2 : ℝ) ^ n / 2}).toReal ≤
      4 / 5 := by
    have hvt_pos : 0 < v + (mean / 2) ^ 2 := by positivity
    have h1 : (μ.toOuterMeasure {ω | ((setOfIndicator ω).card : ℝ) ≤ δ * (2 : ℝ) ^ n / 2}).toReal ≤
        v / (v + (mean / 2) ^ 2) := (le_div_iff₀ hvt_pos).mpr (by linarith)
    have h2 : v / (v + (mean / 2) ^ 2) ≤ 4 / 5 := by
      rw [div_le_iff₀ hvt_pos]
      nlinarith
    exact h1.trans h2
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
    {ω | δ * (2 : ℝ) ^ n / 2 < ((setOfIndicator ω).card : ℝ)}
  have hceq : {ω : BitString n → Bool | δ * (2 : ℝ) ^ n / 2 < ((setOfIndicator ω).card : ℝ)}ᶜ =
      {ω : BitString n → Bool | ((setOfIndicator ω).card : ℝ) ≤ δ * (2 : ℝ) ^ n / 2} := by
    ext ω; simp
  rw [hceq] at hcomp
  linarith


end Papers.arxiv_2512_01276
