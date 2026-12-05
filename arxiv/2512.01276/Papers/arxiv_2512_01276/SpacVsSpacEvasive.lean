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

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Probability.KWiseIndependent.Polynomial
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
import Papers.arxiv_2512_01276.SpacVsPac
import Papers.arxiv_2512_01276.SpacVsSpacPRG

/-!
# Explicit Partially Evasive Sets and Samplable-Set Evasiveness (`arXiv:2512.01276`)

This module formalizes `lem:PRG evasive formal` (`SPAC-v-SPAC.tex:28-37`) and the Section 5.2
helper claims (`SPAC-v-SPAC.tex:216-250`):

- `lem_PRG_evasive_formal`: explicit partially evasive subset with `O(t n log^2 t)` membership
  circuit size.
- `claim_H_is_large`: collision-free cardinality bound for `d`-wise independent marginally uniform
  tuples (`SPAC-v-SPAC.tex:216-240`).
- `counterexample_samplable_H_evasive` & `claim_samplable_H_is_evasive`: Case-1 disproof of
  `claim:samplable H is evasive` (`SPAC-v-SPAC.tex:242-250`) without `k * ε ≤ d`, and its sharp
  repair under `k * ε ≤ d`.
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Probability
open Cslib.MachineLearning.PACLearning
open scoped BigOperators ENNReal

private theorem outerMeasure_biUnion_finset_le_ev {α ι : Type*} (μ : PMF α) (s : Finset ι)
    (f : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, f i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (f i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show μ.toOuterMeasure ∅ = 0 from μ.toOuterMeasure.empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top μ _,
       Cslib.Probability.PMF.toOuterMeasure_ne_top μ _⟩)
      (MeasureTheory.measure_union_le _ _)).trans ?_
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)]
    linarith

private theorem sum_map_mul_ev {α β : Type*} [Fintype α] [Fintype β]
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

/-! ### Lemma `lem:PRG evasive formal` (`SPAC-v-SPAC.tex:28-37`) -/

/-- **Lemma `lem:PRG evasive formal`** (`SPAC-v-SPAC.tex:28-37`): for every `n ≥ 1`, `t ≥ n`, and
`δ ∈ [2^{-n}, 1]`, there exists a `δ`-dense set `H ⊆ {0, 1}^n` such that:
1. Membership in `H` is computed by a Boolean circuit of size `O(t * n * log^2(t + 2))`.
2. For all `n ≤ s ≤ t` and `ε ≥ 4 * δ`, `H` `(ε, ⌈1400 * s * log(s + 2) / ε⌉₊)`-evades all
   size-`s` distributions. -/
theorem lem_PRG_evasive_formal :
    ∃ C_circ : ℕ, 1 ≤ C_circ ∧
      ∀ {n t : ℕ}, 1 ≤ n → n ≤ t → ∀ {δ : ℝ},
        (2 : ℝ) ^ (-(n : ℤ)) ≤ δ → δ ≤ 1 →
        ∃ H : Finset (BitString n),
          IsDeltaDense n δ H ∧
          (complexity Boolean.interpretation (single fun x => decide (x ∈ H)) : ℝ) ≤
            (C_circ : ℝ) * (t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 ∧
          ∀ s : ℕ, n ≤ s → s ≤ t → ∀ ε : ℝ, 4 * δ ≤ ε →
            EpsKEvades n H ε ⌈1400 * (s : ℝ) * Real.log ((s : ℝ) + 2) / ε⌉₊ s := by
  classical
  obtain ⟨C_prg, hC_prg, hprg⟩ := exists_explicit_dwise_threshold_prg
  refine ⟨702 * C_prg + 4, by omega, fun {n t} hn hnt {δ} hδ_lo hδ_hi => ?_⟩
  have ht1 : 1 ≤ t := hn.trans hnt
  have hLt_ge : (1 : ℝ) ≤ Real.log ((t : ℝ) + 2) := by
    have h56 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (5 / 6 : ℝ))
    have h65 : (1 / 6 : ℝ) ≤ Real.log (6 / 5 : ℝ) := by
      rw [show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv] at h56; linarith
    have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
      calc (1 : ℝ) ≤ 6 * Real.log (6 / 5 : ℝ) := by linarith
        _ = Real.log ((6 / 5 : ℝ) ^ 6) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log 3 := Real.log_le_log (by positivity) (by norm_num)
    have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    exact hlog3.trans (Real.log_le_log (by norm_num) (by linarith))
  by_cases hδ_small : δ ≤ 1 / 4
  · -- Main regime `2^{-n} ≤ δ ≤ 1/4`: use threshold PRG with bias `δ' = T / 2^{n+3} ∈ [2δ, 17δ/8]`.
    let T : ℕ := ⌈2 * δ * (2 : ℝ) ^ (n + 3)⌉₊
    let δ' : ℝ := (T : ℝ) / (2 : ℝ) ^ (n + 3)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 3) := by positivity
    have hδ_pos : 0 < δ := (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))).trans_le hδ_lo
    have hT_le : T ≤ 2 ^ (n + 3) := by
      dsimp only [T]
      exact Nat.ceil_le.mpr (by
        have : 2 * δ ≤ 1 / 2 := by linarith
        push_cast; nlinarith)
    have hδ'_lo : 2 * δ ≤ δ' := by
      dsimp only [δ', T]
      rw [le_div_iff₀ h2n_pos]
      exact Nat.le_ceil _
    have hδ'_hi : δ' ≤ (17 / 8 : ℝ) * δ := by
      dsimp only [δ', T]
      rw [div_le_iff₀ h2n_pos]
      have hceil_lt : (⌈2 * δ * (2 : ℝ) ^ (n + 3)⌉₊ : ℝ) < 2 * δ * (2 : ℝ) ^ (n + 3) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1_le : (1 : ℝ) ≤ (1 / 8 : ℝ) * δ * (2 : ℝ) ^ (n + 3) := by
        have hmul : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (n + 3) = 8 := by
          rw [pow_add, zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (by positivity)]
          norm_num
        nlinarith
      linarith
    have hδ'_pos : 0 < δ' := by linarith
    have hδ'_ge_2n : (2 : ℝ) ^ (-(n : ℤ)) ≤ δ' := by linarith
    let d : ℕ := ⌈701 * (t : ℝ) * Real.log ((t : ℝ) + 2)⌉₊
    have hd_ge2 : 2 ≤ d := by
      dsimp only [d]
      have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      have h1 : (2 : ℝ) ≤ 701 * (t : ℝ) * Real.log ((t : ℝ) + 2) := by nlinarith only [ht_r, hLt_ge]
      exact_mod_cast h1.trans (Nat.le_ceil _)
    have hd_le : (d : ℝ) ≤ (702 : ℕ) * (t : ℝ) * Real.log ((t : ℝ) + 2) := by
      dsimp only [d]
      have hlt : (⌈701 * (t : ℝ) * Real.log ((t : ℝ) + 2)⌉₊ : ℝ) <
          701 * (t : ℝ) * Real.log ((t : ℝ) + 2) + 1 := Nat.ceil_lt_add_one (by positivity)
      have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      have h1 : (1 : ℝ) ≤ (t : ℝ) * Real.log ((t : ℝ) + 2) := by nlinarith
      push_cast; linarith
    obtain ⟨μ, hind, hbias, hcirc⟩ := hprg hn hnt (by omega) (by decide : 1 ≤ 702) hT_le hd_le
    -- Bad event: either `|H| ≤ δ' * 2^n / 2` or some size-`s` `D` hits `H` at a grid level `ε_i`.
    let epsGrid (i : Option (Fin (n + 1))) : ℝ :=
      match i with
      | none => 4 * δ
      | some j => (2 : ℝ) ^ (-(j.1 : ℤ))
    let kGrid (s : ℕ) (i : Option (Fin (n + 1))) : ℕ :=
      ⌈700 * (s : ℝ) * Real.log ((s : ℝ) + 2) / epsGrid i⌉₊
    let badDense : Set (BitString n → Bool) :=
      {ω | ((setOfIndicator ω).card : ℝ) ≤ δ' * (2 : ℝ) ^ n / 2}
    let badHit : Set (BitString n → Bool) :=
      {ω | ∃ s ∈ Finset.Icc n t, ∃ i : Option (Fin (n + 1)), 4 * δ ≤ epsGrid i ∧
        ∃ D : PMF (BitString n), IsSizeSDistribution n s D ∧
          EpsKHit D (setOfIndicator ω) (epsGrid i) (kGrid s i)}
    have hbadDense : (μ.toOuterMeasure badDense).toReal ≤ 4 / 5 := by
      have hcant := cor_cantelli hd_ge2 hδ'_ge_2n hind hbias
      have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
        {ω | δ' * (2 : ℝ) ^ n / 2 < ((setOfIndicator ω).card : ℝ)}
      have hceq : {ω : BitString n → Bool | δ' * (2 : ℝ) ^ n / 2 < ((setOfIndicator ω).card : ℝ)}ᶜ =
          badDense := by ext ω; simp [badDense]
      rw [hceq] at hcomp; linarith
    -- Union bound `Pr[badHit] < 1/5` using `card_sizeSDistributions_le` and
    -- `claim_evasiveness_..._sharp`.
    have hbadHit : (μ.toOuterMeasure badHit).toReal < 1 / 5 := by
      have hbound_si : ∀ s ∈ Finset.Icc n t, ∀ i : Option (Fin (n + 1)),
          (μ.toOuterMeasure {ω | 4 * δ ≤ epsGrid i ∧
            ∃ D, IsSizeSDistribution n s D ∧
              EpsKHit D (setOfIndicator ω) (epsGrid i) (kGrid s i)}).toReal ≤
          Real.exp (-(70 * (s : ℝ) * Real.log ((s : ℝ) + 2))) := by
        intro s hs i
        have hns : n ≤ s := (Finset.mem_Icc.mp hs).1
        have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
        have hs1 : 1 ≤ s := hn.trans hns
        by_cases hεi : 4 * δ ≤ epsGrid i
        · have hεi_pos : 0 < epsGrid i := by linarith
          have hεi_le1 : epsGrid i ≤ 1 := by
            cases i with
            | none => dsimp only [epsGrid]; linarith
            | some j =>
              dsimp only [epsGrid]
              exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          have hLs_ge : (2 / 3 : ℝ) ≤ Real.log ((s : ℝ) + 2) := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)
            rw [Real.log_inv] at h
            have hs_r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
            exact (by linarith : (2 / 3 : ℝ) ≤ Real.log 3).trans
              (Real.log_le_log (by norm_num) (by linarith))
          have hk_ge1 : 1 ≤ kGrid s i := Nat.ceil_pos.mpr (by positivity)
          have hkε_le_d : (kGrid s i : ℝ) * epsGrid i ≤ (d : ℝ) := by
            have hceil_lt : (kGrid s i : ℝ) <
                700 * (s : ℝ) * Real.log ((s : ℝ) + 2) / epsGrid i + 1 :=
              Nat.ceil_lt_add_one (by positivity)
            have h1 : (kGrid s i : ℝ) * epsGrid i <
                700 * (s : ℝ) * Real.log ((s : ℝ) + 2) + epsGrid i := by
              have := mul_lt_mul_of_pos_right hceil_lt hεi_pos
              rwa [add_mul, div_mul_cancel₀ _ hεi_pos.ne', one_mul] at this
            have hs_le_t : (s : ℝ) * Real.log ((s : ℝ) + 2) ≤ (t : ℝ) * Real.log ((t : ℝ) + 2) :=
              mul_le_mul (by exact_mod_cast hst)
                (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hst 2))
                (by linarith) (by positivity)
            have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
            have h1_le_tLt : (1 : ℝ) ≤ (t : ℝ) * Real.log ((t : ℝ) + 2) := by nlinarith
            have hd_ge' : 701 * (t : ℝ) * Real.log ((t : ℝ) + 2) ≤ (d : ℝ) := Nat.le_ceil _
            linarith
          have hεi_32 : (32 / 17 : ℝ) * δ' ≤ epsGrid i := by linarith
          -- Union bound over all size-`s` distributions `D ∈ sizeSFinset`.
          have hfin_D := (card_sizeSDistributions_le n s).1
          let sizeSDists : Finset (PMF (BitString n)) := hfin_D.toFinset
          have hmem_D : ∀ D, IsSizeSDistribution n s D → D ∈ sizeSDists := fun D hD =>
            hfin_D.mem_toFinset.mpr hD
          have hcard_D : sizeSDists.card ≤ (8 * (s + n + 2)) ^ (4 * s + n + 1) := by
            have hnc := (card_sizeSDistributions_le n s).2
            rw [Set.ncard_eq_toFinset_card _ hfin_D] at hnc
            have hB : 3 * s + n + 1 ≤ 3 * (s + n + 2) := by omega
            have h5B : 5 * (3 * s + n + 1) ^ 2 ≤ (8 * (s + n + 2)) ^ 2 := by nlinarith
            have h1 : s + 1 ≤ 8 * (s + n + 2) := by omega
            have h2 : 3 * s + n + 1 ≤ 8 * (s + n + 2) := by omega
            calc sizeSDists.card
                ≤ (s + 1) * (5 * (3 * s + n + 1) ^ 2) ^ s * (3 * s + n + 1) ^ n := hnc
              _ ≤ (8 * (s + n + 2)) ^ 1 * ((8 * (s + n + 2)) ^ 2) ^ s *
                    (8 * (s + n + 2)) ^ n :=
                  Nat.mul_le_mul (Nat.mul_le_mul (by simpa using h1)
                    (Nat.pow_le_pow_left h5B s)) (Nat.pow_le_pow_left h2 n)
              _ = (8 * (s + n + 2)) ^ (2 * s + n + 1) := by
                  rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
              _ ≤ (8 * (s + n + 2)) ^ (4 * s + n + 1) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
          have hsub_union : {ω | 4 * δ ≤ epsGrid i ∧ ∃ D, IsSizeSDistribution n s D ∧
              EpsKHit D (setOfIndicator ω) (epsGrid i) (kGrid s i)} ⊆
              ⋃ D ∈ sizeSDists, {ω | EpsKHit D (setOfIndicator ω) (epsGrid i) (kGrid s i)} := by
            intro ω ⟨_, D, hD, hhit⟩
            exact Set.mem_biUnion (hmem_D D hD) hhit
          have hub := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub_union).trans
            (outerMeasure_biUnion_finset_le_ev μ sizeSDists _)
          have heach : ∀ D ∈ sizeSDists,
              (μ.toOuterMeasure {ω | EpsKHit D (setOfIndicator ω) (epsGrid i) (kGrid s i)}).toReal ≤
              Real.exp (-(100 * (s : ℝ) * Real.log ((s : ℝ) + 2))) := fun D _ => by
            refine (claim_evasiveness_for_limited_independence_sharp hδ'_pos hεi_32 hk_ge1 hkε_le_d
              hind hbias D).trans (Real.exp_le_exp.mpr ?_)
            have hk_ge : 700 * (s : ℝ) * Real.log ((s : ℝ) + 2) ≤ (kGrid s i : ℝ) * epsGrid i := by
              have h1 := Nat.le_ceil (700 * (s : ℝ) * Real.log ((s : ℝ) + 2) / epsGrid i)
              exact (div_le_iff₀ hεi_pos).mp h1
            linarith
          have hsum_le : (μ.toOuterMeasure {ω | 4 * δ ≤ epsGrid i ∧ ∃ D, IsSizeSDistribution n s D ∧
              EpsKHit D (setOfIndicator ω) (epsGrid i) (kGrid s i)}).toReal ≤
              ((8 * (s + n + 2) : ℕ) : ℝ) ^ (4 * s + n + 1) *
                Real.exp (-(100 * (s : ℝ) * Real.log ((s : ℝ) + 2))) := by
            refine hub.trans ((Finset.sum_le_sum heach).trans ?_)
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact_mod_cast hcard_D
          refine hsum_le.trans ?_
          -- `(8 * (s + n + 2)) ^ (4*s + n + 1) ≤ exp(30 * s * log(s + 2))`.
          have hbase_le : ((8 * (s + n + 2) : ℕ) : ℝ) ≤ ((s : ℝ) + 2) ^ (5 : ℕ) := by
            have h1 : 8 * (s + n + 2) ≤ 16 * (s + 2) := by omega
            have h2 : 16 * (s + 2) ≤ (s + 2) ^ 5 := by
              have h3 : 3 ≤ s + 2 := by omega
              have h4 : 16 ≤ (s + 2) ^ 4 := by
                have : 3 ^ 4 ≤ (s + 2) ^ 4 := Nat.pow_le_pow_left h3 4
                omega
              calc 16 * (s + 2) ≤ (s + 2) ^ 4 * (s + 2) := Nat.mul_le_mul_right _ h4
                _ = (s + 2) ^ 5 := by ring
            have htot : 8 * (s + n + 2) ≤ (s + 2) ^ 5 := h1.trans h2
            exact_mod_cast htot
          have hexp_le : 4 * s + n + 1 ≤ 6 * s := by omega
          have hpow_le : ((8 * (s + n + 2) : ℕ) : ℝ) ^ (4 * s + n + 1) ≤
              Real.exp (30 * (s : ℝ) * Real.log ((s : ℝ) + 2)) := by
            have h1 : ((8 * (s + n + 2) : ℕ) : ℝ) ^ (4 * s + n + 1) ≤
                (((s : ℝ) + 2) ^ (5 : ℕ)) ^ (6 * s) := by
              calc ((8 * (s + n + 2) : ℕ) : ℝ) ^ (4 * s + n + 1)
                  ≤ (((s : ℝ) + 2) ^ (5 : ℕ)) ^ (4 * s + n + 1) :=
                    pow_le_pow_left₀ (by positivity) hbase_le _
                _ ≤ (((s : ℝ) + 2) ^ (5 : ℕ)) ^ (6 * s) :=
                    pow_le_pow_right₀ (by
                      have : (1 : ℝ) ≤ (s : ℝ) + 2 := by
                        have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith
                      exact one_le_pow₀ this) hexp_le
            refine h1.trans ?_
            rw [← pow_mul, ← Real.exp_log (by positivity : (0 : ℝ) < ((s : ℝ) + 2) ^ (5 * (6 * s))),
              Real.log_pow]
            refine Real.exp_le_exp.mpr ?_
            push_cast; ring_nf; exact le_rfl
          calc ((8 * (s + n + 2) : ℕ) : ℝ) ^ (4 * s + n + 1) *
                Real.exp (-(100 * (s : ℝ) * Real.log ((s : ℝ) + 2)))
              ≤ Real.exp (30 * (s : ℝ) * Real.log ((s : ℝ) + 2)) *
                Real.exp (-(100 * (s : ℝ) * Real.log ((s : ℝ) + 2))) :=
                mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
            _ = Real.exp (-(70 * (s : ℝ) * Real.log ((s : ℝ) + 2))) := by
                rw [← Real.exp_add]; congr 1; ring
        · have hempty : {ω | 4 * δ ≤ epsGrid i ∧ ∃ D, IsSizeSDistribution n s D ∧
              EpsKHit D (setOfIndicator ω) (epsGrid i) (kGrid s i)} = ∅ := by
            ext ω; simp [hεi]
          rw [hempty]; simp [(Real.exp_pos _).le]
      -- Sum `exp(-70 * s * log(s + 2))` over `s ∈ [n, t]` and `i : Option (Fin (n + 1))`.
      have hsub_bh : badHit ⊆ ⋃ s ∈ Finset.Icc n t, ⋃ i ∈ (Finset.univ : Finset (Option (Fin (n +
        1)))),
          {ω | 4 * δ ≤ epsGrid i ∧ ∃ D, IsSizeSDistribution n s D ∧
            EpsKHit D (setOfIndicator ω) (epsGrid i) (kGrid s i)} := by
        rintro ω ⟨s, hs, i, hεi, D, hD, hhit⟩
        exact Set.mem_biUnion hs (Set.mem_biUnion (Finset.mem_univ i) ⟨hεi, D, hD, hhit⟩)
      have hub1 := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub_bh).trans
        (outerMeasure_biUnion_finset_le_ev μ (Finset.Icc n t) _)
      have hub2 : (μ.toOuterMeasure badHit).toReal ≤
          ∑ s ∈ Finset.Icc n t, ((n + 2 : ℕ) : ℝ) * Real.exp (-(70 * (s : ℝ) * Real.log ((s : ℝ) +
            2))) := by
        refine hub1.trans (Finset.sum_le_sum fun s hs => ?_)
        refine (outerMeasure_biUnion_finset_le_ev μ Finset.univ _).trans ?_
        refine (Finset.sum_le_sum fun i _ => hbound_si s hs i).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      -- Bound `∑_{s=n}^t (n+2) * exp(-70 s log(s+2)) < 1/5` via `exp(-40 s) ≤ (1/2)^s` and `n+2 ≤
      -- 2^n * 3`.
      have hterm_le : ∀ s ∈ Finset.Icc n t,
          ((n + 2 : ℕ) : ℝ) * Real.exp (-(70 * (s : ℝ) * Real.log ((s : ℝ) + 2))) ≤
          (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ s := by
        intro s hs
        have hns : n ≤ s := (Finset.mem_Icc.mp hs).1
        have hs1 : 1 ≤ s := hn.trans hns
        have hLs_ge : (2 / 3 : ℝ) ≤ Real.log ((s : ℝ) + 2) := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)
          rw [Real.log_inv] at h
          have hs_r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
          exact (by linarith : (2 / 3 : ℝ) ≤ Real.log 3).trans
            (Real.log_le_log (by norm_num) (by linarith))
        have h40 : 40 * (s : ℝ) ≤ 70 * (s : ℝ) * Real.log ((s : ℝ) + 2) := by
          have hs_r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
          nlinarith
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ Real.exp (3 * (s : ℝ)) := by
          have : (n + 2 : ℝ) ≤ 3 * (s : ℝ) := by
            have : n + 2 ≤ 3 * s := by omega
            exact_mod_cast this
          have := Real.add_one_le_exp (3 * (s : ℝ))
          push_cast; linarith
        have h16_le : (16 : ℝ) ≤ Real.exp (3 * (s : ℝ)) := by
          have hs_r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
          have h3 : (3 : ℝ) ≤ 3 * (s : ℝ) := by linarith
          have he3 : (16 : ℝ) ≤ Real.exp 3 := by
            have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by
              have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
              norm_num [Finset.sum_range_succ, Nat.factorial] at h
              linarith
            calc (16 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
              _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
              _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          exact he3.trans (Real.exp_le_exp.mpr h3)
        have h2s_le : (2 : ℝ) ^ s ≤ Real.exp (s : ℝ) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ s), Real.log_pow]
          exact Real.exp_le_exp.mpr (by nlinarith)
        rw [one_div_pow, div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
        calc ((n + 2 : ℕ) : ℝ) * Real.exp (-(70 * (s : ℝ) * Real.log ((s : ℝ) + 2))) *
              (16 * (2 : ℝ) ^ s)
            = ((n + 2 : ℕ) : ℝ) * 16 * (2 : ℝ) ^ s *
              Real.exp (-(70 * (s : ℝ) * Real.log ((s : ℝ) + 2))) := by ring
          _ ≤ Real.exp (3 * (s : ℝ)) * Real.exp (3 * (s : ℝ)) * Real.exp (s : ℝ) *
              Real.exp (-(40 * (s : ℝ))) := by gcongr
          _ = Real.exp (-(33 * (s : ℝ))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by
              have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith)
          _ = 1 := Real.exp_zero
      have hgeom : ∑ s ∈ Finset.Icc n t, (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ s < 1 / 5 := by
        rw [← Finset.mul_sum]
        have hsub_range : Finset.Icc n t ⊆ Finset.range (t + 1) := fun s hs =>
          Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hs).2; omega)
        have hsum_range : ∑ s ∈ Finset.Icc n t, (1 / 2 : ℝ) ^ s ≤ 2 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_range
            (fun _ _ _ => by positivity)).trans ?_
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (t + 1) := by positivity
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
          linarith
        linarith
      exact hub2.trans_lt ((Finset.sum_le_sum hterm_le).trans_lt hgeom)
    -- Union bound `Pr[badDense ∪ badHit] < 1`, hence there exists a good `ω ∈ μ.support`.
    have hgood_exists : ∃ ω ∈ μ.support, ω ∉ badDense ∧ ω ∉ badHit := by
      by_contra hall
      push Not at hall
      have hsub_all : μ.support ⊆ badDense ∪ badHit := fun ω hω => by
        by_cases hd : ω ∈ badDense
        · exact Or.inl hd
        · exact Or.inr (hall ω hω hd)
      have hone : (1 : ℝ) ≤ (μ.toOuterMeasure (badDense ∪ badHit)).toReal := by
        have hsupp : (μ.toOuterMeasure μ.support).toReal = 1 := by
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          have : ∑ ω, (if ω ∈ μ.support then (μ ω).toReal else 0) = ∑ ω, (μ ω).toReal :=
            Finset.sum_congr rfl fun ω _ => by
              by_cases h : ω ∈ μ.support
              · rw [ite_eq_left h]
              · rw [ite_eq_right h, (PMF.mem_support_iff _ _).not.mp h |> not_not.mp]; simp
          rw [this, Cslib.Probability.PMF.sum_toReal]
        rw [← hsupp]
        exact Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub_all
      have hunion : (μ.toOuterMeasure (badDense ∪ badHit)).toReal ≤
          (μ.toOuterMeasure badDense).toReal + (μ.toOuterMeasure badHit).toReal := by
        have h1 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) badDense badHit
        have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
           Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) h1
        rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at h2
      linarith
    obtain ⟨ω, hω_supp, hω_dense, hω_hit⟩ := hgood_exists
    refine ⟨setOfIndicator ω, ?_, ?_, ?_⟩
    · -- `IsDeltaDense δ (setOfIndicator ω)`.
      rw [isDeltaDense_iff]
      have hgt : δ' * (2 : ℝ) ^ n / 2 < ((setOfIndicator ω).card : ℝ) := by
        simpa [badDense] using hω_dense
      linarith [mul_le_mul_of_nonneg_right hδ'_lo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
    · -- Circuit complexity bound.
      have heq : (fun x : BitString n => decide (x ∈ setOfIndicator ω)) = ω := by
        funext x; simp [mem_setOfIndicator]
      rw [heq]
      have hc := hcirc ω hω_supp
      have hle : ((C_prg : ℝ) * (702 : ℕ)) ≤ ((702 * C_prg + 4 : ℕ) : ℝ) := by
        push_cast; linarith
      refine hc.trans ?_
      have hnn : (0 : ℝ) ≤ (t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by positivity
      nlinarith
    · -- Evasiveness for all `n ≤ s ≤ t` and `ε ≥ 4 * δ` via discretization onto `epsGrid`.
      intro s hns hst ε hε D hDs
      by_cases hε_gt1 : 1 < ε
      · exact epsKMiss_of_one_lt D (setOfIndicator ω) hε_gt1 _
      · push Not at hε_gt1
        -- Pick grid element `i : Option (Fin (n + 1))` with `4 * δ ≤ epsGrid i ≤ ε ≤ 2 * epsGrid
        -- i`.
        have hgrid : ∃ i : Option (Fin (n + 1)),
            4 * δ ≤ epsGrid i ∧ epsGrid i ≤ ε ∧ ε ≤ 2 * epsGrid i := by
          by_cases hlow : ε < 8 * δ
          · exact ⟨none, le_rfl, hε, by dsimp only [epsGrid]; linarith⟩
          · push Not at hlow
            have hε_pos : 0 < ε := by linarith
            -- Choose largest `j ≤ n` such that `ε ≤ 2^{-j}`? Rather, smallest `j` with `2^{-j} ≤
            -- ε`.
            let j : ℕ := Nat.clog 2 ⌈ε⁻¹⌉₊
            have hε_inv_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_gt1
            have h2j_ge : ε⁻¹ ≤ (2 : ℝ) ^ j :=
              (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two ⌈ε⁻¹⌉₊)
            have hj_le_n : j ≤ n := by
              have hinv_le : ε⁻¹ ≤ (2 : ℝ) ^ n := by
                have h2n_eq : (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ) ^ n)⁻¹ := by
                  rw [zpow_neg, zpow_natCast]
                have h1 : ((2 : ℝ) ^ n)⁻¹ ≤ ε := by linarith
                exact (inv_le_comm₀ hε_pos (by positivity)).mpr h1
              have hceil_le : ⌈ε⁻¹⌉₊ ≤ 2 ^ n := Nat.ceil_le.mpr (by exact_mod_cast hinv_le)
              exact (Nat.clog_le_iff_le_pow one_lt_two).mpr hceil_le
            have h2j_lt : (2 : ℝ) ^ j < 2 * ε⁻¹ := by
              by_cases hc1 : ⌈ε⁻¹⌉₊ ≤ 1
              · have hj0 : j = 0 := by
                  dsimp only [j]
                  have : ⌈ε⁻¹⌉₊ = 1 := le_antisymm hc1 (Nat.ceil_pos.mpr (by positivity))
                  rw [this]; simp
                rw [hj0, pow_zero]; linarith
              · push Not at hc1
                have hj1 : 1 ≤ j := by
                  by_contra h0; have hj0 : j = 0 := by omega
                  have := Nat.le_pow_clog one_lt_two ⌈ε⁻¹⌉₊
                  rw [show Nat.clog 2 ⌈ε⁻¹⌉₊ = 0 from hj0, pow_zero] at this; omega
                have hpred : 2 ^ (j - 1) < ⌈ε⁻¹⌉₊ := by
                  by_contra hge; push Not at hge
                  have : j ≤ j - 1 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hge
                  omega
                have hpred_r : (2 : ℝ) ^ (j - 1) < ε⁻¹ := by
                  have hle : 2 ^ (j - 1) ≤ ⌈ε⁻¹⌉₊ - 1 := by omega
                  have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ε⁻¹)
                  have hle_r : ((2 ^ (j - 1) : ℕ) : ℝ) ≤ ((⌈ε⁻¹⌉₊ - 1 : ℕ) : ℝ) := by
                    exact_mod_cast hle
                  rw [Nat.cast_sub (by omega : 1 ≤ ⌈ε⁻¹⌉₊), Nat.cast_one, Nat.cast_pow,
                    Nat.cast_ofNat] at hle_r
                  linarith
                rw [show j = (j - 1) + 1 by omega, pow_succ]; linarith
            refine ⟨some ⟨j, by omega⟩, ?_, ?_, ?_⟩
            · dsimp only [epsGrid]
              rw [zpow_neg, zpow_natCast]
              have h1 : (2 * ε⁻¹)⁻¹ < ((2 : ℝ) ^ j)⁻¹ :=
                inv_strictAnti₀ (by positivity) h2j_lt
              have h2 : (2 * ε⁻¹)⁻¹ = ε / 2 := by field_simp [hε_pos.ne']
              linarith
            · dsimp only [epsGrid]
              rw [zpow_neg, zpow_natCast]
              exact (inv_le_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) hε_pos).mpr h2j_ge
            · dsimp only [epsGrid]
              rw [zpow_neg, zpow_natCast]
              have h1 : (2 * ε⁻¹)⁻¹ < ((2 : ℝ) ^ j)⁻¹ :=
                inv_strictAnti₀ (by positivity) h2j_lt
              have h2 : (2 * ε⁻¹)⁻¹ = ε / 2 := by field_simp [hε_pos.ne']
              linarith
        obtain ⟨i, h4δ_i, hi_le, hε_le_2i⟩ := hgrid
        have hnot_hit : ¬ EpsKHit D (setOfIndicator ω) (epsGrid i) (kGrid s i) := fun hhit =>
          hω_hit ⟨s, Finset.mem_Icc.mpr ⟨hns, hst⟩, i, h4δ_i, D, hDs, hhit⟩
        have hk_le : kGrid s i ≤ ⌈1400 * (s : ℝ) * Real.log ((s : ℝ) + 2) / ε⌉₊ := by
          refine Nat.ceil_mono ?_
          have hε_pos : 0 < ε := by linarith
          have hi_pos : 0 < epsGrid i := by linarith
          rw [div_le_div_iff₀ hi_pos hε_pos]
          have h12 : (1 : ℝ) ≤ (s : ℝ) + 2 := by
            have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith
          nlinarith [mul_nonneg (Nat.cast_nonneg s) (Real.log_nonneg h12)]
        by_contra hmiss
        rw [← epsKHit_iff_not_epsKMiss] at hmiss
        exact hnot_hit fun Hstar hHstar => hi_le.trans (hmiss Hstar (hHstar.trans hk_le))
  · -- Degenerate regime `1/4 < δ ≤ 1`: take `H = Finset.univ` (`4 * δ > 1`, so evasiveness is
    -- vacuous).
    push Not at hδ_small
    refine ⟨Finset.univ, ?_, ?_, ?_⟩
    · rw [isDeltaDense_iff, Finset.card_univ]
      have hcard : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
    · have heq : (fun x : BitString n => decide (x ∈ (Finset.univ : Finset (BitString n)))) =
          fun _ => true := by funext x; simp
      rw [heq]
      have h1 : complexity Boolean.interpretation (single fun _ : BitString n => true) ≤ 1 :=
        (Synthesis.const true).complexity_le
      have h1_r : (complexity Boolean.interpretation (single fun _ : BitString n => true) : ℝ) ≤
        1 :=
        by exact_mod_cast h1
      have h1_le_sq : (1 : ℝ) ≤ (Real.log ((t : ℝ) + 2)) ^ 2 := by nlinarith only [hLt_ge]
      have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      have htn : (1 : ℝ) ≤ (t : ℝ) * (n : ℝ) := by nlinarith only [hn_r, ht_r]
      have htnL : (1 : ℝ) ≤ (t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by
        nlinarith only [htn, h1_le_sq]
      have hC_ge4 : (4 : ℝ) ≤ ((702 * C_prg + 4 : ℕ) : ℝ) := by push_cast; linarith
      have hCtnL : (4 : ℝ) ≤ ((702 * C_prg + 4 : ℕ) : ℝ) *
          ((t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2) := by
        nlinarith only [hC_ge4, htnL]
      have hassoc : ((702 * C_prg + 4 : ℕ) : ℝ) *
          ((t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2) =
          ((702 * C_prg + 4 : ℕ) : ℝ) * (t : ℝ) * (n : ℝ) * (Real.log ((t : ℝ) + 2)) ^ 2 := by ring
      linarith only [h1_r, hCtnL, hassoc]
    · intro s _ _ ε hε D _
      exact epsKMiss_of_one_lt D Finset.univ (by linarith) _

/-! ### Claim `claim:H is large` (`SPAC-v-SPAC.tex:216-240`) -/

/-- **Claim `claim:H is large`** (`SPAC-v-SPAC.tex:216-240`): if `x_1, …, x_m` in `{0, 1}^n` are
`d`-wise independent (`d ≥ 2`) and marginally uniform with `m^2 ≤ 2^n` (which holds whenever
`m ≤ 2^{n/2 - 1}`), then all `m` elements are pairwise distinct (`|(univ.image f)| = m`) with
probability at least `1/2`. -/
theorem claim_H_is_large {n m d : ℕ} {μ : PMF (Fin m → BitString n)}
    (hd : 2 ≤ d) (hm : m * m ≤ 2 ^ n)
    (hind : IsDWiseIndependent d μ) (hunif : IsMarginallyUniform μ) :
    (1 / 2 : ℝ) ≤ (μ.toOuterMeasure {f | (Finset.univ.image f).card = m}).toReal := by
  classical
  -- Complement event: `|(univ.image f)| < m` implies `∃ i < j, f i = f j`.
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2
  have hcard_pairs : pairs.card * 2 ≤ m * m := by
    have hdisj : Disjoint pairs (Finset.univ.filter fun p : Fin m × Fin m => p.2 < p.1) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hsym : (Finset.univ.filter fun p : Fin m × Fin m => p.2 < p.1).card = pairs.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    have hle : pairs.card + (Finset.univ.filter fun p : Fin m × Fin m => p.2 < p.1).card ≤
        (Finset.univ : Finset (Fin m × Fin m)).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    rw [hsym, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hle
    omega
  have hsub_compl : {f : Fin m → BitString n | (Finset.univ.image f).card = m}ᶜ ⊆
      ⋃ p ∈ pairs, {f : Fin m → BitString n | f p.1 = f p.2} := by
    intro f hf
    have hne : (Finset.univ.image f).card ≠ m := hf
    have hnot_inj : ¬ Function.Injective f := fun hinj =>
      hne (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, heq, hneq⟩ := hnot_inj
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · exact Set.mem_biUnion (x := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) heq
    · exact Set.mem_biUnion (x := (j, i)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) heq.symm
  have hpair_prob : ∀ p ∈ pairs,
      (μ.toOuterMeasure {f | f p.1 = f p.2}).toReal = ((2 : ℝ) ^ n)⁻¹ := by
    intro ⟨i, j⟩ hp
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hp).2
    have h2 := hind {i, j} (by rw [Finset.card_pair hij]; exact hd)
    have heq_prob : (μ.toOuterMeasure {f | f i = f j}).toReal =
        ∑ v : ({i, j} : Finset (Fin m)) → BitString n,
          ((μ.map ({i, j} : Finset (Fin m)).restrict) v).toReal *
            if v ⟨i, by simp⟩ = v ⟨j, by simp⟩ then (1 : ℝ) else 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hmap := sum_map_mul_ev μ ({i, j} : Finset (Fin m)).restrict
        (fun v => if v ⟨i, by simp⟩ = v ⟨j, by simp⟩ then (1 : ℝ) else 0)
      rw [hmap]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h : f i = f j
      · simp [Set.mem_ofPred_eq, h]
      · simp [Set.mem_ofPred_eq, h]
    rw [heq_prob, h2]
    have hpi_val (v : ({i, j} : Finset (Fin m)) → BitString n) :
        ((Cslib.Probability.PMF.pi fun k : ({i, j} : Finset (Fin m)) =>
          μ.map fun f => f k.1) v).toReal = (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      have huniv : (Finset.univ : Finset ({i, j} : Finset (Fin m))) =
          {⟨i, by simp⟩, ⟨j, by simp⟩} := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        exact Finset.mem_insert.mp hk |>.imp id Finset.mem_singleton.mp
      rw [huniv, Finset.prod_pair (fun h => hij (congrArg Subtype.val h)), hunif i, hunif j]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, sq]
    simp_rw [hpi_val, ← Finset.mul_sum]
    have hcount : ∑ v : ({i, j} : Finset (Fin m)) → BitString n,
        (if v ⟨i, by simp⟩ = v ⟨j, by simp⟩ then (1 : ℝ) else 0) = (2 : ℝ) ^ n := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_eq : (Finset.univ.filter fun v : ({i, j} : Finset (Fin m)) → BitString n =>
          v ⟨i, by simp⟩ = v ⟨j, by simp⟩).card = Fintype.card (BitString n) := by
        refine Finset.card_bij (fun v _ => v ⟨i, by simp⟩) (fun _ _ => Finset.mem_univ _)
          (fun v₁ hv₁ v₂ hv₂ heq => funext fun ⟨k, hk⟩ => by
            rcases Finset.mem_insert.mp hk with rfl | hk2
            · exact heq
            · obtain rfl := Finset.mem_singleton.mp hk2
              rw [← (Finset.mem_filter.mp hv₁).2, ← (Finset.mem_filter.mp hv₂).2, heq])
          (fun x _ => ⟨fun _ => x, by simp, rfl⟩)
      rw [hcard_eq]
      simp [BitString]
    rw [hcount, sq, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have hcompl_le : (μ.toOuterMeasure {f | (Finset.univ.image f).card = m}ᶜ).toReal ≤ 1 / 2 := by
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub_compl).trans ?_
    refine (outerMeasure_biUnion_finset_le_ev μ pairs _).trans ?_
    rw [Finset.sum_congr rfl hpair_prob, Finset.sum_const, nsmul_eq_mul]
    have h2 : (pairs.card : ℝ) * 2 ≤ (2 : ℝ) ^ n := by
      have : pairs.card * 2 ≤ 2 ^ n := hcard_pairs.trans hm
      exact_mod_cast this
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith
  have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
    {f | (Finset.univ.image f).card = m}
  linarith

/-! ### Counterexample and Sharp Repair for `claim:samplable H is evasive` -/

/-- **Case-1 counterexample to un-repaired `claim:samplable H is evasive`**
(`SPAC-v-SPAC.tex:242-250`): the source claim omitted the deviation factor `γ` in the independence
condition `k ≤ min{d * 2^n / (2 m), 2^n / 2}`. At `n = 20`, `m = 1024`, `d = 2`, `ε = 1/2`,
`k = 512`, all hypotheses of the source claim hold, yet there exist a `2`-wise independent
marginally uniform tuple distribution `μ` and a distribution `D` whose hitting probability exceeds
`exp(-k * ε / 6)`. -/
theorem counterexample_samplable_H_evasive :
    ∃ (n m d k : ℕ) (ε : ℝ) (μ : PMF (Fin m → BitString n)) (D : PMF (BitString n)),
      2 * (m : ℝ) / (2 : ℝ) ^ n ≤ ε ∧
      (k : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ n / (2 * (m : ℝ)) ∧
      (k : ℝ) ≤ (2 : ℝ) ^ n / 2 ∧
      IsDWiseIndependent d μ ∧ IsMarginallyUniform μ ∧
      Real.exp (-((k : ℝ) * ε / 6)) <
        (μ.toOuterMeasure {f | EpsKHit D (Finset.univ.image f) ε k}).toReal := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 10
  have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 1024 := by
    rw [← Nat.card_eq_fintype_card]; simpa using GaloisField.card 2 10 (by decide)
  let eIdx : Fin 1024 ≃ F :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardF])
  let eOut : F × F ≃ BitString 20 :=
    Fintype.equivOfCardEq (by simp [BitString, Fintype.card_prod, hcardF])
  -- Independent pair of `2`-wise independent affine maps over `F = GF(2^{10})`.
  let hash (seed : (Fin 2 → F) × (Fin 2 → F)) (i : Fin 1024) : BitString 20 :=
    eOut (polynomialHash seed.1 (eIdx i), polynomialHash seed.2 (eIdx i))
  have hhash2 : IsKWiseIndependentHash 2 hash := by
    let g : ((Fin 2 → F) × (Fin 2 → F)) →+ (Fin 1024 → F × F) :=
      { toFun := fun seed i => (polynomialHash seed.1 (eIdx i), polynomialHash seed.2 (eIdx i))
        map_zero' := by funext i; simp [polynomialHash]
        map_add' := fun s₁ s₂ => by
          funext i; exact Prod.ext (congrFun (polynomialHash_add s₁.1 s₂.1) _)
            (congrFun (polynomialHash_add s₁.2 s₂.2) _) }
    have hsurj : ∀ T : Finset (Fin 1024), T.card ≤ 2 →
        Function.Surjective fun seed => T.restrict (g seed) := by
      intro T hT y
      have h1 := isKWiseIndependentHash_polynomialHash (F := F) 2
      have hT' : (T.image eIdx).card ≤ 2 := Finset.card_image_le.trans hT
      -- Directly solve for degree-`< 2` polynomials on `T.image eIdx` using `dens > 0`.
      have hex (proj : (T → F × F) → T → F) :
          ∃ c : Fin 2 → F, ∀ i : T, polynomialHash c (eIdx i.1) = proj y i := by
        have hcomp := h1.comp eIdx.injective
        have hdens := hcomp.dens_filter_restrict_eq hT (proj y)
        have hne : (Finset.univ.filter fun c : Fin 2 → F =>
            T.restrict (fun i => polynomialHash c (eIdx i)) = proj y).Nonempty := by
          rw [← Finset.dens_ne_zero, hdens]
          simp [hcardF]
        obtain ⟨c, hc⟩ := hne
        exact ⟨c, fun i => congrFun (Finset.mem_filter.mp hc).2 i⟩
      obtain ⟨c₁, hc₁⟩ := hex (fun z i => (z i).1)
      obtain ⟨c₂, hc₂⟩ := hex (fun z i => (z i).2)
      exact ⟨(c₁, c₂), funext fun i => Prod.ext (hc₁ i) (hc₂ i)⟩
    exact (isKWiseIndependentHash_of_surjective g hsurj).map_equiv eOut
  let μ : PMF (Fin 1024 → BitString 20) :=
    (PMF.uniformOfFintype ((Fin 2 → F) × (Fin 2 → F))).map hash
  obtain ⟨hind2, hunif⟩ := isDWiseIndependent_of_isKWiseIndependentHash (by decide : 1 ≤ 2) hhash2
  -- Let `S = {eOut (x, 0) | x : F}` (`|S| = 1024`) and `D = Unif(S)`.
  let S : Finset (BitString 20) := Finset.univ.image fun x : F => eOut (x, 0)
  have hScard : S.card = 1024 := by
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => congrArg Prod.fst (eOut.injective h)),
      Finset.card_univ, hcardF]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let D : PMF (BitString 20) := PMF.uniformOfFinset S hSne
  refine ⟨20, 1024, 2, 512, 1 / 2, μ, D, by norm_num, by norm_num, by norm_num, hind2, hunif, ?_⟩
  -- Every seed `(c₁, 0)` with `c₁ 1 ≠ 0` maps `Fin 1024` bijectively onto `S`, so `D` `(1/2,
  -- 512)`-hits it!
  let goodSeeds : Finset ((Fin 2 → F) × (Fin 2 → F)) :=
    Finset.univ.filter fun s => s.1 1 ≠ 0 ∧ s.2 = 0
  have hgood_hit : ∀ s ∈ goodSeeds, EpsKHit D (Finset.univ.image (hash s)) (1 / 2) 512 := by
    intro s hs Hstar hHstar
    obtain ⟨hc1, hc2⟩ := (Finset.mem_filter.mp hs).2
    have hS_sub : S ⊆ Finset.univ.image (hash s) := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      let u : F := (s.1 1)⁻¹ * (x - s.1 0)
      refine Finset.mem_image.mpr ⟨eIdx.symm u, Finset.mem_univ _, ?_⟩
      simp only [hash, Equiv.apply_symm_apply, hc2]
      congr 1
      refine Prod.ext ?_ (by simp [polynomialHash])
      simp only [polynomialHash, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one,
        pow_one, u]
      have hmul : s.1 1 * ((s.1 1)⁻¹ * (x - s.1 0)) = x - s.1 0 := by
        rw [← mul_assoc, mul_inv_cancel₀ hc1, one_mul]
      rw [hmul]; ring
    have hprob_ge : probOfSet D (S \ Hstar) ≤ probOfSet D (Finset.univ.image (hash s) \ Hstar) :=
      probOfSet_mono D (Finset.sdiff_subset_sdiff hS_sub Finset.Subset.rfl)
    refine le_trans ?_ hprob_ge
    have hcard_ge : 512 ≤ (S \ Hstar).card := by
      have := Finset.le_card_sdiff Hstar S; omega
    have hprob_S : probOfSet D (S \ Hstar) = ((S \ Hstar).card : ℝ) / 1024 := by
      rw [probOfSet_eq_sum]
      have hcongr : ∑ x ∈ S \ Hstar, (D x).toReal = ∑ _x ∈ S \ Hstar, (1024 : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun x hx => by
          simp [D, PMF.uniformOfFinset_apply, (Finset.mem_sdiff.mp hx).1, hScard]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hprob_S, le_div_iff₀ (by norm_num)]
    have : (512 : ℝ) ≤ ((S \ Hstar).card : ℝ) := by exact_mod_cast hcard_ge
    linarith
  have hcard_good : goodSeeds.card = 1023 * 1024 := by
    have hbij : goodSeeds.card = (Finset.univ.erase (0 : F)).card * Fintype.card F := by
      rw [← Finset.card_univ, ← Finset.card_product]
      refine Finset.card_bij
        (fun s _ => (s.1 1, s.1 0))
        (fun s hs => Finset.mem_product.mpr ⟨Finset.mem_erase.mpr
          ⟨(Finset.mem_filter.mp hs).2.1, Finset.mem_univ _⟩, Finset.mem_univ _⟩)
        (fun s₁ hs₁ s₂ hs₂ heq => Prod.ext (funext fun i => by
          fin_cases i
          · exact congrArg Prod.snd heq
          · exact congrArg Prod.fst heq) ((Finset.mem_filter.mp hs₁).2.2.trans
            (Finset.mem_filter.mp hs₂).2.2.symm))
        (fun p hp => ⟨(fun i => if i = 0 then p.2 else p.1, 0),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1, rfl⟩,
          rfl⟩)
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardF]
  have hprob_ge : (1023 : ℝ) / (1024 : ℝ) ^ 3 ≤
      (μ.toOuterMeasure {f | EpsKHit D (Finset.univ.image f) (1 / 2) 512}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hmap := sum_map_mul_ev
      (PMF.uniformOfFintype ((Fin 2 → F) × (Fin 2 → F))) hash
      (fun f => if EpsKHit D (Finset.univ.image f) (1 / 2) 512 then (1 : ℝ) else 0)
    have hlhs : ∑ f,
      (if f ∈ {f | EpsKHit D (Finset.univ.image f) (1 / 2) 512} then (μ f).toReal else 0) =
        ∑ s : (Fin 2 → F) × (Fin 2 → F),
          ((PMF.uniformOfFintype ((Fin 2 → F) × (Fin 2 → F))) s).toReal *
            if EpsKHit D (Finset.univ.image (hash s)) (1 / 2) 512 then (1 : ℝ) else 0 := by
      rw [← hmap]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h : EpsKHit D (Finset.univ.image f) (1 / 2) 512
      · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, mul_one]; rfl
      · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, mul_zero]
    rw [hlhs]
    have hsub_sum : ∑ s ∈ goodSeeds, ((PMF.uniformOfFintype ((Fin 2 → F) × (Fin 2 → F))) s).toReal ≤
        ∑ s : (Fin 2 → F) × (Fin 2 → F),
          ((PMF.uniformOfFintype ((Fin 2 → F) × (Fin 2 → F))) s).toReal *
            if EpsKHit D (Finset.univ.image (hash s)) (1 / 2) 512 then (1 : ℝ) else 0 := by
      refine (Finset.sum_le_sum fun s hs => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun s =>
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      rw [ite_eq_left (hgood_hit s hs), mul_one]
    refine le_trans ?_ hsub_sum
    have hcard_tot : Fintype.card ((Fin 2 → F) × (Fin 2 → F)) = 1024 ^ 4 := by
      simp [Fintype.card_prod, hcardF]
    simp only [PMF.uniformOfFintype_apply, hcard_tot, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, hcard_good, nsmul_eq_mul]
    push_cast; field_simp; ring_nf; exact le_rfl
  have hexp_lt : Real.exp (-((512 : ℝ) * (1 / 2) / 6)) < (1023 : ℝ) / (1024 : ℝ) ^ 3 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hstep1 : (2 : ℝ) ^ (-21 : ℤ) < (1023 : ℝ) / (1024 : ℝ) ^ 3 := by norm_num
    have hstep2 : Real.exp (-((512 : ℝ) * (1 / 2) / 6)) < (2 : ℝ) ^ (-21 : ℤ) := by
      rw [zpow_neg, show (21 : ℤ) = (21 : ℕ) from rfl, zpow_natCast,
        ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (21 : ℕ)), ← Real.exp_neg, Real.log_pow]
      refine Real.exp_lt_exp.mpr ?_
      push_cast; linarith
    exact hstep2.trans hstep1
  exact hexp_lt.trans_le hprob_ge

/-- **Sharp repaired `claim:samplable H is evasive`** (`SPAC-v-SPAC.tex:242-250`): for `d`-wise
independent marginally uniform `x_1, …, x_m ∈ {0, 1}^n`, any distribution `D`, `k ≥ 1`, and
`ε ≥ 2 * m / 2^n` with `k * ε ≤ d`, `Pr[D (ε, k)-hits {x_1, …, x_m}] ≤ exp(-k * ε / 6)`. -/
theorem claim_samplable_H_is_evasive {n d k : ℕ} {ι : Type*} [Fintype ι]
    {ε : ℝ} {μ : PMF (ι → BitString n)} (hε_pos : 0 < ε)
    (hε : 2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ n ≤ ε) (hk : 1 ≤ k)
    (hd_ge : (k : ℝ) * ε ≤ (d : ℝ)) (hind : IsDWiseIndependent d μ) (hunif : IsMarginallyUniform μ)
    (D : PMF (BitString n)) :
    (μ.toOuterMeasure {f | EpsKHit D (Finset.univ.image f) ε k}).toReal ≤
      Real.exp (-((k : ℝ) * ε / 6)) := by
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
  let g0 : BitString n → ℝ := fun x => if x ∈ Hstar then 0 else (k : ℝ) * (D x).toReal
  let g : ι → BitString n → ℝ := fun _ x => g0 x
  have hg_Icc : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1 := fun _ x => by
    dsimp only [g, g0]
    split_ifs with hx
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨by positivity, ?_⟩
      have hlt : (D x).toReal < 1 / (k : ℝ) := by simpa [Hstar] using hx
      rw [lt_div_iff₀ hk_pos] at hlt; linarith
  have hsub : {f : ι → BitString n | EpsKHit D (Finset.univ.image f) ε k} ⊆
      {f : ι → BitString n | (k : ℝ) * ε ≤ ∑ i : ι, g i (f i)} := by
    intro f hf
    have hhit := hf Hstar hHstar_card
    have hsum_ge : (k : ℝ) * probOfSet D (Finset.univ.image f \ Hstar) ≤ ∑ i : ι, g i (f i) := by
      rw [probOfSet_eq_sum, Finset.mul_sum]
      calc ∑ x ∈ Finset.univ.image f \ Hstar, (k : ℝ) * (D x).toReal
          = ∑ x ∈ Finset.univ.image f \ Hstar, g0 x :=
            Finset.sum_congr rfl fun x hx => by simp [g0, (Finset.mem_sdiff.mp hx).2]
        _ = ∑ x ∈ Finset.univ.image f, g0 x :=
            Finset.sum_subset Finset.sdiff_subset fun x hx hxs => by
              have hxH : x ∈ Hstar := by
                by_contra hnot
                exact hxs (Finset.mem_sdiff.mpr ⟨hx, hnot⟩)
              simp [g0, hxH]
        _ ≤ ∑ i : ι, g0 (f i) := by
            refine Finset.sum_image_le_of_nonneg fun i _ => ?_
            dsimp only [g0]; split_ifs <;> positivity
    change (k : ℝ) * ε ≤ _
    exact (mul_le_mul_of_nonneg_left hhit hk_pos.le).trans hsum_ge
  set mean := ∑ i : ι, ∑ x : BitString n, ((μ.map fun f => f i) x).toReal * g i x
  have hmean_le : mean ≤ (k : ℝ) * (Fintype.card ι : ℝ) / (2 : ℝ) ^ n := by
    have hinner (i : ι) :
        ∑ x : BitString n, ((μ.map fun f => f i) x).toReal * g i x ≤ (k : ℝ) / (2 : ℝ) ^ n := by
      simp_rw [hunif i, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, ← Finset.mul_sum]
      have hg_sum : ∑ x : BitString n, g i x ≤ (k : ℝ) := by
        calc ∑ x : BitString n, g i x
            ≤ ∑ x : BitString n, (k : ℝ) * (D x).toReal :=
              Finset.sum_le_sum fun x _ => by
                dsimp only [g, g0]; split_ifs <;> [positivity; exact le_rfl]
          _ = (k : ℝ) * ∑ x : BitString n, (D x).toReal := (Finset.mul_sum ..).symm
          _ = (k : ℝ) := by rw [Cslib.Probability.PMF.sum_toReal, mul_one]
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hg_sum (by positivity)
    calc mean ≤ ∑ _i : ι, ((k : ℝ) / (2 : ℝ) ^ n) := Finset.sum_le_sum fun i _ => hinner i
      _ = (Fintype.card ι : ℝ) * ((k : ℝ) / (2 : ℝ) ^ n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (k : ℝ) * (Fintype.card ι : ℝ) / (2 : ℝ) ^ n := by ring
  by_cases hmean_pos : 0 < mean
  · let γ : ℝ := (k : ℝ) * ε / mean - 1
    have hγ_ge1 : 1 ≤ γ := by
      dsimp only [γ]
      have : 2 * mean ≤ (k : ℝ) * ε := by
        have h1 := mul_le_mul_of_nonneg_left hε hk_pos.le
        have h2 : (k : ℝ) * (2 * (Fintype.card ι : ℝ) / (2 : ℝ) ^ n) =
            2 * ((k : ℝ) * (Fintype.card ι : ℝ) / (2 : ℝ) ^ n) := by ring
        linarith
      rw [le_sub_iff_add_le, le_div_iff₀ hmean_pos]; linarith
    have hγ_pos : 0 < γ := by linarith
    have h1γ_mean : (1 + γ) * mean = (k : ℝ) * ε := by
      dsimp only [γ]; field_simp [hmean_pos.ne']; ring
    have hmean_γ : mean * γ ≤ (d : ℝ) := by nlinarith
    have hsss := sss_tail_bound_real_exp_div hind g hg_Icc hγ_pos hmean_pos hmean_γ
    rw [h1γ_mean] at hsss
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub).trans (hsss.trans ?_)
    refine Real.exp_le_exp.mpr ?_
    have h2γ_pos : 0 < 2 + γ := by linarith
    have hkey : (1 + γ) / 6 ≤ γ ^ 2 / (2 + γ) := by
      rw [div_le_div_iff₀ (by norm_num) h2γ_pos]; nlinarith
    have hmul := mul_le_mul_of_nonneg_right hkey hmean_pos.le
    rw [div_mul_eq_mul_div, h1γ_mean, div_mul_eq_mul_div] at hmul
    linarith
  · have hmean_nn : 0 ≤ mean := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hg_Icc i x).1
    have hmean_zero : mean = 0 := le_antisymm (not_lt.mp hmean_pos) hmean_nn
    have hsum_zero : ∀ f : ι → BitString n, ∑ i : ι, g i (f i) = 0 := fun f => by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hg_Icc j x).1).mp
        hmean_zero i (Finset.mem_univ _)
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        mul_nonneg ENNReal.toReal_nonneg (hg_Icc i x).1).mp hi0 (f i) (Finset.mem_univ _)
      have hpos : 0 < ((μ.map fun f => f i) (f i)).toReal := by
        rw [hunif i, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        positivity
      exact (mul_eq_zero.mp hx0).resolve_left hpos.ne'
    have hempty : {f : ι → BitString n | EpsKHit D (Finset.univ.image f) ε k} = ∅ := by
      ext f; simp only [Set.mem_empty_iff_false, iff_false]
      intro hf
      have hge := hsub hf
      change (k : ℝ) * ε ≤ ∑ i : ι, g i (f i) at hge
      rw [hsum_zero f] at hge
      nlinarith
    rw [hempty]; simp [(Real.exp_pos _).le]


end Papers.arxiv_2512_01276
