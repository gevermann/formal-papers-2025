module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Mohit Gurumukhani,
   Noam Ringach, Rocco A. Servedio, "Improved Bounds for Coin Flipping, Leader Election, and
   Random Selection", arXiv:2504.01856, https://arxiv.org/abs/2504.01856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2504_01856.Defs
public import Papers.arxiv_2504_01856.ProtocolLowerBound
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Longer-Message Protocols and Open Problems

This module formalizes Section 4.1 (`sections/protocol_corruption.tex:211-283`) and Section 6
(`sections/open_problems.tex:9-13`) of Chattopadhyay–Gurumukhani–Ringach–Servedio
(`arXiv:2504.01856`): the main lower bound for protocols with message lengths
`r_i ≤ (log₂^(i) ℓ)^(1 - ε)`, its two linear-coalition corollaries, and the simultaneous biasing
open question.

## Main definitions

* `Papers.arxiv_2504_01856.SimultaneousBiasingQuestion`: the simultaneous biasing open problem
  (`conj: simultaneous biasing conjecture`, `sections/open_problems.tex:9-13`).

## Main results

* `Papers.arxiv_2504_01856.protocol_lb_longer_messages`: main lower bound for `k`-round
  protocols with message lengths `r_i ≤ (log₂^(i) ℓ)^(1 - ε)` (`thm: protocol lb longer messages`).
* `Papers.arxiv_2504_01856.protocol_lb_longer_messages_cor_omega`: linear-coalition corollary
  for `k ≤ log*(ℓ) - Δ(ℓ)` with `Δ(ℓ) = ω(1)` (`sections/protocol_corruption.tex:221-226`).
* `Papers.arxiv_2504_01856.protocol_lb_longer_messages_cor_const`: linear-coalition corollary
  for `k ≤ log*(ℓ) - Δ` and `r_i ≤ (log₂^(i) ℓ)^0.999` (`sections/protocol_corruption.tex:229-233`,
  `thm: intro protocol lb longer messages`).
-/

public section

namespace Papers.arxiv_2504_01856

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Protocols with longer messages (`thm: protocol lb longer messages`) -/

/-- Base case (`k = 1`) for `thm: protocol lb longer messages`. -/
private theorem protocol_lb_longer_base {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {γ δ ε : ℝ} {r : Fin 1 → ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10 ^ 6)
    (hL3 : 1 ≤ iterLogReal 3 (ℓ : ℝ))
    (hε : (10 ^ 7 : ℝ) * Real.logb 2 (1 / (γ * δ)) *
      iterLogReal 3 (ℓ : ℝ) / iterLogReal 2 (ℓ : ℝ) ≤ ε)
    (hr : ∀ i : Fin 1, 1 ≤ r i ∧ (r i : ℝ) ≤ iterLogReal (i.1 + 1) (ℓ : ℝ) ^ (1 - ε))
    (π : Protocol 1 ℓ r Bool) (hπ : γ ≤ unbiasedProb π {true}) :
    ∃ B : Finset (Fin ℓ), (#B : ℝ) ≤ δ * (ℓ : ℝ) ∧ CanBiasProtocol π B true (1 - γ) := by
  generalize hr0 : r 0 = r₀
  have hr_const : r = fun _ => r₀ := funext fun i => by fin_cases i; exact hr0
  subst hr_const
  have hr0_ge : 1 ≤ r₀ := (hr 0).1
  have hr0_le : (r₀ : ℝ) ≤ iterLogReal 1 (ℓ : ℝ) ^ (1 - ε) := (hr 0).2
  have hL2 : 2 ≤ iterLogReal 2 (ℓ : ℝ) := two_le_of_one_le_iterLogReal_succ hL3
  have hL1 : 2 ≤ iterLogReal 1 (ℓ : ℝ) := two_le_of_one_le_iterLogReal_succ (by linarith)
  have hL1_eq : iterLogReal 1 (ℓ : ℝ) = Real.logb 2 (ℓ : ℝ) :=
    iterLogReal_succ_of_one_lt (by rw [iterLogReal_zero]; exact_mod_cast (by omega : 1 < ℓ))
  have hL2_eq : iterLogReal 2 (ℓ : ℝ) = Real.logb 2 (iterLogReal 1 (ℓ : ℝ)) :=
    iterLogReal_succ_of_one_lt (by linarith)
  set N := ℓ * r₀
  have hN2 : 2 ≤ N := le_trans hℓ (Nat.le_mul_of_pos_right ℓ hr0_ge)
  let f : (Fin N → Bool) → Bool := fun z => π (fun _ => flattenRound.symm z)
  have hf : γ ≤ 𝔼 z : Fin N → Bool, if f z = true then (1 : ℝ) else 0 := by
    rw [unbiasedProb_eq_expect] at hπ
    let e : Transcript 1 ℓ (fun _ => r₀) ≃ (Fin N → Bool) :=
      { toFun := fun t => flattenRound (t 0)
        invFun := fun z _ => flattenRound.symm z
        left_inv := fun t => funext fun i => by fin_cases i; simp
        right_inv := fun z => by simp }
    refine hπ.trans_eq (Fintype.expect_equiv e _ _ fun t => ?_)
    have harg : (fun _ : Fin 1 => flattenRound.symm (e t)) = t := by
      funext i; fin_cases i; simp [e]
    simp [f, harg]
  obtain ⟨S, hScard, hSbias⟩ := kkl_biasing hN2 hγ0 f true hf
  refine ⟨playersOfBits S, ?_, canBiasProtocol_one_round_of_canBiasBool π S true hSbias⟩
  have h1 : (#(playersOfBits S) : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr (card_playersOfBits_le S)
  have hlogN : Real.logb 2 (ℓ : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    have : ℓ ≤ N := Nat.le_mul_of_pos_right ℓ hr0_ge
    exact_mod_cast this
  have hlogℓ_pos : 0 < Real.logb 2 (ℓ : ℝ) := by linarith
  have hγδ_gt : (20 : ℝ) < Real.logb 2 (1 / (γ * δ)) := by
    have hgt : (2 : ℝ) ^ (20 : ℕ) < 1 / (γ * δ) := by
      rw [lt_div_iff₀ (mul_pos hγ0 hδ0)]
      have : γ * δ < 1 / (4 * 10 ^ 6) := by nlinarith
      norm_num at this ⊢; linarith
    calc (20 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (20 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
      _ < Real.logb 2 (1 / (γ * δ)) := Real.logb_lt_logb one_lt_two (by positivity) hgt
  have hεL2 : Real.logb 2 (10 / (γ * δ)) ≤ ε * iterLogReal 2 (ℓ : ℝ) := by
    have h10 : Real.logb 2 10 < 4 := by
      calc Real.logb 2 10 < Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) :=
            Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
        _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    have hlog10 : Real.logb 2 (10 / (γ * δ)) = Real.logb 2 10 + Real.logb 2 (1 / (γ * δ)) := by
      rw [show (10 : ℝ) / (γ * δ) = 10 * (1 / (γ * δ)) by ring,
        Real.logb_mul (by norm_num) (by positivity)]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < iterLogReal 2 (ℓ : ℝ))] at hε
    nlinarith
  have hpow_ge : 10 / (γ * δ) ≤ Real.logb 2 (ℓ : ℝ) ^ ε := by
    rw [← Real.rpow_logb two_pos one_lt_two.ne' (by positivity : (0 : ℝ) < 10 / (γ * δ)),
      ← hL1_eq,
      ← Real.rpow_logb two_pos one_lt_two.ne' (by linarith : (0 : ℝ) < iterLogReal 1 (ℓ : ℝ)),
      ← Real.rpow_mul two_pos.le, ← hL2_eq, mul_comm (iterLogReal 2 (ℓ : ℝ)) ε]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hεL2
  have hstep :
      10 * (N : ℝ) / (γ * Real.logb 2 (N : ℝ)) ≤ δ * (ℓ : ℝ) := by
    calc 10 * (N : ℝ) / (γ * Real.logb 2 (N : ℝ))
        ≤ 10 * ((ℓ : ℝ) * Real.logb 2 (ℓ : ℝ) ^ (1 - ε)) / (γ * Real.logb 2 (ℓ : ℝ)) := by
          have hNle : (N : ℝ) ≤ (ℓ : ℝ) * Real.logb 2 (ℓ : ℝ) ^ (1 - ε) := by
            rw [show (N : ℝ) = (ℓ : ℝ) * (r₀ : ℝ) by simp [N]]
            exact mul_le_mul_of_nonneg_left (by rwa [hL1_eq] at hr0_le) (Nat.cast_nonneg ℓ)
          exact div_le_div₀ (by positivity) (by linarith) (mul_pos hγ0 hlogℓ_pos)
            (mul_le_mul_of_nonneg_left hlogN hγ0.le)
      _ = (10 / (γ * Real.logb 2 (ℓ : ℝ) ^ ε)) * (ℓ : ℝ) := by
          rw [Real.rpow_sub hlogℓ_pos, Real.rpow_one]
          field_simp [hγ0.ne', hlogℓ_pos.ne', (Real.rpow_pos_of_pos hlogℓ_pos ε).ne']
      _ ≤ δ * (ℓ : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg ℓ)
          rw [div_le_iff₀ (mul_pos hγ0 (Real.rpow_pos_of_pos hlogℓ_pos ε))]
          rw [div_le_iff₀ (mul_pos hγ0 hδ0)] at hpow_ge
          linarith
  linarith

/-- Inductive step (`k + 1 → k + 2`) for `thm: protocol lb longer messages`. -/
private theorem protocol_lb_longer_step {k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {γ δ ε : ℝ} {r : Fin (k + 2) → ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10 ^ 6)
    (hLk4 : 1 ≤ iterLogReal (k + 4) (ℓ : ℝ))
    (hε : (10 ^ 7 : ℝ) * Real.logb 2 (1 / (γ * δ)) *
      iterLogReal (k + 4) (ℓ : ℝ) / iterLogReal (k + 3) (ℓ : ℝ) ≤ ε)
    (hr : ∀ i : Fin (k + 2), 1 ≤ r i ∧ (r i : ℝ) ≤ iterLogReal (i.1 + 1) (ℓ : ℝ) ^ (1 - ε))
    (π : Protocol (k + 2) ℓ r Bool) (hπ : γ ≤ unbiasedProb π {true})
    (ih : ∀ {γ' δ' : ℝ} {r' : Fin (k + 1) → ℕ},
      0 < γ' → γ' < 1 / 4 → 0 < δ' → δ' < 1 / 10 ^ 6 →
      1 ≤ iterLogReal (k + 3) (ℓ : ℝ) →
      (10 ^ 7 : ℝ) * Real.logb 2 (1 / (γ' * δ')) *
        iterLogReal (k + 3) (ℓ : ℝ) / iterLogReal (k + 2) (ℓ : ℝ) ≤ ε →
      (∀ i : Fin (k + 1), 1 ≤ r' i ∧ (r' i : ℝ) ≤ iterLogReal (i.1 + 1) (ℓ : ℝ) ^ (1 - ε)) →
      ∀ (π' : Protocol (k + 1) ℓ r' Bool), γ' ≤ unbiasedProb π' {true} →
        ∃ B : Finset (Fin ℓ), (#B : ℝ) ≤ δ' * (ℓ : ℝ) ∧ CanBiasProtocol π' B true (1 - γ')) :
    ∃ B : Finset (Fin ℓ), (#B : ℝ) ≤ δ * (ℓ : ℝ) ∧ CanBiasProtocol π B true (1 - γ) := by
  set L_next := iterLogReal (k + 4) (ℓ : ℝ)
  set L3 := iterLogReal (k + 3) (ℓ : ℝ)
  set L2 := iterLogReal (k + 2) (ℓ : ℝ)
  set L1 := iterLogReal (k + 1) (ℓ : ℝ)
  have hL3_ge2 : 2 ≤ L3 := two_le_of_one_le_iterLogReal_succ hLk4
  have hL2_ge2 : 2 ≤ L2 := two_le_of_one_le_iterLogReal_succ (by linarith)
  have hL1_ge2 : 2 ≤ L1 := two_le_of_one_le_iterLogReal_succ (by linarith)
  have hL3_eq : L3 = Real.logb 2 L2 := iterLogReal_succ_of_one_lt (by linarith)
  have hLk4_eq : L_next = Real.logb 2 L3 := iterLogReal_succ_of_one_lt (by linarith)
  have h2L3 : (2 : ℝ) ^ L3 = L2 := two_rpow_iterLogReal_succ (by linarith)
  have h2L2 : (2 : ℝ) ^ L2 = L1 := two_rpow_iterLogReal_succ (by linarith)
  have h2L1_le_ℓ : (2 : ℝ) ^ L1 ≤ (ℓ : ℝ) := by
    have h1 : L1 ≤ Real.logb 2 (ℓ : ℝ) := by
      have := iterLogReal_anti (j := 1) (k := k + 1) (x := (ℓ : ℝ))
        (Nat.cast_nonneg ℓ) (by omega)
      rwa [iterLogReal_succ_of_one_lt (k := 0)
        (by rw [iterLogReal_zero]; exact_mod_cast (by omega : 1 < ℓ))] at this
    calc (2 : ℝ) ^ L1 ≤ (2 : ℝ) ^ Real.logb 2 (ℓ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two h1
      _ = (ℓ : ℝ) := Real.rpow_logb two_pos one_lt_two.ne' (by positivity)
  have hrlast_ge : 1 ≤ r (Fin.last (k + 1)) := (hr (Fin.last (k + 1))).1
  have hrlast_le : (r (Fin.last (k + 1)) : ℝ) ≤ L2 ^ (1 - ε) := by
    simpa [L2] using (hr (Fin.last (k + 1))).2
  have hL2_rpow_ge1 : (1 : ℝ) ≤ L2 ^ (1 - ε) :=
    le_trans (by exact_mod_cast hrlast_ge) hrlast_le
  have hε_le1 : ε ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hlt : L2 ^ (1 - ε) < (1 : ℝ) := by
      calc L2 ^ (1 - ε) < L2 ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
        _ = 1 := Real.rpow_zero L2
    linarith
  have hlogγδ_gt : (20 : ℝ) < Real.logb 2 (1 / (γ * δ)) := by
    have hgt : (2 : ℝ) ^ (20 : ℕ) < 1 / (γ * δ) := by
      rw [lt_div_iff₀ (mul_pos hγ0 hδ0)]
      have : γ * δ < 1 / (4 * 10 ^ 6) := by nlinarith only [hγ0, hγ1, hδ0, hδ1]
      norm_num at this ⊢; linarith
    calc (20 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (20 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
      _ < Real.logb 2 (1 / (γ * δ)) := Real.logb_lt_logb one_lt_two (by positivity) hgt
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hL3_ge_big : (10 ^ 7 : ℝ) * Real.logb 2 (1 / (γ * δ)) ≤ L3 := by
    have h1 : (10 ^ 7 : ℝ) * Real.logb 2 (1 / (γ * δ)) * L_next ≤ ε * L3 := by
      rwa [div_le_iff₀ (by linarith only [hL3_ge2] : (0 : ℝ) < L3)] at hε
    nlinarith only [h1, hLk4, hε_le1, hlogγδ_gt, hL3_ge2]
  have hL3_ge_2e8 : (2 * 10 ^ 8 : ℝ) ≤ L3 := by linarith only [hL3_ge_big, hlogγδ_gt]
  have h1_γδ_le_L2 : 1 / (γ * δ) ≤ L2 ^ ((1 : ℝ) / 10 ^ 7) := by
    rw [← Real.rpow_logb two_pos one_lt_two.ne' (by positivity : (0 : ℝ) < 1 / (γ * δ)),
      ← h2L3, ← Real.rpow_mul two_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    linarith only [hL3_ge_big]
  have hL2_ge_huge : L3 ^ 3 / 48 ≤ L2 := by
    rw [← h2L3]; exact cube_div_48_le_two_rpow (by linarith only [hL3_ge2])
  have hL2_big : (10 ^ 8 : ℝ) ≤ L2 := by
    have hsq : L3 ^ 2 ≥ 10 ^ 16 := by nlinarith only [hL3_ge_2e8]
    nlinarith only [hsq, hL3_ge_2e8, hL2_ge_huge]
  set H_exp : ℝ := 1600 * L2 ^ (1 - ε) / (γ * δ)
  set h : ℕ := Nat.ceil ((2 : ℝ) ^ H_exp)
  set c : ℕ := Nat.floor (δ * (ℓ : ℝ) / (4 * (h : ℝ)))
  set N : ℕ := ℓ * r (Fin.last (k + 1))
  have hH_exp_ge : (6 * 10 ^ 9 : ℝ) ≤ H_exp := by
    rw [show H_exp = 1600 * L2 ^ (1 - ε) / (γ * δ) from rfl,
      le_div_iff₀ (mul_pos hγ0 hδ0)]
    have hγδ_lt : γ * δ < 1 / (4 * 10 ^ 6) := by nlinarith only [hγ0, hγ1, hδ0, hδ1]
    nlinarith only [hγδ_lt, hL2_rpow_ge1, hγ0, hδ0]
  have hH_exp_le_L2sq : H_exp ≤ L2 ^ 2 := by
    have h1 : L2 ^ (1 - ε) ≤ L2 :=
      Real.rpow_le_self_of_one_le (by linarith only [hL2_ge2]) (by linarith only [hε_pos])
    have h2 : L2 ^ ((1 : ℝ) / 10 ^ 7) ≤ L2 ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_ge2]) (by norm_num)
    have h3 : (1600 : ℝ) ≤ L2 ^ ((1 : ℝ) / 2) := by
      have hsq : (1600 : ℝ) ^ 2 ≤ L2 := by linarith only [hL2_big]
      calc (1600 : ℝ) = ((1600 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ L2 ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    calc H_exp = 1600 * L2 ^ (1 - ε) * (1 / (γ * δ)) := by dsimp [H_exp]; ring
      _ ≤ L2 ^ ((1 : ℝ) / 2) * L2 * L2 ^ ((1 : ℝ) / 2) := by
          have ha := mul_le_mul h3 h1 (by positivity) (by positivity)
          exact mul_le_mul ha (h1_γδ_le_L2.trans h2) (by positivity) (by positivity)
      _ = L2 ^ 2 := by
          rw [mul_right_comm, ← Real.rpow_add (by linarith only [hL2_ge2] : (0 : ℝ) < L2)]
          norm_num; ring
  have hh_ge_pow : (2 : ℝ) ^ H_exp ≤ (h : ℝ) := Nat.le_ceil _
  have hh_le_2pow : (h : ℝ) ≤ 2 * (2 : ℝ) ^ H_exp := by
    have h1 : (h : ℝ) < (2 : ℝ) ^ H_exp + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ H_exp :=
      Real.one_le_rpow one_le_two (by linarith only [hH_exp_ge])
    linarith only [h1, h2]
  have hh_ge_huge : H_exp ^ 3 / 48 ≤ (h : ℝ) :=
    (cube_div_48_le_two_rpow (by linarith only [hH_exp_ge])).trans hh_ge_pow
  have hh8 : 8 ≤ h := by
    have : (8 : ℝ) ≤ (h : ℝ) := by
      have hsq : H_exp ^ 2 ≥ 10 ^ 18 := by nlinarith only [hH_exp_ge]
      nlinarith only [hsq, hH_exp_ge, hh_ge_huge]
    exact_mod_cast this
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hlogh_lo : H_exp ≤ Real.logb 2 (h : ℝ) := by
    calc H_exp = Real.logb 2 ((2 : ℝ) ^ H_exp) :=
          (Real.logb_rpow two_pos one_lt_two.ne').symm
      _ ≤ Real.logb 2 (h : ℝ) := Real.logb_le_logb_of_le one_lt_two (by positivity) hh_ge_pow
  have hlogh_hi : Real.logb 2 (h : ℝ) ≤ 2 * H_exp := by
    calc Real.logb 2 (h : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (H_exp + 1)) := by
          refine Real.logb_le_logb_of_le one_lt_two hh_pos ?_
          rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]; exact hh_le_2pow
      _ = H_exp + 1 := Real.logb_rpow two_pos one_lt_two.ne'
      _ ≤ 2 * H_exp := by linarith only [hH_exp_ge]
  have hL2sq_le_L1 : L2 ^ 2 + L2 + 4 ≤ L1 := by
    have h1 : L2 ^ 3 / 48 ≤ L1 := by
      rw [← h2L2]; exact cube_div_48_le_two_rpow (by linarith only [hL2_ge2])
    nlinarith only [h1, hL2_big]
  have h8h_le_δℓ : 8 * (h : ℝ) ≤ δ * (ℓ : ℝ) := by
    have h1_δ_le_L2 : 1 / δ ≤ L2 := by
      have h1 : 1 / δ ≤ 1 / (γ * δ) := by
        rw [div_le_div_iff₀ hδ0 (mul_pos hγ0 hδ0)]; nlinarith only [hγ0, hγ1, hδ0]
      exact h1.trans (h1_γδ_le_L2.trans
        (Real.rpow_le_self_of_one_le (by linarith only [hL2_ge2]) (by norm_num)))
    have h1 : 8 * (h : ℝ) * (1 / δ) ≤ (ℓ : ℝ) := by
      calc 8 * (h : ℝ) * (1 / δ) ≤ 8 * (2 * (2 : ℝ) ^ H_exp) * L2 := by
            have ha : 8 * (h : ℝ) ≤ 8 * (2 * (2 : ℝ) ^ H_exp) := by linarith only [hh_le_2pow]
            exact mul_le_mul ha h1_δ_le_L2 (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (L2 ^ 2) * (2 : ℝ) ^ L2 := by
            have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
            have hL2_pow : L2 ≤ (2 : ℝ) ^ L2 := by
              have := logb_two_le_self (show (0 : ℝ) < (2 : ℝ) ^ L2 by positivity)
              rwa [Real.logb_rpow two_pos one_lt_two.ne'] at this
            have hpow1 := Real.rpow_le_rpow_of_exponent_le one_le_two hH_exp_le_L2sq
            have h16 : 8 * (2 * (2 : ℝ) ^ H_exp) ≤ (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (L2 ^ 2) := by
              rw [← h24]; linarith only [hpow1]
            exact mul_le_mul h16 hL2_pow (by linarith only [hL2_ge2]) (by positivity)
        _ = (2 : ℝ) ^ (L2 ^ 2 + L2 + 4) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ (2 : ℝ) ^ L1 := Real.rpow_le_rpow_of_exponent_le one_le_two hL2sq_le_L1
        _ ≤ (ℓ : ℝ) := h2L1_le_ℓ
    rw [mul_one_div, div_le_iff₀ hδ0] at h1
    linarith only [h1]
  have hc_lo : δ * (ℓ : ℝ) / (8 * (h : ℝ)) ≤ (c : ℝ) := by
    have h2 : (2 : ℝ) ≤ δ * (ℓ : ℝ) / (4 * (h : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [h8h_le_δℓ]
    have hfl := Nat.sub_one_lt_floor (δ * (ℓ : ℝ) / (4 * (h : ℝ)))
    have : δ * (ℓ : ℝ) / (8 * (h : ℝ)) = (δ * (ℓ : ℝ) / (4 * (h : ℝ))) / 2 := by ring
    linarith only [h2, hfl, this]
  have hc_hi : (c : ℝ) ≤ δ * (ℓ : ℝ) / (4 * (h : ℝ)) := Nat.floor_le (by positivity)
  have hc1 : 1 ≤ c := by
    have h1 : (1 : ℝ) ≤ δ * (ℓ : ℝ) / (8 * (h : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [h8h_le_δℓ]
    exact_mod_cast (h1.trans hc_lo)
  have hcN : c ≤ N := by
    have h1 : (c : ℝ) ≤ (ℓ : ℝ) := by
      refine hc_hi.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hh8r : (8 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh8
      nlinarith only [hδ1, hh8r, show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
    have h2 : c ≤ ℓ := by exact_mod_cast h1
    exact h2.trans (Nat.le_mul_of_pos_right ℓ hrlast_ge)
  have hhN : h ≤ N := by
    have h1 : (h : ℝ) ≤ (ℓ : ℝ) := by
      nlinarith only [h8h_le_δℓ, hδ0, hδ1, hh_pos, show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
    exact (show h ≤ ℓ by exact_mod_cast h1).trans (Nat.le_mul_of_pos_right ℓ hrlast_ge)
  have hh_bound : (h : ℝ) * Real.logb 2 ((h : ℝ) / 2) < 40 * (N : ℝ) / (γ / 2) := by
    have hlogh2 : Real.logb 2 ((h : ℝ) / 2) ≤ 2 * H_exp :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith only [hh_pos])).trans
        hlogh_hi
    have hprod_le_ℓ : (h : ℝ) * Real.logb 2 ((h : ℝ) / 2) ≤ (ℓ : ℝ) := by
      have h2H_le_L2 : 2 * H_exp ≤ 2 * L2 ^ 2 := by linarith only [hH_exp_le_L2sq]
      have h1 : (h : ℝ) * Real.logb 2 ((h : ℝ) / 2) ≤ 4 * (2 : ℝ) ^ (L2 ^ 2) * L2 ^ 2 := by
        have ha : (h : ℝ) ≤ 2 * (2 : ℝ) ^ (L2 ^ 2) :=
          hh_le_2pow.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le one_le_two hH_exp_le_L2sq) (by norm_num))
        have hb := mul_le_mul ha (hlogh2.trans h2H_le_L2)
          (Real.logb_nonneg one_lt_two
            (by
              have hh8r : (8 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh8
              linarith only [hh8r]))
          (by positivity)
        linarith only [hb]
      have hL2sq_pow : L2 ^ 2 ≤ (2 : ℝ) ^ L2 := by
        have h3 := cube_div_48_le_two_rpow (x := L2) (by linarith only [hL2_ge2])
        nlinarith only [h3, hL2_big]
      calc (h : ℝ) * Real.logb 2 ((h : ℝ) / 2)
          ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (L2 ^ 2) * (2 : ℝ) ^ L2 := by
            have h22 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            rw [← h22]
            exact h1.trans (mul_le_mul_of_nonneg_left hL2sq_pow (by positivity))
        _ = (2 : ℝ) ^ (L2 ^ 2 + L2 + 2) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ (2 : ℝ) ^ L1 := Real.rpow_le_rpow_of_exponent_le one_le_two
            (by linarith only [hL2sq_le_L1])
        _ ≤ (ℓ : ℝ) := h2L1_le_ℓ
    have hℓ_le_N : (ℓ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right ℓ hrlast_ge
    rw [lt_div_iff₀ (by linarith only [hγ0])]
    nlinarith only [hprod_le_ℓ, hℓ_le_N, hγ0, hγ1, show (0 : ℝ) < (ℓ : ℝ) by positivity]
  set δ_I : ℝ := δ / (h : ℝ) ^ 2
  have hδI0 : 0 < δ_I := by positivity
  have hδI1 : δ_I < 1 / 10 ^ 6 := by
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
    have h1 : δ_I ≤ δ := div_le_self hδ0.le (by nlinarith only [hh1])
    linarith only [h1, hδ1]
  have hε_ind : ∀ {γ' : ℝ}, γ / 6 ≤ γ' →
      (10 ^ 7 : ℝ) * Real.logb 2 (1 / (γ' * δ_I)) * L3 / L2 ≤ ε := by
    intro γ' hγ'
    have hγ'0 : 0 < γ' := by linarith only [hγ0, hγ']
    have h6_le_h : 6 / (γ * δ) ≤ (h : ℝ) := by
      have h1 : Real.logb 2 (6 / (γ * δ)) ≤ H_exp := by
        have hlog6 : Real.logb 2 6 < 3 := by
          calc Real.logb 2 6 < Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) :=
                Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
            _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
        have hsplit : Real.logb 2 (6 / (γ * δ)) =
            Real.logb 2 6 + Real.logb 2 (1 / (γ * δ)) := by
          rw [show (6 : ℝ) / (γ * δ) = 6 * (1 / (γ * δ)) by ring,
            Real.logb_mul (by norm_num) (by positivity)]
        have hlog_le : Real.logb 2 (1 / (γ * δ)) ≤ 1 / (γ * δ) :=
          logb_two_le_self (by positivity)
        have hH1 : 1600 / (γ * δ) ≤ H_exp := by
          dsimp [H_exp]
          exact div_le_div_of_nonneg_right (by nlinarith only [hL2_rpow_ge1])
            (mul_pos hγ0 hδ0).le
        have h1600 : 1600 / (γ * δ) = 1600 * (1 / (γ * δ)) := by ring
        have hinv_pos : 0 < 1 / (γ * δ) := by positivity
        linarith only [hlog6, hsplit, hlog_le, hH1, hH_exp_ge, h1600, hinv_pos]
      calc 6 / (γ * δ) = (2 : ℝ) ^ Real.logb 2 (6 / (γ * δ)) :=
            (Real.rpow_logb two_pos one_lt_two.ne' (by positivity)).symm
        _ ≤ (2 : ℝ) ^ H_exp := Real.rpow_le_rpow_of_exponent_le one_le_two h1
        _ ≤ (h : ℝ) := hh_ge_pow
    have hinv_le_h3 : 1 / (γ' * δ_I) ≤ (h : ℝ) ^ 3 := by
      calc 1 / (γ' * δ_I) ≤ 1 / ((γ / 6) * δ_I) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul_of_nonneg_right hγ' hδI0.le)
        _ = (6 / (γ * δ)) * (h : ℝ) ^ 2 := by
            dsimp [δ_I]; field_simp [hγ0.ne', hδ0.ne', hh_pos.ne']
        _ ≤ (h : ℝ) * (h : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h6_le_h (by positivity)
        _ = (h : ℝ) ^ 3 := by ring
    have hlog_ind : Real.logb 2 (1 / (γ' * δ_I)) ≤ 6 * H_exp := by
      calc Real.logb 2 (1 / (γ' * δ_I)) ≤ Real.logb 2 ((h : ℝ) ^ (3 : ℕ)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) hinv_le_h3
        _ = 3 * Real.logb 2 (h : ℝ) := by rw [Real.logb_pow]; push_cast; ring
        _ ≤ 6 * H_exp := by linarith only [hlogh_hi]
    have hred : (10 ^ 7 : ℝ) * (6 * H_exp) * L3 / L2 =
        (9.6 * 10 ^ 10 : ℝ) * L3 / (γ * δ) / L2 ^ ε := by
      dsimp [H_exp]
      rw [Real.rpow_sub (by linarith only [hL2_ge2] : (0 : ℝ) < L2), Real.rpow_one]
      field_simp [hγ0.ne', hδ0.ne', (show L2 ≠ 0 by linarith only [hL2_ge2]),
        (Real.rpow_pos_of_pos (by linarith only [hL2_ge2] : (0 : ℝ) < L2) ε).ne']
      ring
    have hlog_lhs_le : Real.logb 2 ((9.6 * 10 ^ 10 : ℝ) * L3 / (γ * δ)) ≤
        Real.logb 2 (ε * L2 ^ ε) := by
      have hconst_log : Real.logb 2 (9.6 * 10 ^ 10 : ℝ) < 37 := by
        calc Real.logb 2 (9.6 * 10 ^ 10 : ℝ) < Real.logb 2 ((2 : ℝ) ^ (37 : ℕ)) :=
              Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
          _ = 37 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
      have hsplitL : Real.logb 2 ((9.6 * 10 ^ 10 : ℝ) * L3 / (γ * δ)) =
          Real.logb 2 (9.6 * 10 ^ 10 : ℝ) + L_next + Real.logb 2 (1 / (γ * δ)) := by
        rw [show (9.6 * 10 ^ 10 : ℝ) * L3 / (γ * δ) =
            ((9.6 * 10 ^ 10 : ℝ) * L3) * (1 / (γ * δ)) by ring,
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by linarith only [hL3_ge2]), ← hLk4_eq]
      have hsplitR : Real.logb 2 (ε * L2 ^ ε) = Real.logb 2 ε + ε * L3 := by
        rw [Real.logb_mul hε_pos.ne'
            (Real.rpow_pos_of_pos (by linarith only [hL2_ge2]) _).ne',
          Real.logb_rpow_eq_mul_logb_of_pos (by linarith only [hL2_ge2] : (0 : ℝ) < L2), ← hL3_eq]
      have hlogε_ge : -L_next ≤ Real.logb 2 ε := by
        have h1 : 1 / L3 ≤ ε := by
          have hnum : (1 : ℝ) ≤ (10 ^ 7 : ℝ) * Real.logb 2 (1 / (γ * δ)) * L_next := by
            nlinarith only [hlogγδ_gt, hLk4]
          exact (div_le_div_of_nonneg_right hnum (by linarith only [hL3_ge2])).trans hε
        calc -L_next = Real.logb 2 (1 / L3) := by
              rw [one_div, Real.logb_inv, ← hLk4_eq]
          _ ≤ Real.logb 2 ε := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
      have hεL3 : (10 ^ 7 : ℝ) * Real.logb 2 (1 / (γ * δ)) * L_next ≤ ε * L3 := by
        rwa [div_le_iff₀ (by linarith only [hL3_ge2] : (0 : ℝ) < L3)] at hε
      rw [hsplitL, hsplitR]
      nlinarith only [hconst_log, hlogε_ge, hεL3, hlogγδ_gt, hLk4]
    have hpow_cmp : (9.6 * 10 ^ 10 : ℝ) * L3 / (γ * δ) ≤ ε * L2 ^ ε := by
      rw [← Real.rpow_logb two_pos one_lt_two.ne'
          (by positivity : (0 : ℝ) < (9.6 * 10 ^ 10 : ℝ) * L3 / (γ * δ)),
        ← Real.rpow_logb two_pos one_lt_two.ne'
          (mul_pos hε_pos (Real.rpow_pos_of_pos (by linarith only [hL2_ge2]) ε))]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hlog_lhs_le
    calc (10 ^ 7 : ℝ) * Real.logb 2 (1 / (γ' * δ_I)) * L3 / L2
        ≤ (10 ^ 7 : ℝ) * (6 * H_exp) * L3 / L2 := by gcongr
      _ = (9.6 * 10 ^ 10 : ℝ) * L3 / (γ * δ) / L2 ^ ε := hred
      _ ≤ ε := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith only [hL2_ge2]) ε)]
          exact hpow_cmp
  obtain ⟨B, hBcard, hBbias⟩ := delayed_commitment_step hγ0 hγ1 hh8 hc1 hcN hhN hh_bound π hπ
    (fun _ => δ_I * (ℓ : ℝ)) (fun _ _ _ => by positivity)
    (fun π' γ' hγ'ge hγ'1 hπ' =>
      ih (by linarith only [hγ0, hγ'ge]) hγ'1 hδI0 hδI1
        (by linarith only [hL3_ge2] : 1 ≤ iterLogReal (k + 3) (ℓ : ℝ))
        (hε_ind hγ'ge) (fun i => hr i.castSucc) π' hπ')
  refine ⟨B, hBcard.trans ?_, hBbias⟩
  have hterm1 :
      100 * (N : ℝ) * Real.logb 2 3 / ((γ / 2) * Real.logb 2 (h : ℝ)) ≤ (δ / 4) * (ℓ : ℝ) := by
    have hN_le : (N : ℝ) ≤ (ℓ : ℝ) * L2 ^ (1 - ε) := by
      rw [show (N : ℝ) = (ℓ : ℝ) * (r (Fin.last (k + 1)) : ℝ) by simp [N]]
      exact mul_le_mul_of_nonneg_left hrlast_le (Nat.cast_nonneg ℓ)
    have hnum : 100 * (N : ℝ) * Real.logb 2 3 ≤ 200 * ((ℓ : ℝ) * L2 ^ (1 - ε)) := by
      have h1 : 100 * (N : ℝ) * Real.logb 2 3 ≤ 100 * (N : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left logb_two_three_lt_two.le (by positivity)
      linarith only [h1, hN_le]
    have hden : (γ / 2) * H_exp ≤ (γ / 2) * Real.logb 2 (h : ℝ) :=
      mul_le_mul_of_nonneg_left hlogh_lo (by positivity)
    calc 100 * (N : ℝ) * Real.logb 2 3 / ((γ / 2) * Real.logb 2 (h : ℝ))
        ≤ 200 * ((ℓ : ℝ) * L2 ^ (1 - ε)) / ((γ / 2) * H_exp) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (δ / 4) * (ℓ : ℝ) := by
          dsimp [H_exp]
          field_simp [hγ0.ne', hδ0.ne', (show L2 ^ (1 - ε) ≠ 0 by positivity)]
          ring
  have hterm2 : (h : ℝ) * (c : ℝ) ≤ (δ / 4) * (ℓ : ℝ) := by
    calc (h : ℝ) * (c : ℝ) ≤ (h : ℝ) * (δ * (ℓ : ℝ) / (4 * (h : ℝ))) :=
          mul_le_mul_of_nonneg_left hc_hi (Nat.cast_nonneg h)
      _ = (δ / 4) * (ℓ : ℝ) := by field_simp [hh_pos.ne']
  have hlog4Nc : Real.logb 2 (4 * (N : ℝ) / (c : ℝ)) ≤ 4 * Real.logb 2 (h : ℝ) := by
    have hN_le : (N : ℝ) ≤ (ℓ : ℝ) * L2 ^ (1 - ε) := by
      rw [show (N : ℝ) = (ℓ : ℝ) * (r (Fin.last (k + 1)) : ℝ) by simp [N]]
      exact mul_le_mul_of_nonneg_left hrlast_le (Nat.cast_nonneg ℓ)
    have h4Nc_le : 4 * (N : ℝ) / (c : ℝ) ≤ 32 * L2 ^ (1 - ε) * (h : ℝ) / δ := by
      calc 4 * (N : ℝ) / (c : ℝ)
          ≤ 4 * ((ℓ : ℝ) * L2 ^ (1 - ε)) / (δ * (ℓ : ℝ) / (8 * (h : ℝ))) :=
            div_le_div₀ (by positivity) (by linarith only [hN_le]) (by positivity) hc_lo
        _ = 32 * L2 ^ (1 - ε) * (h : ℝ) / δ := by
            field_simp [hδ0.ne', hh_pos.ne', (show (ℓ : ℝ) ≠ 0 by positivity)]; ring
    have hsplit : Real.logb 2 (32 * L2 ^ (1 - ε) * (h : ℝ) / δ) =
        5 + Real.logb 2 (L2 ^ (1 - ε)) + Real.logb 2 (h : ℝ) + Real.logb 2 (1 / δ) := by
      rw [show 32 * L2 ^ (1 - ε) * (h : ℝ) / δ =
            ((2 : ℝ) ^ (5 : ℕ) * L2 ^ (1 - ε) * (h : ℝ)) * (1 / δ) by ring,
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) hh_pos.ne',
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      push_cast; ring
    have hlogL2e_le : Real.logb 2 (L2 ^ (1 - ε)) ≤ H_exp := by
      have h1 : Real.logb 2 (L2 ^ (1 - ε)) ≤ L2 ^ (1 - ε) := logb_two_le_self (by positivity)
      have h2 : L2 ^ (1 - ε) ≤ H_exp := by
        dsimp [H_exp]
        rw [le_div_iff₀ (mul_pos hγ0 hδ0)]
        have hγδ : γ * δ < 1 := by nlinarith only [hγ0, hγ1, hδ0, hδ1]
        nlinarith only [hγδ, show (0 : ℝ) ≤ L2 ^ (1 - ε) by positivity]
      exact h1.trans h2
    have hlogδ_le : Real.logb 2 (1 / δ) ≤ H_exp := by
      have h1 : Real.logb 2 (1 / δ) ≤ 1 / δ := logb_two_le_self (by positivity)
      have h2 : 1 / δ ≤ H_exp := by
        dsimp [H_exp]
        rw [div_le_div_iff₀ hδ0 (mul_pos hγ0 hδ0)]
        nlinarith only [hγ0, hγ1, hδ0, hL2_rpow_ge1]
      exact h1.trans h2
    calc Real.logb 2 (4 * (N : ℝ) / (c : ℝ))
        ≤ Real.logb 2 (32 * L2 ^ (1 - ε) * (h : ℝ) / δ) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) h4Nc_le
      _ = 5 + Real.logb 2 (L2 ^ (1 - ε)) + Real.logb 2 (h : ℝ) + Real.logb 2 (1 / δ) := hsplit
      _ ≤ 4 * Real.logb 2 (h : ℝ) := by
          linarith only [hlogL2e_le, hlogδ_le, hlogh_lo, hH_exp_ge]
  have hBI_le :
      δ_I * (ℓ : ℝ) +
        (h : ℝ) * Real.logb 2 (4 * (N : ℝ) / (c : ℝ)) * (δ_I * (ℓ : ℝ)) +
        δ_I * (ℓ : ℝ) ≤ (δ / 4) * (ℓ : ℝ) := by
    have hlogh_div_h : Real.logb 2 (h : ℝ) / (h : ℝ) ≤ 1 / 20 := by
      rw [div_le_iff₀ hh_pos]
      have h1 : H_exp ^ 2 ≥ 10 ^ 18 := by nlinarith only [hH_exp_ge]
      nlinarith only [h1, hH_exp_ge, hh_ge_huge, hlogh_hi]
    have hfactor :
        (2 + (h : ℝ) * Real.logb 2 (4 * (N : ℝ) / (c : ℝ))) / (h : ℝ) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (pow_pos hh_pos 2)]
      have h1 : (h : ℝ) * Real.logb 2 (4 * (N : ℝ) / (c : ℝ)) ≤
          4 * (h : ℝ) * Real.logb 2 (h : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog4Nc (Nat.cast_nonneg h)
        linarith only [this]
      have h2 : 20 * Real.logb 2 (h : ℝ) ≤ (h : ℝ) := by
        rw [div_le_iff₀ hh_pos] at hlogh_div_h
        linarith only [hlogh_div_h]
      have h3 : (8 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh8
      nlinarith only [h1, h2, h3]
    have heq : δ_I * (ℓ : ℝ) +
        (h : ℝ) * Real.logb 2 (4 * (N : ℝ) / (c : ℝ)) * (δ_I * (ℓ : ℝ)) +
        δ_I * (ℓ : ℝ) =
        ((2 + (h : ℝ) * Real.logb 2 (4 * (N : ℝ) / (c : ℝ))) / (h : ℝ) ^ 2) *
          (δ * (ℓ : ℝ)) := by
      dsimp [δ_I]; field_simp [hh_pos.ne']; ring
    rw [heq]
    nlinarith only [mul_le_mul_of_nonneg_right hfactor (by positivity : (0 : ℝ) ≤ δ * (ℓ : ℝ))]
  dsimp only [N] at hterm1 hBI_le
  linarith only [hterm1, hterm2, hBI_le, show (0 : ℝ) ≤ δ * (ℓ : ℝ) by positivity]

/-- **Core induction for `thm: protocol lb longer messages`**. -/
private theorem protocol_lb_longer_aux : ∀ (k : ℕ), 1 ≤ k → ∀ {ℓ : ℕ}, 2 ≤ ℓ →
    ∀ {γ δ ε : ℝ} {r : Fin k → ℕ},
      0 < γ → γ < 1 / 4 → 0 < δ → δ < 1 / 10 ^ 6 →
      1 ≤ iterLogReal (k + 2) (ℓ : ℝ) →
      (10 ^ 7 : ℝ) * Real.logb 2 (1 / (γ * δ)) *
        iterLogReal (k + 2) (ℓ : ℝ) / iterLogReal (k + 1) (ℓ : ℝ) ≤ ε →
      (∀ i : Fin k, 1 ≤ r i ∧ (r i : ℝ) ≤ iterLogReal (i.1 + 1) (ℓ : ℝ) ^ (1 - ε)) →
      ∀ (π : Protocol k ℓ r Bool), γ ≤ unbiasedProb π {true} →
        ∃ B : Finset (Fin ℓ), (#B : ℝ) ≤ δ * (ℓ : ℝ) ∧ CanBiasProtocol π B true (1 - γ)
  | 0, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, _, hℓ, _, _, _, _, hγ0, hγ1, hδ0, hδ1, hL, hε, hr, π, hπ =>
      protocol_lb_longer_base hℓ hγ0 hγ1 hδ0 hδ1 hL hε hr π hπ
  | k + 2, _, _, hℓ, _, _, _, _, hγ0, hγ1, hδ0, hδ1, hL, hε, hr, π, hπ =>
      protocol_lb_longer_step hℓ hγ0 hγ1 hδ0 hδ1 hL hε hr π hπ
        (fun hγ'0 hγ'1 hδ'0 hδ'1 hL' hε' hr' π' hπ' =>
          protocol_lb_longer_aux (k + 1) (by omega) hℓ hγ'0 hγ'1 hδ'0 hδ'1 hL' hε' hr' π' hπ')

/-- **Main lower bound for protocols with longer messages** (`thm: protocol lb longer messages`,
`sections/protocol_corruption.tex:214-217`): with `C = 10^7` and `ℓ₀ = 2`, for every `k ≥ 1`,
`ℓ ≥ ℓ₀`, `0 < γ < 1/4`, `0 < δ < 10⁻⁶`, `1 ≤ log₂^(k+2)(ℓ)`, `ε ≥ C * log₂(1/(γδ)) *
log₂^(k+2)(ℓ) / log₂^(k+1)(ℓ)`, and `1 ≤ r_i ≤ (log₂^(i+1) ℓ)^(1 - ε)`, any `k`-round protocol
`π` with `Pr[π = true] ≥ γ` can be `(1 - γ)`-biased towards `true` by at most `δ * ℓ` players. -/
theorem protocol_lb_longer_messages :
    ∃ ℓ₀ : ℕ, ∀ {k ℓ : ℕ}, 1 ≤ k → ℓ₀ ≤ ℓ →
      ∀ {γ δ ε : ℝ} {r : Fin k → ℕ},
        0 < γ → γ < 1 / 4 → 0 < δ → δ < 1 / 10 ^ 6 →
        1 ≤ iterLogReal (k + 2) (ℓ : ℝ) →
        (10 ^ 7 : ℝ) * Real.logb 2 (1 / (γ * δ)) *
          iterLogReal (k + 2) (ℓ : ℝ) / iterLogReal (k + 1) (ℓ : ℝ) ≤ ε →
        (∀ i : Fin k, 1 ≤ r i ∧ (r i : ℝ) ≤ iterLogReal (i.1 + 1) (ℓ : ℝ) ^ (1 - ε)) →
        ∀ (π : Protocol k ℓ r Bool), γ ≤ unbiasedProb π {true} →
          ∃ B : Finset (Fin ℓ), (#B : ℝ) ≤ δ * (ℓ : ℝ) ∧ CanBiasProtocol π B true (1 - γ) :=
  ⟨2, fun {_ _} hk hℓ {_ _ _ _} hγ0 hγ1 hδ0 hδ1 hL hε hr π hπ =>
    protocol_lb_longer_aux _ hk hℓ hγ0 hγ1 hδ0 hδ1 hL hε hr π hπ⟩

/-- **First longer-message linear-coalition corollary**
(`sections/protocol_corruption.tex:221-226`): for any function `Δ : ℕ → ℕ` tending to infinity,
there exist `ε : ℕ → ℝ` with `ε ℓ ∈ [0, 1]` and `ε ℓ → 0` and `ℓ₀ : ℕ` such that for all `ℓ ≥ ℓ₀`
and `1 ≤ k ≤ log*(ℓ) - Δ ℓ`, any `k`-round protocol with round-`i` messages of length at most
`(log₂^(i) ℓ)^(1 - ε ℓ)` can be `0.999`-biased towards some outcome by at most `0.001 * ℓ`
players. -/
theorem protocol_lb_longer_messages_cor_omega (Δ : ℕ → ℕ)
    (hΔ : Filter.Tendsto Δ Filter.atTop Filter.atTop) :
    ∃ (ε : ℕ → ℝ) (ℓ₀ : ℕ),
      (∀ ℓ, 0 ≤ ε ℓ ∧ ε ℓ ≤ 1) ∧
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ {k ℓ : ℕ}, 1 ≤ k → ℓ₀ ≤ ℓ → k + Δ ℓ ≤ Nat.logStar ℓ →
        ∀ {r : Fin k → ℕ},
          (∀ i : Fin k, 1 ≤ r i ∧ (r i : ℝ) ≤ iterLogReal (i.1 + 1) (ℓ : ℝ) ^ (1 - ε ℓ)) →
          ∀ (π : Protocol k ℓ r Bool),
            ∃ (B : Finset (Fin ℓ)) (o : Bool),
              (#B : ℝ) ≤ 0.001 * (ℓ : ℝ) ∧ CanBiasProtocol π B o 0.999 := by
  let C_val : ℝ := 4 * (10 ^ 7 : ℝ) * Real.logb 2 (10 ^ 10)
  have hC_pos : 0 < C_val := by
    have : 0 < Real.logb 2 (10 ^ 10) := Real.logb_pos one_lt_two (by norm_num)
    positivity
  let ε (ℓ : ℕ) : ℝ := min 1 (C_val / √(Nat.twoTower (Δ ℓ - 2) : ℝ))
  have hΔ_ev := Filter.tendsto_atTop.mp hΔ 7
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hΔ_ev
  refine ⟨ε, max 2 N₀, fun ℓ => ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨m, hm⟩ := exists_nat_gt ((C_val / η) ^ 2)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hΔ (m + 2))
    refine ⟨M₀, fun ℓ hℓ => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min zero_le_one (by positivity))]
    refine (min_le_right _ _).trans_lt ?_
    have hm_le : m ≤ Δ ℓ - 2 := by have := hM₀ ℓ hℓ; omega
    have htw_ge : (m : ℝ) < (Nat.twoTower (Δ ℓ - 2) : ℝ) := by
      have h1 : ∀ t : ℕ, t < Nat.twoTower t := by
        intro t
        induction t with
        | zero => decide
        | succ t iht =>
          rw [Nat.twoTower_succ]
          exact Nat.lt_of_le_of_lt iht Nat.lt_two_pow_self
      have h2 : Nat.twoTower m ≤ Nat.twoTower (Δ ℓ - 2) := Nat.twoTower_monotone hm_le
      exact_mod_cast ((h1 m).trans_le h2)
    have hsqrt_gt : C_val / η < √(Nat.twoTower (Δ ℓ - 2) : ℝ) := by
      have hsq : (C_val / η) ^ 2 < (Nat.twoTower (Δ ℓ - 2) : ℝ) := hm.trans htw_ge
      calc C_val / η = √((C_val / η) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < √(Nat.twoTower (Δ ℓ - 2) : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.twoTower_pos _)))]
    rw [div_lt_iff₀ hη] at hsqrt_gt
    linarith
  · intro k ℓ hk hℓ hkΔ r hr π
    have hℓ2 : 2 ≤ ℓ := le_trans (le_max_left 2 N₀) hℓ
    have hΔ7 : 7 ≤ Δ ℓ := hN₀ ℓ (le_trans (le_max_right 2 N₀) hℓ)
    have hLk1_gt : (Nat.twoTower (Δ ℓ - 2) : ℝ) < iterLogReal (k + 1) (ℓ : ℝ) :=
      twoTower_lt_iterLogReal_of_logStar (by omega) (by omega)
    have hLk2_ge : (1 : ℝ) ≤ iterLogReal (k + 2) (ℓ : ℝ) := by
      have hgt := twoTower_lt_iterLogReal_of_logStar (k := k + 2) (m := 1) (ℓ := ℓ)
        (by omega) (by omega)
      have htw1 : (Nat.twoTower 1 : ℝ) = 2 := by norm_num [Nat.twoTower]
      linarith
    have hLk1_gt1 : 1 < iterLogReal (k + 1) (ℓ : ℝ) := one_lt_of_iterLogReal_succ_pos (by linarith)
    have hLk2_eq : iterLogReal (k + 2) (ℓ : ℝ) = Real.logb 2 (iterLogReal (k + 1) (ℓ : ℝ)) :=
      iterLogReal_succ_of_one_lt hLk1_gt1
    have htw5 : (2 : ℝ) ^ (100 : ℕ) ≤ (Nat.twoTower (Δ ℓ - 2) : ℝ) := by
      have h5le : 5 ≤ Δ ℓ - 2 := by omega
      have htw4 : 100 ≤ Nat.twoTower 4 := by decide
      have hnat : 2 ^ 100 ≤ Nat.twoTower (Δ ℓ - 2) :=
        (two_pow_le_twoTower_succ htw4).trans (Nat.twoTower_monotone h5le)
      exact_mod_cast hnat
    have hsqrt_ge : (2 : ℝ) ^ (50 : ℕ) ≤ √(Nat.twoTower (Δ ℓ - 2) : ℝ) := by
      calc (2 : ℝ) ^ (50 : ℕ) = √(((2 : ℝ) ^ (50 : ℕ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = √((2 : ℝ) ^ (100 : ℕ)) := by norm_num
        _ ≤ √(Nat.twoTower (Δ ℓ - 2) : ℝ) := Real.sqrt_le_sqrt htw5
    have hlog10_lt : Real.logb 2 (10 ^ 10 : ℝ) < 34 := by
      calc Real.logb 2 (10 ^ 10 : ℝ) < Real.logb 2 ((2 : ℝ) ^ (34 : ℕ)) :=
            Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
        _ = 34 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    have hC_div_le1 : C_val / √(Nat.twoTower (Δ ℓ - 2) : ℝ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.twoTower_pos _)))]
      have h50 : (2 : ℝ) ^ (50 : ℕ) > 10 ^ 12 := by norm_num
      dsimp [C_val]
      nlinarith
    have hε_eq : ε ℓ = C_val / √(Nat.twoTower (Δ ℓ - 2) : ℝ) := min_eq_right hC_div_le1
    have hε_cond :
        (10 ^ 7 : ℝ) * Real.logb 2 (1 / (0.001 * (1 / 10 ^ 7))) *
          iterLogReal (k + 2) (ℓ : ℝ) / iterLogReal (k + 1) (ℓ : ℝ) ≤ ε ℓ := by
      rw [hε_eq, hLk2_eq]
      have hsimp : (1 : ℝ) / (0.001 * (1 / 10 ^ 7)) = 10 ^ 10 := by norm_num
      rw [hsimp]
      have hdiv_le : Real.logb 2 (iterLogReal (k + 1) (ℓ : ℝ)) / iterLogReal (k + 1) (ℓ : ℝ) ≤
          4 / √(iterLogReal (k + 1) (ℓ : ℝ)) := by
        have hpos : 0 < iterLogReal (k + 1) (ℓ : ℝ) := by linarith
        have h4 := logb_two_le_four_sqrt hpos
        rw [div_le_div_iff₀ hpos (Real.sqrt_pos.mpr hpos)]
        have hsq : √(iterLogReal (k + 1) (ℓ : ℝ)) * √(iterLogReal (k + 1) (ℓ : ℝ)) =
            iterLogReal (k + 1) (ℓ : ℝ) := Real.mul_self_sqrt hpos.le
        nlinarith [Real.sqrt_nonneg (iterLogReal (k + 1) (ℓ : ℝ))]
      have hsqrt_mono :
          4 / √(iterLogReal (k + 1) (ℓ : ℝ)) ≤ 4 / √(Nat.twoTower (Δ ℓ - 2) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num)
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.twoTower_pos _)))
          (Real.sqrt_le_sqrt hLk1_gt.le)
      calc (10 ^ 7 : ℝ) * Real.logb 2 (10 ^ 10) *
            Real.logb 2 (iterLogReal (k + 1) (ℓ : ℝ)) / iterLogReal (k + 1) (ℓ : ℝ)
          = ((10 ^ 7 : ℝ) * Real.logb 2 (10 ^ 10)) *
            (Real.logb 2 (iterLogReal (k + 1) (ℓ : ℝ)) / iterLogReal (k + 1) (ℓ : ℝ)) := by ring
        _ ≤ ((10 ^ 7 : ℝ) * Real.logb 2 (10 ^ 10)) * (4 / √(Nat.twoTower (Δ ℓ - 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hdiv_le.trans hsqrt_mono)
              (mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two (by norm_num)))
        _ = C_val / √(Nat.twoTower (Δ ℓ - 2) : ℝ) := by dsimp [C_val]; ring
    have hsum : unbiasedProb π {true} + unbiasedProb π {false} = 1 := by
      rw [unbiasedProb_eq_expect, unbiasedProb_eq_expect, ← expect_add_distrib]
      refine (expect_congr rfl fun t _ => ?_).trans (Fintype.expect_const 1)
      cases π t <;> norm_num
    have hδ_le : (1 / 10 ^ 7 : ℝ) * (ℓ : ℝ) ≤ 0.001 * (ℓ : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
    by_cases ht : (0.001 : ℝ) ≤ unbiasedProb π {true}
    · obtain ⟨B, hBcard, hBbias⟩ :=
        protocol_lb_longer_aux _ hk hℓ2 (γ := 0.001) (δ := 1 / 10 ^ 7) (ε := ε ℓ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLk2_ge hε_cond hr π ht
      exact ⟨B, true, hBcard.trans hδ_le,
        by rwa [show (1 : ℝ) - 0.001 = 0.999 by norm_num] at hBbias⟩
    · have hf : (0.001 : ℝ) ≤ unbiasedProb (fun t => !π t) {true} := by
        have heq : unbiasedProb (fun t => !π t) {true} = unbiasedProb π {false} := by
          rw [unbiasedProb_eq_expect, unbiasedProb_eq_expect]
          refine expect_congr rfl fun t _ => by cases π t <;> simp
        rw [heq]; linarith
      obtain ⟨B, hBcard, σ, hσ⟩ :=
        protocol_lb_longer_aux _ hk hℓ2 (γ := 0.001) (δ := 1 / 10 ^ 7) (ε := ε ℓ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLk2_ge hε_cond hr
          (fun t => !π t) hf
      refine ⟨B, false, hBcard.trans hδ_le, σ, ?_⟩
      rw [← execProb_not_true π B σ]; linarith

/-- **Second longer-message linear-coalition corollary**
(`sections/protocol_corruption.tex:229-233`, also `thm: intro protocol lb longer messages`,
`sections/introduction.tex:61-64`): there exist universal constants `ℓ₀, Δ` such that for all
`ℓ ≥ ℓ₀` and `1 ≤ k ≤ log*(ℓ) - Δ`, any `k`-round protocol with round-`i` messages of length
`1 ≤ r_i ≤ (log₂^(i) ℓ)^0.999` can be `0.999`-biased towards some outcome by at most `0.001 * ℓ`
players. -/
theorem protocol_lb_longer_messages_cor_const :
    ∃ (ℓ₀ Δ : ℕ), ∀ {k ℓ : ℕ}, 1 ≤ k → ℓ₀ ≤ ℓ → k + Δ ≤ Nat.logStar ℓ →
      ∀ {r : Fin k → ℕ},
        (∀ i : Fin k, 1 ≤ r i ∧ (r i : ℝ) ≤ iterLogReal (i.1 + 1) (ℓ : ℝ) ^ (0.999 : ℝ)) →
        ∀ (π : Protocol k ℓ r Bool),
          ∃ (B : Finset (Fin ℓ)) (o : Bool),
            (#B : ℝ) ≤ 0.001 * (ℓ : ℝ) ∧ CanBiasProtocol π B o 0.999 := by
  refine ⟨2, 7, fun {k ℓ} hk hℓ hkΔ {r} hr π => ?_⟩
  have hLk1_gt : (Nat.twoTower 5 : ℝ) < iterLogReal (k + 1) (ℓ : ℝ) :=
    twoTower_lt_iterLogReal_of_logStar (by omega) (by omega)
  have hLk2_ge : (1 : ℝ) ≤ iterLogReal (k + 2) (ℓ : ℝ) := by
    have hgt := twoTower_lt_iterLogReal_of_logStar (k := k + 2) (m := 1) (ℓ := ℓ)
      (by omega) (by omega)
    have htw1 : (Nat.twoTower 1 : ℝ) = 2 := by norm_num [Nat.twoTower]
    linarith
  have hLk1_gt1 : 1 < iterLogReal (k + 1) (ℓ : ℝ) := one_lt_of_iterLogReal_succ_pos (by linarith)
  have hLk2_eq : iterLogReal (k + 2) (ℓ : ℝ) = Real.logb 2 (iterLogReal (k + 1) (ℓ : ℝ)) :=
    iterLogReal_succ_of_one_lt hLk1_gt1
  have htw5 : (2 : ℝ) ^ (100 : ℕ) ≤ (Nat.twoTower 5 : ℝ) := by
    have htw4 : 100 ≤ Nat.twoTower 4 := by decide
    exact_mod_cast two_pow_le_twoTower_succ htw4
  have hsqrt_ge : (2 : ℝ) ^ (50 : ℕ) ≤ √(iterLogReal (k + 1) (ℓ : ℝ)) := by
    calc (2 : ℝ) ^ (50 : ℕ) = √(((2 : ℝ) ^ (50 : ℕ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ = √((2 : ℝ) ^ (100 : ℕ)) := by norm_num
      _ ≤ √(iterLogReal (k + 1) (ℓ : ℝ)) := Real.sqrt_le_sqrt (htw5.trans hLk1_gt.le)
  have hlog10_lt : Real.logb 2 (10 ^ 10 : ℝ) < 34 := by
    calc Real.logb 2 (10 ^ 10 : ℝ) < Real.logb 2 ((2 : ℝ) ^ (34 : ℕ)) :=
          Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
      _ = 34 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
  have hε_cond :
      (10 ^ 7 : ℝ) * Real.logb 2 (1 / (0.001 * (1 / 10 ^ 7))) *
        iterLogReal (k + 2) (ℓ : ℝ) / iterLogReal (k + 1) (ℓ : ℝ) ≤ (0.001 : ℝ) := by
    have hsimp : (1 : ℝ) / (0.001 * (1 / 10 ^ 7)) = 10 ^ 10 := by norm_num
    rw [hsimp, hLk2_eq]
    have hpos : 0 < iterLogReal (k + 1) (ℓ : ℝ) := by linarith
    have hdiv_le : Real.logb 2 (iterLogReal (k + 1) (ℓ : ℝ)) / iterLogReal (k + 1) (ℓ : ℝ) ≤
        4 / √(iterLogReal (k + 1) (ℓ : ℝ)) := by
      have h4 := logb_two_le_four_sqrt hpos
      rw [div_le_div_iff₀ hpos (Real.sqrt_pos.mpr hpos)]
      have hsq : √(iterLogReal (k + 1) (ℓ : ℝ)) * √(iterLogReal (k + 1) (ℓ : ℝ)) =
          iterLogReal (k + 1) (ℓ : ℝ) := Real.mul_self_sqrt hpos.le
      nlinarith [Real.sqrt_nonneg (iterLogReal (k + 1) (ℓ : ℝ))]
    have h50 : (10 ^ 15 : ℝ) < (2 : ℝ) ^ (50 : ℕ) := by norm_num
    have h4div : 4 / √(iterLogReal (k + 1) (ℓ : ℝ)) ≤ 4 / (10 ^ 15 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    calc (10 ^ 7 : ℝ) * Real.logb 2 (10 ^ 10) *
          Real.logb 2 (iterLogReal (k + 1) (ℓ : ℝ)) / iterLogReal (k + 1) (ℓ : ℝ)
        = ((10 ^ 7 : ℝ) * Real.logb 2 (10 ^ 10)) *
          (Real.logb 2 (iterLogReal (k + 1) (ℓ : ℝ)) / iterLogReal (k + 1) (ℓ : ℝ)) := by ring
      _ ≤ ((10 ^ 7 : ℝ) * 34) * (4 / (10 ^ 15 : ℝ)) := by
          have ha : (10 ^ 7 : ℝ) * Real.logb 2 (10 ^ 10) ≤ (10 ^ 7 : ℝ) * 34 := by linarith
          have hdiv_nn : 0 ≤ Real.logb 2 (iterLogReal (k + 1) (ℓ : ℝ)) /
              iterLogReal (k + 1) (ℓ : ℝ) :=
            div_nonneg (Real.logb_nonneg one_lt_two hLk1_gt1.le) hpos.le
          exact mul_le_mul ha (hdiv_le.trans h4div) hdiv_nn (by positivity)
      _ ≤ 0.001 := by norm_num
  have hr' : ∀ i : Fin k,
      1 ≤ r i ∧ (r i : ℝ) ≤ iterLogReal (i.1 + 1) (ℓ : ℝ) ^ (1 - (0.001 : ℝ)) := by
    intro i; simpa [show (1 : ℝ) - 0.001 = 0.999 by norm_num] using hr i
  have hsum : unbiasedProb π {true} + unbiasedProb π {false} = 1 := by
    rw [unbiasedProb_eq_expect, unbiasedProb_eq_expect, ← expect_add_distrib]
    refine (expect_congr rfl fun t _ => ?_).trans (Fintype.expect_const 1)
    cases π t <;> norm_num
  have hδ_le : (1 / 10 ^ 7 : ℝ) * (ℓ : ℝ) ≤ 0.001 * (ℓ : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
  by_cases ht : (0.001 : ℝ) ≤ unbiasedProb π {true}
  · obtain ⟨B, hBcard, hBbias⟩ :=
      protocol_lb_longer_aux _ hk hℓ (γ := 0.001) (δ := 1 / 10 ^ 7) (ε := 0.001)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLk2_ge hε_cond hr' π ht
    exact ⟨B, true, hBcard.trans hδ_le,
      by rwa [show (1 : ℝ) - 0.001 = 0.999 by norm_num] at hBbias⟩
  · have hf : (0.001 : ℝ) ≤ unbiasedProb (fun t => !π t) {true} := by
      have heq : unbiasedProb (fun t => !π t) {true} = unbiasedProb π {false} := by
        rw [unbiasedProb_eq_expect, unbiasedProb_eq_expect]
        refine expect_congr rfl fun t _ => by cases π t <;> simp
      rw [heq]; linarith
    obtain ⟨B, hBcard, σ, hσ⟩ :=
      protocol_lb_longer_aux _ hk hℓ (γ := 0.001) (δ := 1 / 10 ^ 7) (ε := 0.001)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLk2_ge hε_cond hr'
        (fun t => !π t) hf
    refine ⟨B, false, hBcard.trans hδ_le, σ, ?_⟩
    rw [← execProb_not_true π B σ]; linarith

/-! ### Simultaneous biasing open question (`conj: simultaneous biasing conjecture`) -/

/-- **Simultaneous biasing open question** (`conj: simultaneous biasing conjecture`,
`sections/open_problems.tex:9-13`): asks whether there exist universal constants `C, ℓ₀` such that
for every `ℓ ≥ ℓ₀`, `m = ⌊ℓ^0.01⌋`, and arbitrary `f : (Fin ℓ → Bool) → (Fin m → Bool)`, there
exist a single coalition `B ⊆ Fin ℓ` (`#B ≤ C * ℓ / log₂ ℓ`), a single shared adversarial strategy
`A : (↥Bᶜ → Bool) → (↥B → Bool)`, a subset `P ⊆ Fin m` of size at least `0.01 * m`, and target
outputs `o : Fin m → Bool` such that every coordinate `i ∈ P` is simultaneously `0.99`-biased
towards `o i` by the *same* strategy `A`. -/
def SimultaneousBiasingQuestion : Prop :=
  ∃ (C : ℝ) (ℓ₀ : ℕ), 0 < C ∧ ∀ (ℓ : ℕ), ℓ₀ ≤ ℓ →
    let m := Nat.floor ((ℓ : ℝ) ^ (0.01 : ℝ))
    ∀ (f : (Fin ℓ → Bool) → (Fin m → Bool)),
      ∃ (B : Finset (Fin ℓ)) (A : (↥Bᶜ → Bool) → (↥B → Bool))
        (P : Finset (Fin m)) (o : Fin m → Bool),
        (#B : ℝ) ≤ C * (ℓ : ℝ) / Real.logb 2 (ℓ : ℝ) ∧
        (0.01 : ℝ) * (m : ℝ) ≤ (#P : ℝ) ∧
        ∀ i ∈ P, (0.99 : ℝ) ≤ 𝔼 y : ↥Bᶜ → Bool,
          if f (fun q => if h : q ∈ B then A y ⟨q, h⟩ else y ⟨q, mem_compl.mpr h⟩) i = o i
          then (1 : ℝ) else 0

end Papers.arxiv_2504_01856
