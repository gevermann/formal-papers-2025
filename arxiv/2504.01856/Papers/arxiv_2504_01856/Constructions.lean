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

public import Papers.arxiv_2504_01856.Assemblies
public import Papers.arxiv_2504_01856.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_01856.AjtaiLinial
import Papers.arxiv_2504_01856.ProtocolLowerBound

/-!
# Explicit Constant-Round Coin Flipping Protocols

This module formalizes the explicit `k`-round 1-bit-per-round collective coin flipping protocol
from Section 5 (`sections/constructions.tex:11-14, 150-240`) and its introductory corollary
(`sections/introduction.tex:70-72`) of Chattopadhyay–Gurumukhani–Ringach–Servedio
(`arXiv:2504.01856`), composing the oblivious assembly transformations and resilient coin-flipping
primitives proved in `Assemblies.lean`.

## Main results

* `Papers.arxiv_2504_01856.construct_protocol`: `thm: construct protocol` — explicit `k`-round
  1-bit-per-round protocol over `ℓ` players tolerating `γ * ℓ / (log₂ ℓ * (log₂^(k) ℓ)²)` bad
  players with bias at most `C * (γ + (log₂^(k - 1) ℓ)^(-0.2))`.
* `Papers.arxiv_2504_01856.construct_protocol_intro`: introductory `0.01`-close specialization.
* `Papers.arxiv_2504_01856.nonvacuity_assembly_and_protocol`: non-degenerate intended-domain
  witnesses for assemblies and multi-round collective coin flipping protocols.
-/

public section

namespace Papers.arxiv_2504_01856

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

private def Assembly.cast {ℓ n₁ n₂ s₁ s₂ : ℕ} (hn : n₁ = n₂) (hs : s₁ = s₂)
    (A : Assembly ℓ n₁ s₁) : Assembly ℓ n₂ s₂ :=
  hs ▸ hn ▸ A

private theorem Assembly.cast_isGood {ℓ n₁ n₂ s₁ s₂ : ℕ} (hn : n₁ = n₂) (hs : s₁ = s₂)
    (A : Assembly ℓ n₁ s₁) (B : Finset (Fin ℓ)) (b : ℝ) :
    (A.cast hn hs).IsGood B b ↔ A.IsGood B b := by
  subst hn; subst hs; rfl

private theorem Assembly.IsGood.mono {ℓ n s : ℕ} {A : Assembly ℓ n s} {B : Finset (Fin ℓ)}
    {b₁ b₂ : ℝ} (h : A.IsGood B b₁) (hle : b₁ ≤ b₂) : A.IsGood B b₂ :=
  h.trans hle

private theorem abs_expect_ite_bool_sub_half_le_one {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Bool) :
    |(𝔼 a : α, if P a = true then (1 : ℝ) else 0) - 1 / 2| ≤ 1 := by
  have h0 : 0 ≤ 𝔼 a : α, if P a = true then (1 : ℝ) else 0 :=
    expect_nonneg fun a _ => by cases P a <;> norm_num
  have h1 : (𝔼 a : α, if P a = true then (1 : ℝ) else 0) ≤ 1 :=
    expect_le univ_nonempty fun a _ => by cases P a <;> norm_num
  exact abs_le.mpr ⟨by linarith only [h0], by linarith only [h1]⟩

private theorem construct_protocol_final_bound {Lm Lm1 nm γ : ℝ}
    (hLm_ge : (10 ^ 30 : ℝ) ≤ Lm) (hLm1_pos : 0 < Lm1) (hLm1_eq : Lm1 = Real.logb 2 Lm)
    (hnm_lo : Lm ^ 2 / 8 ≤ nm) (hnm_hi : nm ≤ Lm ^ 2) (hγ0 : 0 < γ) :
    (3 * 10 ^ 6 : ℝ) * (nm * (7 * (1 + 1 / Lm) * γ / Lm1 ^ 2 + 2 * Lm ^ (-(0.25 : ℝ)))) *
        (Real.logb 2 nm) ^ 2 / nm +
      (2 ^ 60 : ℝ) * nm ^ (-(0.99 : ℝ)) + 2 / Lm ≤
      (2 : ℝ) ^ (64 : ℕ) * (γ + Lm ^ (-(0.2 : ℝ))) := by
  have hLm_pos : 0 < Lm := by linarith only [hLm_ge]
  have hnm_ge1 : 1 ≤ nm := by nlinarith only [hnm_lo, hLm_ge]
  have hnm_pos : 0 < nm := by linarith only [hnm_ge1]
  have hlognm_le : Real.logb 2 nm ≤ 2 * Lm1 := by
    calc Real.logb 2 nm
        ≤ Real.logb 2 (Lm ^ (2 : ℕ)) := Real.logb_le_logb_of_le one_lt_two hnm_pos hnm_hi
      _ = 2 * Real.logb 2 Lm := by rw [Real.logb_pow]; push_cast; ring
      _ = 2 * Lm1 := by rw [hLm1_eq]
  have hlognm_nn : 0 ≤ Real.logb 2 nm := Real.logb_nonneg one_lt_two hnm_ge1
  have hlogsq_le : (Real.logb 2 nm) ^ 2 ≤ 4 * Lm1 ^ 2 := by
    have := pow_le_pow_left₀ hlognm_nn hlognm_le 2
    linarith only [this]
  have hLm1_rpow : Lm1 ^ 2 ≤ 1600 * Lm ^ (0.05 : ℝ) := by
    have h1 : Lm1 ≤ 40 * Lm ^ (0.025 : ℝ) := by
      have heq : Lm1 = 40 * Real.logb 2 (Lm ^ (0.025 : ℝ)) := by
        rw [hLm1_eq, Real.logb_rpow_eq_mul_logb_of_pos hLm_pos]; ring
      rw [heq]
      have := logb_two_le_self (Real.rpow_pos_of_pos hLm_pos (0.025 : ℝ))
      linarith only [this]
    have hsq := pow_le_pow_left₀ hLm1_pos.le h1 2
    have hr : (40 * Lm ^ (0.025 : ℝ)) ^ 2 = 1600 * Lm ^ (0.05 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (Lm ^ (0.025 : ℝ)), ← Real.rpow_mul hLm_pos.le]; norm_num
    linarith only [hsq, hr]
  have hterm_res :
      (3 * 10 ^ 6 : ℝ) * (nm * (7 * (1 + 1 / Lm) * γ / Lm1 ^ 2 + 2 * Lm ^ (-(0.25 : ℝ)))) *
          (Real.logb 2 nm) ^ 2 / nm ≤
      (2 * 10 ^ 8 : ℝ) * γ + (4 * 10 ^ 10 : ℝ) * Lm ^ (-(0.2 : ℝ)) := by
    have hrew : (3 * 10 ^ 6 : ℝ) *
          (nm * (7 * (1 + 1 / Lm) * γ / Lm1 ^ 2 + 2 * Lm ^ (-(0.25 : ℝ)))) *
          (Real.logb 2 nm) ^ 2 / nm =
        (3 * 10 ^ 6 : ℝ) * (7 * (1 + 1 / Lm) * γ / Lm1 ^ 2 + 2 * Lm ^ (-(0.25 : ℝ))) *
          (Real.logb 2 nm) ^ 2 := by field_simp [hnm_pos.ne']
    rw [hrew]
    have h1 : 1 / Lm ≤ 1 := by rw [div_le_one hLm_pos]; linarith only [hLm_ge]
    have hnn : 0 ≤ 7 * (1 + 1 / Lm) * γ / Lm1 ^ 2 + 2 * Lm ^ (-(0.25 : ℝ)) := by
      have : 0 ≤ Lm ^ (-(0.25 : ℝ)) := Real.rpow_nonneg hLm_pos.le _
      positivity
    have ha := mul_le_mul_of_nonneg_left hlogsq_le (mul_nonneg (by norm_num : (0 : ℝ) ≤
      3 * 10 ^ 6) hnn)
    have hpart1 : (3 * 10 ^ 6 : ℝ) * (7 * (1 + 1 / Lm) * γ / Lm1 ^ 2) * (4 * Lm1 ^ 2) ≤
        (2 * 10 ^ 8 : ℝ) * γ := by
      have hcancel : (3 * 10 ^ 6 : ℝ) * (7 * (1 + 1 / Lm) * γ / Lm1 ^ 2) * (4 * Lm1 ^ 2) =
          (84 * 10 ^ 6 : ℝ) * (1 + 1 / Lm) * γ := by field_simp [hLm1_pos.ne']; ring
      rw [hcancel]; nlinarith only [h1, hγ0]
    have hpart2 : (3 * 10 ^ 6 : ℝ) * (2 * Lm ^ (-(0.25 : ℝ))) * (4 * Lm1 ^ 2) ≤
        (4 * 10 ^ 10 : ℝ) * Lm ^ (-(0.2 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hLm1_rpow
        (show 0 ≤ (24 * 10 ^ 6 : ℝ) * Lm ^ (-(0.25 : ℝ)) by
          have := Real.rpow_nonneg hLm_pos.le (-(0.25 : ℝ)); positivity)
      have hpow : Lm ^ (-(0.25 : ℝ)) * Lm ^ (0.05 : ℝ) = Lm ^ (-(0.2 : ℝ)) := by
        rw [← Real.rpow_add hLm_pos]; norm_num
      have hcomb : (24 * 10 ^ 6 : ℝ) * Lm ^ (-(0.25 : ℝ)) * (1600 * Lm ^ (0.05 : ℝ)) =
          (3.84 * 10 ^ 10 : ℝ) * Lm ^ (-(0.2 : ℝ)) := by rw [← hpow]; ring
      have hnn2 : 0 ≤ Lm ^ (-(0.2 : ℝ)) := Real.rpow_nonneg hLm_pos.le _
      have hlhs : (3 * 10 ^ 6 : ℝ) * (2 * Lm ^ (-(0.25 : ℝ))) * (4 * Lm1 ^ 2) =
          (24 * 10 ^ 6 : ℝ) * Lm ^ (-(0.25 : ℝ)) * Lm1 ^ 2 := by ring
      linarith only [hmul, hcomb, hnn2, hlhs]
    have hsplit : (3 * 10 ^ 6 : ℝ) *
        (7 * (1 + 1 / Lm) * γ / Lm1 ^ 2 + 2 * Lm ^ (-(0.25 : ℝ))) * (4 * Lm1 ^ 2) =
        (3 * 10 ^ 6 : ℝ) * (7 * (1 + 1 / Lm) * γ / Lm1 ^ 2) * (4 * Lm1 ^ 2) +
        (3 * 10 ^ 6 : ℝ) * (2 * Lm ^ (-(0.25 : ℝ))) * (4 * Lm1 ^ 2) := by ring
    linarith only [ha, hsplit, hpart1, hpart2]
  have hterm_bal : nm ^ (-(0.99 : ℝ)) ≤ Lm ^ (-(0.2 : ℝ)) := by
    have hLm_le_nm : Lm ≤ nm := by nlinarith only [hnm_lo, hLm_ge]
    calc nm ^ (-(0.99 : ℝ))
        ≤ Lm ^ (-(0.99 : ℝ)) := by
          rw [Real.rpow_neg hnm_pos.le, Real.rpow_neg hLm_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hLm_pos _)
            (Real.rpow_le_rpow hLm_pos.le hLm_le_nm (by norm_num))
      _ ≤ Lm ^ (-(0.2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hLm_ge]) (by norm_num)
  have hterm_tel : 2 / Lm ≤ 2 * Lm ^ (-(0.2 : ℝ)) := by
    have h1 : Lm ^ (-(1 : ℝ)) ≤ Lm ^ (-(0.2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hLm_ge]) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have : 2 / Lm = 2 * Lm⁻¹ := by ring
    linarith only [h1, this]
  have hpow_nn : 0 ≤ Lm ^ (-(0.2 : ℝ)) := Real.rpow_nonneg hLm_pos.le _
  linarith only [hterm_res, hterm_bal, hterm_tel, hγ0, hpow_nn]

private theorem construct_protocol_fail_exp {Lj Lj1 n_pre β b_pre : ℝ}
    (hLge : (10 ^ 30 : ℝ) ≤ Lj1) (h2L : (2 : ℝ) ^ Lj1 = Lj)
    (hnpre_pos : 0 < n_pre) (hnpre_hi : n_pre ≤ 5 * Lj ^ 3)
    (hβ_pos : 0 < β) (hβ_lt : β < 2 * (n_pre / Lj1 ^ 2))
    (hnpre_div_lo : Lj1 ^ 2 / 2 ≤ n_pre / β) (hb_half : b_pre ≤ n_pre / 2) :
    β * Real.exp (-((Lj1 ^ (-(0.25 : ℝ))) ^ 2 * (n_pre - b_pre) / (2 * β))) ≤ 1 / Lj1 := by
  set δ : ℝ := Lj1 ^ (-(0.25 : ℝ))
  have hLpos : 0 < Lj1 := by linarith only [hLge]
  have hLj_pos : 0 < Lj := h2L ▸ Real.rpow_pos_of_pos two_pos Lj1
  have hexp_lo : Lj1 ^ (1.5 : ℝ) / 8 ≤ δ ^ 2 * (n_pre - b_pre) / (2 * β) := by
    have h1 : Lj1 ^ 2 / 8 ≤ (n_pre - b_pre) / (2 * β) := by
      have ha : n_pre / (4 * β) ≤ (n_pre - b_pre) / (2 * β) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hb_half, hβ_pos]
      have hb : Lj1 ^ 2 / 8 ≤ n_pre / (4 * β) := by
        have : n_pre / (4 * β) = (n_pre / β) / 4 := by ring
        linarith only [hnpre_div_lo, this]
      linarith only [ha, hb]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg δ)
    have hδsq : δ ^ 2 * Lj1 ^ 2 = Lj1 ^ (1.5 : ℝ) := by
      dsimp only [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le,
        ← Real.rpow_natCast, ← Real.rpow_add hLpos]
      norm_num
    have hlhs : δ ^ 2 * (Lj1 ^ 2 / 8) = Lj1 ^ (1.5 : ℝ) / 8 := by rw [← hδsq]; ring
    have hrhs : δ ^ 2 * ((n_pre - b_pre) / (2 * β)) = δ ^ 2 * (n_pre - b_pre) / (2 * β) := by ring
    linarith only [h2, hlhs, hrhs]
  have h4L_le : 4 * Lj1 ≤ Lj1 ^ (1.5 : ℝ) / 8 := by
    have hhalf : (32 : ℝ) ≤ Lj1 ^ (0.5 : ℝ) := by
      calc (32 : ℝ) = ((32 : ℝ) ^ (2 : ℕ)) ^ (0.5 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ Lj1 ^ (0.5 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith only [hLge]) (by norm_num)
    have hsplit : Lj1 ^ (1.5 : ℝ) = Lj1 * Lj1 ^ (0.5 : ℝ) := by
      conv_lhs => rw [show (1.5 : ℝ) = 1 + 0.5 by norm_num]
      rw [Real.rpow_add hLpos, Real.rpow_one]
    rw [hsplit]
    nlinarith only [hhalf, hLpos]
  have hβL_le : β * Lj1 ≤ Real.exp (4 * Lj1) := by
    have h1 : β * Lj1 ≤ 10 * Lj ^ 3 := by
      have ha := mul_le_mul_of_nonneg_right hβ_lt.le hLpos.le
      have hsimp : 2 * (n_pre / Lj1 ^ 2) * Lj1 = 2 * n_pre / Lj1 := by field_simp [hLpos.ne']
      have hb : 2 * n_pre / Lj1 ≤ 2 * n_pre :=
        div_le_self (by positivity) (by linarith only [hLge])
      linarith only [ha, hsimp, hb, hnpre_hi]
    have h10 : (10 : ℝ) ≤ Real.exp Lj1 := by linarith only [Real.add_one_le_exp Lj1, hLge]
    have hcube : Lj ^ 3 ≤ Real.exp (3 * Lj1) := by
      rw [← h2L, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (Lj1 * (3 : ℕ))
          ≤ (Real.exp 1) ^ (Lj1 * (3 : ℕ)) :=
            Real.rpow_le_rpow two_pos.le h2e (mul_nonneg hLpos.le (Nat.cast_nonneg 3))
        _ = Real.exp (3 * Lj1) := by rw [← Real.exp_mul]; congr 1; push_cast; ring
    calc β * Lj1 ≤ 10 * Lj ^ 3 := h1
      _ ≤ Real.exp Lj1 * Real.exp (3 * Lj1) :=
          mul_le_mul h10 hcube (pow_nonneg hLj_pos.le 3) (by positivity)
      _ = Real.exp (4 * Lj1) := by rw [← Real.exp_add]; congr 1; ring
  have hcomp : β * Lj1 ≤ Real.exp (δ ^ 2 * (n_pre - b_pre) / (2 * β)) :=
    hβL_le.trans (Real.exp_le_exp.mpr (h4L_le.trans hexp_lo))
  rw [Real.exp_neg, le_div_iff₀ hLpos, mul_right_comm, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
  exact hcomp

private theorem multiround_coinflip_bias_bound {m ℓ : ℕ}
    (nTarget sTarget : Fin (m + 1) → ℕ)
    (A₀ : Assembly ℓ (nTarget 0) (sTarget 0))
    (step : ∀ j : Fin m, Assembly ℓ (nTarget j.castSucc) (sTarget j.castSucc) →
      (Fin ℓ → Bool) → Assembly ℓ (nTarget j.succ) (sTarget j.succ))
    (hnLast : 1 ≤ nTarget (Fin.last m)) (hsLast : 1 ≤ sTarget (Fin.last m))
    (B : Finset (Fin ℓ)) (bTarget : Fin (m + 1) → ℝ) (fail : Fin m → ℝ)
    (hfail_nn : ∀ j : Fin m, 0 ≤ fail j)
    (hA0_good : A₀.IsGood B (bTarget 0))
    (hstep_fail :
      ∀ (j : Fin m) (A : Assembly ℓ (nTarget j.castSucc) (sTarget j.castSucc)),
        A.IsGood B (bTarget j.castSucc) →
        ∀ (adv : (↥Bᶜ → Bool) → (↥B → Bool)),
          (𝔼 y : ↥Bᶜ → Bool,
            Set.indicator
              {y | ¬(step j A
                (fun p => if h : p ∈ B then adv y ⟨p, h⟩ else y ⟨p, mem_compl.mpr h⟩)).IsGood B
                (bTarget j.succ)}
              (fun _ => (1 : ℝ)) y) ≤ fail j)
    (σ : Strategy (m + 1) ℓ (fun _ => 1) B)
    (hbn_nn : 0 ≤ bTarget (Fin.last m)) :
    let run : ∀ j : Fin (m + 1), Transcript m ℓ (fun _ => 1) →
        Assembly ℓ (nTarget j) (sTarget j) :=
      fun j t => Fin.induction A₀ (fun i prev => step i prev (fun p => t i p 0)) j
    let π : UniformProtocol (m + 1) ℓ 1 Bool := fun t =>
      (run (Fin.last m) (fun i => t i.castSucc)).resilientCoinFlip hnLast hsLast
        (fun p => t (Fin.last m) p 0)
    |execProb π B σ {true} - 1 / 2| ≤
      (3 * 10 ^ 6 : ℝ) * bTarget (Fin.last m) *
          (Real.logb 2 (Nat.cast (nTarget (Fin.last m)) : ℝ)) ^ 2 /
        (Nat.cast (nTarget (Fin.last m)) : ℝ) +
      (2 ^ 60 : ℝ) * (Nat.cast (nTarget (Fin.last m)) : ℝ) ^ (-(0.99 : ℝ)) +
      ∑ j : Fin m, fail j := by
  classical
  intro run π
  let eGood := splitLastGoodTranscript m ℓ B
  let σ' := prefixStrategy σ
  have hfail_m := multiround_adaptive_failure_bound m ℓ nTarget sTarget
    A₀ step B bTarget fail hfail_nn hA0_good hstep_fail σ'
  have hrun_split (α' : GoodTranscript m ℓ (fun _ => 1) B) (y : ↥Bᶜ → Bool) :
      run (Fin.last m) (fun i => mergeTranscript B σ (eGood.symm (α', y)) i.castSucc) =
        run (Fin.last m) (mergeTranscript B σ' α') := by
    congr 1; funext i
    exact mergeTranscript_splitLast_castSucc σ α' y i
  set err_good : ℝ :=
    (3 * 10 ^ 6 : ℝ) * bTarget (Fin.last m) *
        (Real.logb 2 (Nat.cast (nTarget (Fin.last m)) : ℝ)) ^ 2 /
      (Nat.cast (nTarget (Fin.last m)) : ℝ) +
    (2 ^ 60 : ℝ) * (Nat.cast (nTarget (Fin.last m)) : ℝ) ^ (-(0.99 : ℝ))
  have herr_nn : 0 ≤ err_good := by
    dsimp only [err_good]
    have : 0 ≤ (Nat.cast (nTarget (Fin.last m)) : ℝ) ^ (-(0.99 : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  have hexp_split :
      execProb π B σ {true} - 1 / 2 =
      𝔼 α' : GoodTranscript m ℓ (fun _ => 1) B,
        ((𝔼 y : ↥Bᶜ → Bool,
          if (run (Fin.last m) (mergeTranscript B σ' α')).resilientCoinFlip hnLast hsLast
            (fun p => if h : p ∈ B then
              σ (Fin.last m) (fun r => eGood.symm (α', y) r.1) ⟨p, h⟩ 0
            else y ⟨p, mem_compl.mpr h⟩) = true
          then (1 : ℝ) else 0) - 1 / 2) := by
    rw [execProb_eq_expect, expect_sub_distrib, Fintype.expect_const]
    congr 1
    rw [Fintype.expect_equiv eGood _
      (fun p => if exec π B σ (eGood.symm p) ∈ ({true} : Set Bool) then (1 : ℝ) else 0)
      (fun α => by rw [eGood.symm_apply_apply]),
      Fintype.expect_prod_type]
    refine expect_congr rfl fun α' _ => expect_congr rfl fun y _ => ?_
    rw [exec_apply_of_mergeTranscript_eq _ _ _ _ rfl]
    simp only [Set.mem_singleton_iff, π, hrun_split α' y]
    congr 3; funext p
    by_cases hp : p ∈ B
    · rw [mergeTranscript_apply_of_mem _ _ _ hp]
      simp only [hp, ↓reduceDIte]
    · rw [mergeTranscript_apply_of_notMem _ _ _ hp]
      simp only [hp, ↓reduceDIte, eGood, splitLastGoodTranscript_symm_last]
  rw [hexp_split]
  have htri :
      |𝔼 α' : GoodTranscript m ℓ (fun _ => 1) B,
        ((𝔼 y : ↥Bᶜ → Bool,
          if (run (Fin.last m) (mergeTranscript B σ' α')).resilientCoinFlip hnLast hsLast
            (fun p => if h : p ∈ B then
              σ (Fin.last m) (fun r => eGood.symm (α', y) r.1) ⟨p, h⟩ 0
            else y ⟨p, mem_compl.mpr h⟩) = true
          then (1 : ℝ) else 0) - 1 / 2)| ≤
      𝔼 α' : GoodTranscript m ℓ (fun _ => 1) B,
        |(𝔼 y : ↥Bᶜ → Bool,
          if (run (Fin.last m) (mergeTranscript B σ' α')).resilientCoinFlip hnLast hsLast
            (fun p => if h : p ∈ B then
              σ (Fin.last m) (fun r => eGood.symm (α', y) r.1) ⟨p, h⟩ 0
            else y ⟨p, mem_compl.mpr h⟩) = true
          then (1 : ℝ) else 0) - 1 / 2| := by
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, abs_div,
      abs_of_pos (show (0 : ℝ) < (Fintype.card (GoodTranscript m ℓ (fun _ => 1) B) : ℝ) from
        Nat.cast_pos.mpr Fintype.card_pos)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  have hpt (α' : GoodTranscript m ℓ (fun _ => 1) B) :
      |(𝔼 y : ↥Bᶜ → Bool,
        if (run (Fin.last m) (mergeTranscript B σ' α')).resilientCoinFlip hnLast hsLast
          (fun p => if h : p ∈ B then
            σ (Fin.last m) (fun r => eGood.symm (α', y) r.1) ⟨p, h⟩ 0
          else y ⟨p, mem_compl.mpr h⟩) = true
        then (1 : ℝ) else 0) - 1 / 2| ≤
      err_good +
        if ¬(run (Fin.last m) (mergeTranscript B σ' α')).IsGood B (bTarget (Fin.last m))
        then (1 : ℝ) else 0 := by
    by_cases hgood :
        (run (Fin.last m) (mergeTranscript B σ' α')).IsGood B (bTarget (Fin.last m))
    · rw [ite_eq_right (not_not.mpr hgood), add_zero]
      let adv : (↥Bᶜ → Bool) → (↥B → Bool) := fun y p =>
        σ (Fin.last m) (fun r => eGood.symm (α', y) r.1) p 0
      exact assembly_resilient_coin_flip
        (run (Fin.last m) (mergeTranscript B σ' α')) hnLast hsLast hgood adv
    · rw [ite_eq_left hgood]
      have habs1 := abs_expect_ite_bool_sub_half_le_one (fun y : ↥Bᶜ → Bool =>
        (run (Fin.last m) (mergeTranscript B σ' α')).resilientCoinFlip hnLast hsLast
          (fun p => if h : p ∈ B then
            σ (Fin.last m) (fun r => eGood.symm (α', y) r.1) ⟨p, h⟩ 0
          else y ⟨p, mem_compl.mpr h⟩))
      linarith only [habs1, herr_nn]
  have hexp := expect_le_expect fun α' (_ : α' ∈ univ) => hpt α'
  rw [expect_add_distrib, Fintype.expect_const] at hexp
  have hfail_m' : (𝔼 α' : GoodTranscript m ℓ (fun _ => 1) B,
      if ¬(run (Fin.last m) (mergeTranscript B σ' α')).IsGood B (bTarget (Fin.last m))
      then (1 : ℝ) else 0) ≤ ∑ j : Fin m, fail j := by
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using hfail_m
  linarith only [htri, hexp, hfail_m']

/-- **Explicit `k`-round 1-bit-per-round coin flipping protocol** (`thm: construct protocol`,
`sections/constructions.tex:11-14`): for universal constant `C = 2 ^ 64`, for every `k ≥ 2` and
`ℓ` with `0 < log₂^(k)(ℓ)`, there exists a `k`-round 1-bit-per-round protocol `π` over `ℓ`
players (independent of `γ` and `B`) such that for every `0 < γ < 1 / 2`, every coalition `B` of
size at most `γ * ℓ / (log₂ ℓ * (log₂^(k) ℓ)²)`, and every adaptive strategy `σ`,
`|Pr[π|_{B, σ} = true] - 1 / 2| ≤ C * (γ + (log₂^(k - 1) ℓ)^(-0.2))`. -/
theorem construct_protocol :
    ∃ C : ℝ, 0 < C ∧ ∀ {k ℓ : ℕ}, 2 ≤ k → 0 < iterLogReal k (ℓ : ℝ) →
      ∃ π : UniformProtocol k ℓ 1 Bool,
        ∀ {γ : ℝ}, 0 < γ → γ < 1 / 2 →
          ∀ (B : Finset (Fin ℓ)),
            (#B : ℝ) ≤ γ * (ℓ : ℝ) / (Real.logb 2 (ℓ : ℝ) * (iterLogReal k (ℓ : ℝ)) ^ 2) →
            ∀ (σ : Strategy k ℓ (fun _ => 1) B),
              |execProb π B σ {true} - 1 / 2| ≤
                C * (γ + iterLogReal (k - 1) (ℓ : ℝ) ^ (-(0.2 : ℝ))) := by
  refine ⟨2 ^ 64, by positivity, fun {k ℓ} hk hLk_pos => ?_⟩
  have hLk1_gt1 : 1 < iterLogReal (k - 1) (ℓ : ℝ) := by
    have h1 : k = (k - 1) + 1 := by omega
    rw [h1] at hLk_pos
    exact one_lt_of_iterLogReal_succ_pos hLk_pos
  have hLk1_pos : 0 < iterLogReal (k - 1) (ℓ : ℝ) := by linarith
  by_cases hsmall : iterLogReal (k - 1) (ℓ : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ)
  · refine ⟨fun _ => false, fun {γ} hγ0 _ B _ σ => ?_⟩
    have h0 : execProb (fun _ : Transcript k ℓ (fun _ => 1) => false) B σ {true} = 0 := by
      rw [execProb_eq_expect]
      simp [exec_const]
    rw [h0, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hpow : (2 : ℝ) ^ (-(20 : ℝ)) ≤ iterLogReal (k - 1) (ℓ : ℝ) ^ (-(0.2 : ℝ)) := by
      calc (2 : ℝ) ^ (-(20 : ℝ)) = ((2 : ℝ) ^ (100 : ℕ)) ^ (-(0.2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
        _ ≤ iterLogReal (k - 1) (ℓ : ℝ) ^ (-(0.2 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg hLk1_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hLk1_pos _)
              (Real.rpow_le_rpow hLk1_pos.le hsmall (by norm_num))
    have h20 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) * (2 : ℝ) ^ (-(20 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      have : ((64 : ℕ) : ℝ) + -20 = (44 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]; norm_num
    have h1 : (2 : ℝ) ^ (64 : ℕ) * (2 : ℝ) ^ (-(20 : ℝ)) ≤
        (2 : ℝ) ^ (64 : ℕ) * (γ + iterLogReal (k - 1) (ℓ : ℝ) ^ (-(0.2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · push Not at hsmall
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    simp only [Nat.add_sub_cancel] at hLk1_gt1 hLk1_pos hsmall ⊢
    let L (j : ℕ) : ℝ := iterLogReal j (ℓ : ℝ)
    have hL_ge (j : ℕ) (hj : j ≤ m) : (2 : ℝ) ^ (100 : ℕ) < L j :=
      hsmall.trans_le (iterLogReal_anti (Nat.cast_nonneg ℓ) hj)
    have hL_ge30 (j : ℕ) (hj : j ≤ m) : (10 ^ 30 : ℝ) ≤ L j := by
      have h1 := hL_ge j hj
      have h2 : (10 ^ 30 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
      linarith only [h1, h2]
    have hL_gt1 (j : ℕ) (hj : j ≤ m) : 1 < L j := by
      have := hL_ge30 j hj; linarith only [this]
    have hL_pos (j : ℕ) (hj : j ≤ m) : 0 < L j := by linarith only [hL_gt1 j hj]
    have hL_succ_eq (j : ℕ) (hj : j ≤ m) : L (j + 1) = Real.logb 2 (L j) :=
      iterLogReal_succ_of_one_lt (hL_gt1 j hj)
    have h2L (j : ℕ) (hj : j ≤ m) : (2 : ℝ) ^ (L (j + 1)) = L j := by
      have hpos : 0 < L (j + 1) := by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact hLk_pos
        · exact hL_pos (j + 1) hlt
      exact two_rpow_iterLogReal_succ hpos
    have hLm1_ge : (100 : ℝ) < L (m + 1) := by
      rw [hL_succ_eq m le_rfl]
      calc (100 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (100 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
        _ < Real.logb 2 (L m) := Real.logb_lt_logb one_lt_two (by positivity) hsmall
    have hL0 : L 0 = (ℓ : ℝ) := iterLogReal_zero _
    have hL1 : L 1 = Real.logb 2 (ℓ : ℝ) := by rw [hL_succ_eq 0 (by omega), hL0]
    let sTarget (j : Fin (m + 1)) : ℕ :=
      if j.1 = 0 then 1 else Nat.ceil (4 * L j.1)
    let stepParams : ∀ j : ℕ, ℕ → ℕ × ℕ := fun j n_prev =>
      let s_next := Nat.ceil (4 * L (j + 1))
      let n_pre :=
        if j = 0 then n_prev / s_next
        else n_prev * (Nat.ceil (4 * L j) / s_next)
      let m_bin := Nat.ceil (Real.logb 2 ((n_pre : ℝ) / (L (j + 1)) ^ 2))
      (n_pre / 2 ^ m_bin, m_bin)
    let nTargetNat : ℕ → ℕ := Nat.rec ℓ (fun j prev => (stepParams j prev).1)
    have hnTarget_zero : nTargetNat 0 = ℓ := rfl
    have hnTarget_succ (j : ℕ) : nTargetNat (j + 1) = (stepParams j (nTargetNat j)).1 := rfl
    let nTarget (j : Fin (m + 1)) : ℕ := nTargetNat j.1
    let mBin (j : Fin m) : ℕ := (stepParams j.1 (nTargetNat j.1)).2
    have hsTarget_bounds (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
        4 * L j ≤ (Nat.ceil (4 * L j) : ℝ) ∧ (Nat.ceil (4 * L j) : ℝ) ≤ 5 * L j := by
      have hLge := hL_ge30 j hjm
      exact ⟨Nat.le_ceil _,
        (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [hLge])⟩
    have hL_big_pow (j : ℕ) (hj : j + 1 ≤ m) : (10 ^ 20 : ℝ) * (L (j + 1)) ^ 4 ≤ L j := by
      have hLge := hL_ge30 (j + 1) hj
      have h1 : (L (j + 1)) ^ 5 / (48 * 100) ≤ L j := by
        have hhalf := cube_div_48_le_two_rpow (x := L (j + 1) / 2) (by positivity)
        have hsq := pow_le_pow_left₀ (by positivity) hhalf 2
        have h2sq : ((2 : ℝ) ^ (L (j + 1) / 2)) ^ 2 = L j := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
          have : L (j + 1) / 2 * (2 : ℕ) = L (j + 1) := by push_cast; ring
          rw [this, h2L j (by omega)]
        rw [h2sq] at hsq
        have hnum : (L (j + 1)) ^ 5 / (48 * 100) ≤ ((L (j + 1) / 2) ^ 3 / 48) ^ 2 := by
          have heq : ((L (j + 1) / 2) ^ 3 / 48) ^ 2 =
              (L (j + 1)) ^ 5 * (L (j + 1) / (64 * 48 * 48)) := by ring
          rw [heq]
          have hfac : (1 : ℝ) / (48 * 100) ≤ L (j + 1) / (64 * 48 * 48) := by
            rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hLge]
          have h5 : 0 ≤ (L (j + 1)) ^ 5 := pow_nonneg (hL_pos (j + 1) hj).le 5
          nlinarith only [hfac, h5]
        exact hnum.trans hsq
      have h4 : 0 ≤ (L (j + 1)) ^ 4 := pow_nonneg (hL_pos (j + 1) hj).le 4
      have h5eq : (L (j + 1)) ^ 5 = L (j + 1) * (L (j + 1)) ^ 4 := by ring
      nlinarith only [h1, hLge, h4, h5eq]
    -- Size invariants for `nTargetNat j` and `n_pre` for every `1 ≤ j ≤ m`.
    have hnTarget_inv : ∀ j : ℕ, 1 ≤ j → j ≤ m →
        ((L j) ^ 2 / 8 ≤ (Nat.cast (nTargetNat j) : ℝ) ∧
          (Nat.cast (nTargetNat j) : ℝ) ≤ (L j) ^ 2) ∧
        4 * (L j) ^ 2 ≤
          ((if j - 1 = 0 then nTargetNat (j - 1) / Nat.ceil (4 * L j)
            else nTargetNat (j - 1) * (Nat.ceil (4 * L (j -
              1)) / Nat.ceil (4 * L j)) : ℕ) : ℝ) := by
      intro j
      induction j with
      | zero => intro h0; omega
      | succ j ih =>
        intro _ hjm
        simp only [Nat.add_sub_cancel]
        set s_next := Nat.ceil (4 * L (j + 1))
        set n_pre :=
          if j = 0 then nTargetNat j / s_next
          else nTargetNat j * (Nat.ceil (4 * L j) / s_next)
        set m_bin := Nat.ceil (Real.logb 2 ((n_pre : ℝ) / (L (j + 1)) ^ 2))
        have hLge := hL_ge30 (j + 1) hjm
        have hs_b := hsTarget_bounds (j + 1) (by omega) hjm
        have hnpre_lo : 4 * (L (j + 1)) ^ 2 ≤ (n_pre : ℝ) := by
          by_cases hj0 : j = 0
          · subst hj0
            simp only [n_pre, ↓reduceIte, hnTarget_zero, zero_add]
            have hbig := hL_big_pow 0 hjm
            rw [hL0] at hbig
            have h1 : (ℓ : ℝ) / (s_next : ℝ) - 1 ≤ ((ℓ / s_next : ℕ) : ℝ) := by
              have hdiv := Nat.div_add_mod ℓ s_next
              have hmod := Nat.mod_lt ℓ (by
                have : (1 : ℝ) ≤ (s_next : ℝ) := by linarith only [hs_b.1, hLge]
                exact_mod_cast this)
              have hnat : ℓ ≤ s_next * (ℓ / s_next) + s_next := by omega
              have hreal : (ℓ : ℝ) ≤ (s_next : ℝ) * ((ℓ / s_next : ℕ) : ℝ) + (s_next : ℝ) := by
                exact_mod_cast hnat
              rw [sub_le_iff_le_add, div_le_iff₀ (by linarith only [hs_b.1, hLge])]
              linarith only [hreal]
            have h2 : 4 * (L 1) ^ 2 + 1 ≤ (ℓ : ℝ) / (s_next : ℝ) := by
              rw [le_div_iff₀ (by linarith only [hs_b.1, hLge])]
              have h3 : (4 * (L 1) ^ 2 + 1) * (s_next : ℝ) ≤ (4 * (L 1) ^ 2 + 1) * (5 * L 1) :=
                mul_le_mul_of_nonneg_left hs_b.2 (by positivity)
              have hL1_2 : (1 : ℝ) ≤ (L 1) ^ 2 := by nlinarith only [hLge]
              have hL1_3 : (1 : ℝ) ≤ (L 1) ^ 3 := by nlinarith only [hLge, hL1_2]
              have h4 : (4 * (L 1) ^ 2 + 1) * (5 * L 1) ≤ (10 ^ 20 : ℝ) * (L 1) ^ 4 := by
                nlinarith only [hLge, hL1_2, hL1_3]
              linarith only [h3, h4, hbig]
            linarith only [h1, h2]
          · have hprev := (ih (by omega) (by omega)).1
            simp only [n_pre, hj0, ↓reduceIte]
            have hsb_j := hsTarget_bounds j (by omega) (by omega)
            have hbig := hL_big_pow j hjm
            have hL3 : (1 : ℝ) ≤ (L (j + 1)) ^ 3 := by
              have h2 : (1 : ℝ) ≤ (L (j + 1)) ^ 2 := by nlinarith only [hLge]
              nlinarith only [hLge, h2]
            have hratio : 1 ≤ Nat.ceil (4 * L j) / s_next := by
              refine (Nat.le_div_iff_mul_le (by
                have : (1 : ℝ) ≤ (s_next : ℝ) := by linarith only [hs_b.1, hLge]
                exact_mod_cast this)).mpr ?_
              rw [one_mul]
              have : (s_next : ℝ) ≤ (Nat.ceil (4 * L j) : ℝ) := by
                nlinarith only [hs_b.2, hsb_j.1, hbig, hL3, hLge]
              exact_mod_cast this
            have h1 : (L j) ^ 2 / 8 ≤
                (Nat.cast (nTargetNat j) : ℝ) * ((Nat.ceil (4 * L j) / s_next : ℕ) : ℝ) := by
              have h1' : (1 : ℝ) ≤ ((Nat.ceil (4 * L j) / s_next : ℕ) : ℝ) := by
                exact_mod_cast hratio
              nlinarith only [hprev.1, h1']
            have h4 : 10 * L (j + 1) ≤ L j := by nlinarith only [hbig, hL3, hLge]
            have h2 : 4 * (L (j + 1)) ^ 2 ≤ (L j) ^ 2 / 8 := by nlinarith only [h4, hLge]
            push_cast; linarith only [h1, h2]
        have hpow_lo : (n_pre : ℝ) / (L (j + 1)) ^ 2 ≤ (2 : ℝ) ^ m_bin := by
          have h1 : Real.logb 2 ((n_pre : ℝ) / (L (j + 1)) ^ 2) ≤ (m_bin : ℝ) := Nat.le_ceil _
          calc (n_pre : ℝ) / (L (j + 1)) ^ 2
              = (2 : ℝ) ^ Real.logb 2 ((n_pre : ℝ) / (L (j + 1)) ^ 2) :=
                (Real.rpow_logb two_pos one_lt_two.ne'
                  (div_pos (by nlinarith only [hnpre_lo, hLge]) (pow_pos (hL_pos (j +
                    1) hjm) 2))).symm
            _ ≤ (2 : ℝ) ^ (m_bin : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two h1
            _ = (2 : ℝ) ^ m_bin := Real.rpow_natCast 2 m_bin
        have hpow_hi : (2 : ℝ) ^ m_bin < 2 * ((n_pre : ℝ) / (L (j + 1)) ^ 2) := by
          have hlog_nn : 0 ≤ Real.logb 2 ((n_pre : ℝ) / (L (j + 1)) ^ 2) :=
            Real.logb_nonneg one_lt_two
              (by rw [one_le_div (pow_pos (hL_pos (j + 1) hjm) 2)]; nlinarith only [hnpre_lo, hLge])
          have h1 : (m_bin : ℝ) < Real.logb 2 ((n_pre : ℝ) / (L (j + 1)) ^ 2) + 1 :=
            Nat.ceil_lt_add_one hlog_nn
          calc (2 : ℝ) ^ m_bin = (2 : ℝ) ^ (m_bin : ℝ) := (Real.rpow_natCast 2 m_bin).symm
            _ < (2 : ℝ) ^ (Real.logb 2 ((n_pre : ℝ) / (L (j + 1)) ^ 2) + 1) :=
                Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
            _ = 2 * ((n_pre : ℝ) / (L (j + 1)) ^ 2) := by
                rw [Real.rpow_add two_pos, Real.rpow_one,
                  Real.rpow_logb two_pos one_lt_two.ne'
                    (div_pos (by nlinarith only [hnpre_lo, hLge])
                      (pow_pos (hL_pos (j + 1) hjm) 2)), mul_comm]
        have hnext_eq : nTargetNat (j + 1) = n_pre / 2 ^ m_bin := rfl
        rw [hnext_eq]
        refine ⟨⟨?_, ?_⟩, hnpre_lo⟩
        · have hdiv_lo : (n_pre : ℝ) / (2 : ℝ) ^ m_bin - 1 ≤ ((n_pre / 2 ^ m_bin : ℕ) : ℝ) := by
            have hnat : n_pre ≤ 2 ^ m_bin * (n_pre / 2 ^ m_bin) + 2 ^ m_bin := by
              have := Nat.div_add_mod n_pre (2 ^ m_bin)
              have := Nat.mod_lt n_pre (Nat.one_le_two_pow : 0 < 2 ^ m_bin)
              omega
            have hreal : (n_pre : ℝ) ≤
                (2 : ℝ) ^ m_bin * ((n_pre / 2 ^ m_bin : ℕ) : ℝ) + (2 : ℝ) ^ m_bin := by
              exact_mod_cast hnat
            rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
            linarith only [hreal]
          have hhalf : (L (j + 1)) ^ 2 / 2 ≤ (n_pre : ℝ) / (2 : ℝ) ^ m_bin := by
            rw [div_le_div_iff₀ two_pos (by positivity)]
            have h2 := mul_lt_mul_of_pos_right hpow_hi (pow_pos (hL_pos (j + 1) hjm) 2)
            have heq : 2 * ((n_pre : ℝ) / (L (j + 1)) ^ 2) * (L (j + 1)) ^ 2 = 2 * (n_pre : ℝ) := by
              field_simp [(hL_pos (j + 1) hjm).ne']
            linarith only [h2, heq]
          nlinarith only [hdiv_lo, hhalf, hLge]
        · have hdiv_hi : ((n_pre / 2 ^ m_bin : ℕ) : ℝ) ≤ (n_pre : ℝ) / (2 : ℝ) ^ m_bin := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self n_pre (2 ^ m_bin)
          have hle : (n_pre : ℝ) / (2 : ℝ) ^ m_bin ≤ (L (j + 1)) ^ 2 := by
            rw [div_le_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_right hpow_lo (pow_nonneg (hL_pos (j + 1) hjm).le 2)
            rwa [div_mul_cancel₀ _ (pow_pos (hL_pos (j + 1) hjm) 2).ne', mul_comm] at this
          exact hdiv_hi.trans hle
    have hnpre_hi_all (j : Fin m) :
        ((if j.1 = 0 then nTargetNat j.1 / Nat.ceil (4 * L (j.1 + 1))
          else nTargetNat j.1 * (Nat.ceil (4 * L j.1) / Nat.ceil (4 * L (j.1 + 1))) : ℕ) : ℝ) ≤
          5 * (L j.1) ^ 3 := by
      set s_next := Nat.ceil (4 * L (j.1 + 1))
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, hnTarget_zero]
        have h1 : ((ℓ / s_next : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
          exact_mod_cast Nat.div_le_self ℓ s_next
        rw [hL0]
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by
          have := hL_gt1 0 (by omega); rw [hL0] at this; linarith only [this]
        have hℓsq : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith only [hℓ1]
        have hℓ3 : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 3 := by nlinarith only [hℓ1, hℓsq]
        linarith only [h1, hℓ3, hℓ1]
      · simp only [hj0, ↓reduceIte]
        have hprev := (hnTarget_inv j.1 (by omega) (by omega)).1
        have hsb_j := hsTarget_bounds j.1 (by omega) (by omega)
        have hdiv : ((Nat.ceil (4 * L j.1) / s_next : ℕ) : ℝ) ≤ (Nat.ceil (4 * L j.1) : ℝ) := by
          exact_mod_cast Nat.div_le_self _ _
        push_cast
        have hmul := mul_le_mul hprev.2 (hdiv.trans hsb_j.2) (Nat.cast_nonneg _) (by positivity)
        nlinarith only [hmul]
    have hmBin_le (j : Fin m) : mBin j ≤ sTarget j.succ := by
      have hj1 : j.1 + 1 ≤ m := j.isLt
      have hLge := hL_ge30 (j.1 + 1) hj1
      set s_next := Nat.ceil (4 * L (j.1 + 1))
      set n_pre :=
        if j.1 = 0 then nTargetNat j.1 / s_next
        else nTargetNat j.1 * (Nat.ceil (4 * L j.1) / s_next)
      have hnpre_hi : (n_pre : ℝ) ≤ 5 * (L j.1) ^ 3 := hnpre_hi_all j
      have hnpre_lo : 4 * (L (j.1 + 1)) ^ 2 ≤ (n_pre : ℝ) := by
        simpa [n_pre, s_next] using (hnTarget_inv (j.1 + 1) (by omega) hj1).2
      have hlog_le : Real.logb 2 ((n_pre : ℝ) / (L (j.1 + 1)) ^ 2) ≤ 4 * L (j.1 + 1) := by
        have hratio : (n_pre : ℝ) / (L (j.1 + 1)) ^ 2 ≤ (L j.1) ^ 4 := by
          rw [div_le_iff₀ (pow_pos (hL_pos (j.1 + 1) hj1) 2)]
          have hL_ge_j : (10 ^ 30 : ℝ) ≤ L j.1 := hL_ge30 j.1 (by omega)
          have h3 : 0 ≤ (L j.1) ^ 3 := by positivity
          have h2 : (1 : ℝ) ≤ (L (j.1 + 1)) ^ 2 := by nlinarith only [hLge]
          have h1 : 5 * (L j.1) ^ 3 ≤ (L j.1) ^ 4 := by
            have h4eq : (L j.1) ^ 4 = L j.1 * (L j.1) ^ 3 := by ring
            nlinarith only [hL_ge_j, h3, h4eq]
          have h4nn : 0 ≤ (L j.1) ^ 4 := by positivity
          nlinarith only [hnpre_hi, h1, h4nn, h2]
        have hpos : 0 < (n_pre : ℝ) := by nlinarith only [hnpre_lo, hLge]
        calc Real.logb 2 ((n_pre : ℝ) / (L (j.1 + 1)) ^ 2)
            ≤ Real.logb 2 ((L j.1) ^ (4 : ℕ)) :=
              Real.logb_le_logb_of_le one_lt_two
                (div_pos hpos (pow_pos (hL_pos (j.1 + 1) hj1) 2)) hratio
          _ = 4 * Real.logb 2 (L j.1) := by rw [Real.logb_pow]; push_cast; ring
          _ = 4 * L (j.1 + 1) := by rw [hL_succ_eq j.1 (by omega)]
      have hceil_le : Nat.ceil (Real.logb 2 ((n_pre : ℝ) / (L (j.1 + 1)) ^ 2)) ≤ s_next :=
        Nat.ceil_mono hlog_le
      dsimp only [mBin, stepParams, sTarget]
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      exact hceil_le
    have hsplit_le (j : Fin m) (hj : j.1 ≠ 0) :
        (Nat.ceil (4 * L j.1) / Nat.ceil (4 * L (j.1 + 1))) * Nat.ceil (4 * L (j.1 + 1)) ≤
          sTarget j.castSucc := by
      simp only [sTarget, Fin.val_castSucc, hj, ↓reduceIte]
      exact Nat.div_mul_le_self _ _
    have hs_pos (j : Fin (m + 1)) : 1 ≤ sTarget j := by
      dsimp only [sTarget]
      split_ifs with h0
      · exact le_rfl
      · have hsb := hsTarget_bounds j.1 (by omega) (Nat.lt_succ_iff.mp j.isLt)
        have hL1' := hL_gt1 j.1 (Nat.lt_succ_iff.mp j.isLt)
        have : (1 : ℝ) ≤ (Nat.ceil (4 * L j.1) : ℝ) := by linarith only [hsb.1, hL1']
        exact_mod_cast this
    let step : ∀ j : Fin m, Assembly ℓ (nTarget j.castSucc) (sTarget j.castSucc) →
        (Fin ℓ → Bool) → Assembly ℓ (nTarget j.succ) (sTarget j.succ) := fun j A x =>
      if hj : j.1 = 0 then
        have hEqN : nTarget j.castSucc = ℓ := by
          dsimp only [nTarget]; simp only [Fin.val_castSucc, hj, hnTarget_zero]
        have hEqS : sTarget j.castSucc = 1 := by
          dsimp only [sTarget]; simp only [Fin.val_castSucc, hj, ↓reduceIte]
        have hEqS' : 1 * Nat.ceil (4 * L (j.1 + 1)) = sTarget j.succ := by simp [sTarget]
        let A0 : Assembly ℓ ℓ 1 := A.cast hEqN hEqS
        let Agrp := A0.group (Nat.ceil (4 * L (j.1 + 1))) (by simpa [sTarget] using hs_pos j.succ)
        let Agrp' : Assembly ℓ (ℓ / Nat.ceil (4 * L (j.1 + 1))) (sTarget j.succ) :=
          Agrp.cast rfl hEqS'
        have hEqNext : (ℓ / Nat.ceil (4 * L (j.1 + 1))) / 2 ^ mBin j = nTarget j.succ := by
          dsimp only [nTarget, mBin, Fin.val_succ]
          rw [hnTarget_succ]
          simp only [stepParams, hj, ↓reduceIte, hnTarget_zero]
        (Agrp'.lightestBin (mBin j) (hmBin_le j) x).cast hEqNext rfl
      else
        let t := Nat.ceil (4 * L j.1) / Nat.ceil (4 * L (j.1 + 1))
        let Aspl := A.split t (Nat.ceil (4 * L (j.1 + 1))) (hsplit_le j hj)
        have hEqS' : Nat.ceil (4 * L (j.1 + 1)) = sTarget j.succ := by simp [sTarget]
        let Aspl' : Assembly ℓ (nTarget j.castSucc * t) (sTarget j.succ) := Aspl.cast rfl hEqS'
        have hEqNext : (nTarget j.castSucc * t) / 2 ^ mBin j = nTarget j.succ := by
          dsimp only [nTarget, mBin, Fin.val_succ, Fin.val_castSucc, t]
          rw [hnTarget_succ]
          simp only [stepParams, hj, ↓reduceIte]
        (Aspl'.lightestBin (mBin j) (hmBin_le j) x).cast hEqNext rfl
    have hnLast_pos : 1 ≤ nTarget (Fin.last m) := by
      have h := (hnTarget_inv m hm1 le_rfl).1.1
      have hLge := hL_ge30 m le_rfl
      have : (1 : ℝ) ≤ (Nat.cast (nTargetNat m) : ℝ) := by nlinarith only [h, hLge]
      exact_mod_cast this
    let run : ∀ j : Fin (m + 1), Transcript m ℓ (fun _ => 1) →
        Assembly ℓ (nTarget j) (sTarget j) :=
      fun j t => Fin.induction (Assembly.singleton ℓ)
        (fun i prev => step i prev (fun p => t i p 0)) j
    let π : UniformProtocol (m + 1) ℓ 1 Bool := fun t =>
      (run (Fin.last m) (fun i => t i.castSucc)).resilientCoinFlip hnLast_pos (hs_pos (Fin.last m))
        (fun p => t (Fin.last m) p 0)
    refine ⟨π, fun {γ} hγ0 hγ1 B hB σ => ?_⟩
    classical
    let bTarget (j : Fin (m + 1)) : ℝ :=
      if j.1 = 0 then γ * (ℓ : ℝ) / (L 1 * (L (m + 1)) ^ 2)
      else (Nat.cast (nTarget j) : ℝ) * (7 * (1 + 1 / L j.1) * γ / (L (m + 1)) ^ 2 +
        2 * (L j.1) ^ (-(0.25 : ℝ)))
    let fail (j : Fin m) : ℝ := 1 / L (j.1 + 1)
    have hfail_nn (j : Fin m) : 0 ≤ fail j :=
      div_nonneg zero_le_one (hL_pos (j.1 + 1) j.isLt).le
    have hA0_good : (Assembly.singleton ℓ).IsGood B (bTarget 0) := by
      refine Assembly.singleton_isGood ?_
      simpa [bTarget, hL1, L] using hB
    have hstep_fail : ∀ (j : Fin m) (A : Assembly ℓ (nTarget j.castSucc) (sTarget j.castSucc)),
        A.IsGood B (bTarget j.castSucc) →
        ∀ (adv : (↥Bᶜ → Bool) → (↥B → Bool)),
          (𝔼 y : ↥Bᶜ → Bool,
            Set.indicator
              {y | ¬(step j A
                (fun p => if h : p ∈ B then adv y ⟨p, h⟩ else y ⟨p, mem_compl.mpr h⟩)).IsGood B
                (bTarget j.succ)}
              (fun _ => (1 : ℝ)) y) ≤ fail j := by
      intro j A hA adv
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      have hj1 : j.1 + 1 ≤ m := j.isLt
      have hsb := hsTarget_bounds (j.1 + 1) (by omega) hj1
      have hLge := hL_ge30 (j.1 + 1) hj1
      have hLpos := hL_pos (j.1 + 1) hj1
      have hnNext := (hnTarget_inv (j.1 + 1) (by omega) hj1).1
      set s_next := Nat.ceil (4 * L (j.1 + 1))
      set n_pre :=
        if j.1 = 0 then nTargetNat j.1 / s_next
        else nTargetNat j.1 * (Nat.ceil (4 * L j.1) / s_next)
      set m_bin := mBin j
      set β : ℝ := (Nat.cast (2 ^ m_bin) : ℝ)
      set δ : ℝ := (L (j.1 + 1)) ^ (-(0.25 : ℝ))
      have hδ0 : 0 < δ := Real.rpow_pos_of_pos hLpos _
      have hβ_eq : β = (2 : ℝ) ^ m_bin := by dsimp [β]; push_cast; rfl
      have hβ_pos : 0 < β := by positivity
      have hnpre_lo : 4 * (L (j.1 + 1)) ^ 2 ≤ (n_pre : ℝ) := by
        simpa [n_pre, s_next] using (hnTarget_inv (j.1 + 1) (by omega) hj1).2
      have hnpre_pos : 0 < (n_pre : ℝ) := by nlinarith only [hnpre_lo, hLge]
      have hnpre_hi : (n_pre : ℝ) ≤ 5 * (L j.1) ^ 3 := hnpre_hi_all j
      have hnpre_div_hi :
          (n_pre : ℝ) / β ≤ (Nat.cast (nTarget j.succ) : ℝ) * (1 + 8 / (L (j.1 + 1)) ^ 2) := by
        have hEqNext : n_pre / 2 ^ m_bin = nTarget j.succ := rfl
        have hlt1 : (n_pre : ℝ) / β ≤ (Nat.cast (nTarget j.succ) : ℝ) + 1 := by
          rw [← hEqNext, div_le_iff₀ hβ_pos]
          have hnat : n_pre ≤ (n_pre / 2 ^ m_bin) * 2 ^ m_bin + 2 ^ m_bin := by
            have := Nat.div_add_mod n_pre (2 ^ m_bin)
            have := Nat.mod_lt n_pre (Nat.one_le_two_pow : 0 < 2 ^ m_bin)
            nlinarith
          have hreal : (n_pre : ℝ) ≤ ((n_pre / 2 ^ m_bin : ℕ) : ℝ) * β + β := by
            dsimp [β]; exact_mod_cast hnat
          linarith only [hreal]
        have h1 : (1 : ℝ) ≤ (Nat.cast (nTarget j.succ) : ℝ) * (8 / (L (j.1 + 1)) ^ 2) := by
          have : (L (j.1 + 1)) ^ 2 / 8 ≤ (Nat.cast (nTarget j.succ) : ℝ) := hnNext.1
          rw [mul_div_assoc', one_le_div (pow_pos hLpos 2)]
          linarith only [this]
        linarith only [hlt1, h1]
      have hβ_lt : β < 2 * ((n_pre : ℝ) / (L (j.1 + 1)) ^ 2) := by
        have hlog_nn : 0 ≤ Real.logb 2 ((n_pre : ℝ) / (L (j.1 + 1)) ^ 2) :=
          Real.logb_nonneg one_lt_two
            (by rw [one_le_div (pow_pos hLpos 2)]; nlinarith only [hnpre_lo, hLge])
        have h1 : (m_bin : ℝ) < Real.logb 2 ((n_pre : ℝ) / (L (j.1 + 1)) ^ 2) + 1 :=
          Nat.ceil_lt_add_one hlog_nn
        rw [hβ_eq, ← Real.rpow_natCast]
        calc (2 : ℝ) ^ (m_bin : ℝ)
            < (2 : ℝ) ^ (Real.logb 2 ((n_pre : ℝ) / (L (j.1 + 1)) ^ 2) + 1) :=
              Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
          _ = 2 * ((n_pre : ℝ) / (L (j.1 + 1)) ^ 2) := by
              rw [Real.rpow_add two_pos, Real.rpow_one,
                Real.rpow_logb two_pos one_lt_two.ne' (div_pos hnpre_pos (pow_pos hLpos 2)),
                mul_comm]
      have hnpre_div_lo : (L (j.1 + 1)) ^ 2 / 2 ≤ (n_pre : ℝ) / β := by
        rw [div_le_div_iff₀ two_pos hβ_pos]
        have h2 := mul_lt_mul_of_pos_right hβ_lt (pow_pos hLpos 2)
        have heq : 2 * ((n_pre : ℝ) / (L (j.1 + 1)) ^ 2) * (L (j.1 + 1)) ^ 2 = 2 * (n_pre : ℝ) := by
          field_simp [hLpos.ne']
        linarith only [h2, heq]
      -- Shared failure bound: given `b_pre ≤ n_pre / 2`, `β * exp(-δ²(n_pre - b_pre)/(2β)) ≤ 1 /
      -- L_{j+1}`.
      have hfail_exp : ∀ {b_pre : ℝ}, b_pre ≤ (n_pre : ℝ) / 2 →
          β * Real.exp (-(δ ^ 2 * ((n_pre : ℝ) - b_pre) / (2 * β))) ≤ fail j :=
        fun hb_half => construct_protocol_fail_exp hLge (h2L j.1 (by omega)) hnpre_pos hnpre_hi
          hβ_pos hβ_lt hnpre_div_lo hb_half
      have hb_succ : bTarget j.succ = (Nat.cast (nTarget j.succ) : ℝ) *
          (7 * (1 + 1 / L (j.1 + 1)) * γ / (L (m + 1)) ^ 2 + 2 * δ) := by
        dsimp only [bTarget, δ]
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      let mergeY (y : ↥Bᶜ → Bool) : Fin ℓ → Bool :=
        fun p => if h : p ∈ B then adv y ⟨p, h⟩ else y ⟨p, mem_compl.mpr h⟩
      by_cases hj0 : j.1 = 0
      · have hEqN : nTarget j.castSucc = ℓ := by
          dsimp only [nTarget]; simp only [Fin.val_castSucc, hj0, hnTarget_zero]
        have hEqS : sTarget j.castSucc = 1 := by
          dsimp only [sTarget]; simp only [Fin.val_castSucc, hj0, ↓reduceIte]
        have hEqS' : 1 * Nat.ceil (4 * L (j.1 + 1)) = sTarget j.succ := by simp [sTarget]
        have hEqNext : (ℓ / Nat.ceil (4 * L (j.1 + 1))) / 2 ^ mBin j = nTarget j.succ := by
          dsimp only [nTarget, mBin, Fin.val_succ]
          rw [hnTarget_succ]
          simp only [stepParams, hj0, ↓reduceIte, hnTarget_zero]
        let A0 : Assembly ℓ ℓ 1 := A.cast hEqN hEqS
        let Agrp := A0.group (Nat.ceil (4 * L (j.1 + 1))) (by simpa [sTarget] using hs_pos j.succ)
        let Agrp' : Assembly ℓ (ℓ / Nat.ceil (4 * L (j.1 + 1))) (sTarget j.succ) :=
          Agrp.cast rfl hEqS'
        have hnpre_eq : ℓ / Nat.ceil (4 * L (j.1 + 1)) = n_pre := by
          simp [n_pre, s_next, hj0, nTargetNat]
        have hAgrp_good : Agrp'.IsGood B (bTarget 0) := by
          rw [Assembly.cast_isGood]
          refine assembly_grouping A0 _ _ ?_
          rw [Assembly.cast_isGood]
          have hjzero : j.castSucc = 0 := Fin.ext hj0
          simpa [hjzero] using hA
        have hℓ_le : (ℓ : ℝ) / L 1 ≤ 6 * (n_pre : ℝ) := by
          have hbig := hL_big_pow 0 (by omega)
          rw [hL0] at hbig
          have hs1 := hsTarget_bounds 1 (by omega) (by omega)
          have hL1ge := hL_ge30 1 (by omega)
          have hsn_eq : s_next = Nat.ceil (4 * L 1) := by simp [s_next, hj0]
          have hnpre_0 : n_pre = ℓ / Nat.ceil (4 * L 1) := by
            simp [n_pre, s_next, hj0, nTargetNat]
          have hdiv_lo : (ℓ : ℝ) / (Nat.ceil (4 * L 1) : ℝ) - 1 ≤ (n_pre : ℝ) := by
            rw [hnpre_0]
            have hnat : ℓ ≤ Nat.ceil (4 * L 1) * (ℓ / Nat.ceil (4 * L 1)) + Nat.ceil (4 * L 1) := by
              have := Nat.div_add_mod ℓ (Nat.ceil (4 * L 1))
              have hpos : 0 < Nat.ceil (4 * L 1) := by
                have : (1 : ℝ) ≤ (Nat.ceil (4 * L 1) : ℝ) := by linarith only [hs1.1, hL1ge]
                exact_mod_cast this
              have := Nat.mod_lt ℓ hpos
              omega
            have hreal : (ℓ : ℝ) ≤ (Nat.ceil (4 * L 1) : ℝ) *
                ((ℓ / Nat.ceil (4 * L 1) : ℕ) : ℝ) + (Nat.ceil (4 * L 1) : ℝ) := by
              exact_mod_cast hnat
            rw [sub_le_iff_le_add, div_le_iff₀ (by linarith only [hs1.1, hL1ge])]
            linarith only [hreal]
          have h5 : (ℓ : ℝ) / (5 * L 1) ≤ (ℓ : ℝ) / (Nat.ceil (4 * L 1) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg ℓ) (by linarith only [hs1.1, hL1ge]) hs1.2
          have hgap : (1 : ℝ) ≤ (ℓ : ℝ) / (30 * L 1) := by
            rw [one_le_div (by positivity)]
            have hL1_3 : (1 : ℝ) ≤ (L 1) ^ 3 := by
              have h2 : (1 : ℝ) ≤ (L 1) ^ 2 := by nlinarith only [hL1ge]
              nlinarith only [hL1ge, h2]
            nlinarith only [hbig, hL1_3, hL1ge]
          have halg : (ℓ : ℝ) / (5 * L 1) - (ℓ : ℝ) / (30 * L 1) = (ℓ : ℝ) / (6 * L 1) := by ring
          have hdiv6 : (ℓ : ℝ) / (6 * L 1) ≤ (n_pre : ℝ) := by
            linarith only [hdiv_lo, h5, hgap, halg]
          have : (ℓ : ℝ) / L 1 = 6 * ((ℓ : ℝ) / (6 * L 1)) := by ring
          linarith only [hdiv6, this]
        have hb0_nn : 0 ≤ bTarget 0 := by
          dsimp only [bTarget]; simp only [Fin.val_zero, ↓reduceIte]
          exact div_nonneg (mul_nonneg hγ0.le (Nat.cast_nonneg ℓ))
            (mul_nonneg (hL_pos 1 (by omega)).le (sq_nonneg _))
        have hb0_le_npre : bTarget 0 ≤ 6 * γ / (L (m + 1)) ^ 2 * (n_pre : ℝ) := by
          dsimp only [bTarget]; simp only [Fin.val_zero, ↓reduceIte]
          have heq : γ * (ℓ : ℝ) / (L 1 * (L (m + 1)) ^ 2) =
              (γ / (L (m + 1)) ^ 2) * ((ℓ : ℝ) / L 1) := by ring
          rw [heq]
          have hmul := mul_le_mul_of_nonneg_left hℓ_le
            (div_nonneg hγ0.le (sq_nonneg (L (m + 1))))
          have halg : (γ / (L (m + 1)) ^ 2) * (6 * (n_pre : ℝ)) =
              6 * γ / (L (m + 1)) ^ 2 * (n_pre : ℝ) := by ring
          linarith only [hmul, halg]
        have hb0_half : bTarget 0 ≤ (n_pre : ℝ) / 2 := by
          have hfac : 6 * γ / (L (m + 1)) ^ 2 ≤ 1 / 2 := by
            rw [div_le_iff₀ (pow_pos (by linarith only [hLm1_ge]) 2)]
            nlinarith only [hγ1, hLm1_ge]
          nlinarith only [hb0_le_npre, hfac, hnpre_pos]
        have hbudget : bTarget 0 / β + δ * ((n_pre : ℝ) - bTarget 0) / β ≤ bTarget j.succ := by
          rw [hb_succ]
          have hstep1 : bTarget 0 / β + δ * ((n_pre : ℝ) - bTarget 0) / β ≤
              (6 * γ / (L (m + 1)) ^ 2 + δ) * ((n_pre : ℝ) / β) := by
            have ha : bTarget 0 / β ≤ (6 * γ / (L (m + 1)) ^ 2) * ((n_pre : ℝ) / β) := by
              rw [mul_div_assoc']
              exact div_le_div_of_nonneg_right hb0_le_npre hβ_pos.le
            have hb : δ * ((n_pre : ℝ) - bTarget 0) / β ≤ δ * ((n_pre : ℝ) / β) := by
              rw [mul_div_assoc']
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith only [hb0_nn]) hδ0.le) hβ_pos.le
            linarith only [ha, hb]
          have hfac1 : (6 * γ / (L (m + 1)) ^ 2 + δ) * (1 + 8 / (L (j.1 + 1)) ^ 2) ≤
              7 * (1 + 1 / L (j.1 + 1)) * γ / (L (m + 1)) ^ 2 + 2 * δ := by
            have h8 : 8 / (L (j.1 + 1)) ^ 2 ≤ 1 / 6 := by
              rw [div_le_iff₀ (pow_pos hLpos 2)]; nlinarith only [hLge]
            have hinv_nn : 0 ≤ 1 / L (j.1 + 1) := div_nonneg zero_le_one hLpos.le
            have hγdiv_nn : 0 ≤ γ / (L (m + 1)) ^ 2 := by positivity
            have h1 : 6 * (1 + 8 / (L (j.1 + 1)) ^ 2) ≤ 7 * (1 + 1 / L (j.1 + 1)) := by
              linarith only [h8, hinv_nn]
            have h2 := mul_le_mul_of_nonneg_right h1 hγdiv_nn
            have h3 : δ * (1 + 8 / (L (j.1 + 1)) ^ 2) ≤ 2 * δ := by nlinarith only [h8, hδ0]
            have hring1 : (6 * γ / (L (m + 1)) ^ 2 + δ) * (1 + 8 / (L (j.1 + 1)) ^ 2) =
                6 * (1 + 8 / (L (j.1 + 1)) ^ 2) * (γ / (L (m + 1)) ^ 2) +
                δ * (1 + 8 / (L (j.1 + 1)) ^ 2) := by ring
            have hring2 : 7 * (1 + 1 / L (j.1 + 1)) * (γ / (L (m + 1)) ^ 2) =
                7 * (1 + 1 / L (j.1 + 1)) * γ / (L (m + 1)) ^ 2 := by ring
            linarith only [h2, h3, hring1, hring2]
          have hmul := mul_le_mul_of_nonneg_left hnpre_div_hi
            (add_nonneg (show 0 ≤ 6 * γ / (L (m + 1)) ^ 2 by positivity) hδ0.le)
          have hmul2 := mul_le_mul_of_nonneg_left hfac1 (Nat.cast_nonneg (nTarget j.succ))
          have hreassoc : (6 * γ / (L (m + 1)) ^ 2 + δ) *
              ((Nat.cast (nTarget j.succ) : ℝ) * (1 + 8 / (L (j.1 + 1)) ^ 2)) =
              (Nat.cast (nTarget j.succ) : ℝ) *
                ((6 * γ / (L (m + 1)) ^ 2 + δ) * (1 + 8 / (L (j.1 + 1)) ^ 2)) := by ring
          linarith only [hstep1, hmul, hmul2, hreassoc]
        have hlb := assembly_lightest_bin Agrp' (mBin j) (hmBin_le j) hAgrp_good hδ0 adv
        simp only [Set.indicator_apply, Set.mem_ofPred_eq] at hlb
        have hrew : (𝔼 y : ↥Bᶜ → Bool,
            if ¬(step j A (mergeY y)).IsGood B (bTarget j.succ) then (1 : ℝ) else 0) ≤
          𝔼 y : ↥Bᶜ → Bool,
            if ¬(Agrp'.lightestBin (mBin j) (hmBin_le j) (mergeY y)).IsGood B
              (bTarget 0 / β + δ * (((ℓ / Nat.ceil (4 * L (j.1 + 1)) : ℕ) : ℝ) - bTarget 0) / β)
            then (1 : ℝ) else 0 := by
          refine expect_le_expect fun y _ => ?_
          have hstep_eq : step j A (mergeY y) =
              (Agrp'.lightestBin (mBin j) (hmBin_le j) (mergeY y)).cast hEqNext rfl := by
            dsimp only [step]; simp only [hj0, ↓reduceDIte]; rfl
          rw [hstep_eq, Assembly.cast_isGood]
          by_cases h : (Agrp'.lightestBin (mBin j) (hmBin_le j) (mergeY y)).IsGood B
              (bTarget 0 / β + δ * (((ℓ / Nat.ceil (4 * L (j.1 + 1)) : ℕ) : ℝ) - bTarget 0) / β)
          · have hg : (Agrp'.lightestBin (mBin j) (hmBin_le j) (mergeY y)).IsGood B
                (bTarget j.succ) := h.mono (by rw [hnpre_eq]; exact hbudget)
            simp [h, hg]
          · simp [h]; split_ifs <;> norm_num
        refine hrew.trans (hlb.trans ?_)
        rw [hnpre_eq]
        exact hfail_exp hb0_half
      · let t := Nat.ceil (4 * L j.1) / Nat.ceil (4 * L (j.1 + 1))
        let Aspl := A.split t (Nat.ceil (4 * L (j.1 + 1))) (hsplit_le j hj0)
        have hEqS' : Nat.ceil (4 * L (j.1 + 1)) = sTarget j.succ := by simp [sTarget]
        have hEqNext : (nTarget j.castSucc * t) / 2 ^ mBin j = nTarget j.succ := by
          dsimp only [nTarget, mBin, Fin.val_succ, Fin.val_castSucc, t]
          rw [hnTarget_succ]
          simp only [stepParams, hj0, ↓reduceIte]
        let Aspl' : Assembly ℓ (nTarget j.castSucc * t) (sTarget j.succ) := Aspl.cast rfl hEqS'
        have hnpre_eq : nTarget j.castSucc * t = n_pre := by
          simp [n_pre, s_next, hj0, nTarget, t]
        let b_pre : ℝ := bTarget j.castSucc * (t : ℝ)
        have hAspl_good : Aspl'.IsGood B b_pre := by
          rw [Assembly.cast_isGood]
          exact assembly_splitting A t (Nat.ceil (4 * L (j.1 + 1))) (hsplit_le j hj0) hA
        have hLj_ge := hL_ge30 j.1 (by omega)
        have hLj_pos := hL_pos j.1 (by omega)
        have hbig := hL_big_pow j.1 hj1
        have hratio_eq : b_pre = (n_pre : ℝ) *
            (7 * (1 + 1 / L j.1) * γ / (L (m + 1)) ^ 2 + 2 * (L j.1) ^ (-(0.25 : ℝ))) := by
          dsimp only [b_pre, bTarget]
          simp only [Fin.val_castSucc, hj0, ↓reduceIte]
          rw [← hnpre_eq, Nat.cast_mul]; ring
        have hδprev_le : (L j.1) ^ (-(0.25 : ℝ)) ≤ δ / 10 := by
          have h104 : (10 ^ 4 : ℝ) * L (j.1 + 1) ≤ L j.1 := by
            have h3 : (1 : ℝ) ≤ (L (j.1 + 1)) ^ 3 := by
              have h2 : (1 : ℝ) ≤ (L (j.1 + 1)) ^ 2 := by nlinarith only [hLge]
              nlinarith only [hLge, h2]
            nlinarith only [hbig, h3, hLge]
          calc (L j.1) ^ (-(0.25 : ℝ))
              ≤ ((10 ^ 4 : ℝ) * L (j.1 + 1)) ^ (-(0.25 : ℝ)) := by
                rw [Real.rpow_neg hLj_pos.le, Real.rpow_neg (by positivity)]
                exact inv_anti₀ (by positivity)
                  (Real.rpow_le_rpow (by positivity) h104 (by norm_num))
            _ = ((10 ^ 4 : ℝ) ^ (-(0.25 : ℝ))) * δ := Real.mul_rpow (by positivity) hLpos.le
            _ = δ / 10 := by
                have h10 : ((10 ^ 4 : ℝ) ^ (-(0.25 : ℝ))) = 1 / 10 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                rw [h10]; ring
        have hδ_le_small : δ ≤ 1 / 10 ^ 7 := by
          have h1028 : (10 ^ 28 : ℝ) ≤ L (j.1 + 1) := by linarith only [hLge]
          calc δ ≤ ((10 : ℝ) ^ (28 : ℕ)) ^ (-(0.25 : ℝ)) := by
                dsimp only [δ]
                rw [Real.rpow_neg hLpos.le, Real.rpow_neg (by positivity)]
                exact inv_anti₀ (by positivity)
                  (Real.rpow_le_rpow (by positivity) h1028 (by norm_num))
            _ = 1 / 10 ^ 7 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have hbpre_nn : 0 ≤ b_pre := by
          rw [hratio_eq]
          have : 0 ≤ (L j.1) ^ (-(0.25 : ℝ)) := Real.rpow_nonneg hLj_pos.le _
          positivity
        have hbpre_half : b_pre ≤ (n_pre : ℝ) / 2 := by
          rw [hratio_eq]
          have h1 : 1 / L j.1 ≤ 1 := by rw [div_le_one hLj_pos]; linarith only [hLj_ge]
          have h2 : 7 * (1 + 1 / L j.1) * γ / (L (m + 1)) ^ 2 ≤ 1 / 100 := by
            rw [div_le_iff₀ (pow_pos (by linarith only [hLm1_ge]) 2)]
            nlinarith only [h1, hγ0, hγ1, hLm1_ge]
          have h3 : 2 * (L j.1) ^ (-(0.25 : ℝ)) ≤ 1 / 100 := by
            linarith only [hδprev_le, hδ_le_small]
          nlinarith only [h2, h3, hnpre_pos]
        have hbudget : b_pre / β + δ * ((n_pre : ℝ) - b_pre) / β ≤ bTarget j.succ := by
          rw [hb_succ]
          set f_pre := 7 * (1 + 1 / L j.1) * γ / (L (m + 1)) ^ 2 + 2 * (L j.1) ^ (-(0.25 : ℝ))
          have hstep1 : b_pre / β + δ * ((n_pre : ℝ) - b_pre) / β ≤
              (f_pre + δ) * ((n_pre : ℝ) / β) := by
            have ha : b_pre / β = f_pre * ((n_pre : ℝ) / β) := by
              rw [hratio_eq]; ring
            have hb : δ * ((n_pre : ℝ) - b_pre) / β ≤ δ * ((n_pre : ℝ) / β) := by
              rw [mul_div_assoc']
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith only [hbpre_nn]) hδ0.le) hβ_pos.le
            linarith only [ha, hb]
          have hprod1 : (1 + 1 / L j.1) * (1 + 8 / (L (j.1 + 1)) ^ 2) ≤ 1 + 1 / L (j.1 + 1) := by
            have h1 : 1 / L j.1 ≤ 1 / (4 * L (j.1 + 1)) := by
              rw [div_le_div_iff₀ hLj_pos (by positivity)]
              have h3 : (1 : ℝ) ≤ (L (j.1 + 1)) ^ 3 := by
                have h2 : (1 : ℝ) ≤ (L (j.1 + 1)) ^ 2 := by nlinarith only [hLge]
                nlinarith only [hLge, h2]
              nlinarith only [hbig, h3, hLge]
            have h2 : 8 / (L (j.1 + 1)) ^ 2 ≤ 1 / (4 * L (j.1 + 1)) := by
              rw [div_le_div_iff₀ (pow_pos hLpos 2) (by positivity)]
              nlinarith only [hLge]
            have h3 : 1 / L j.1 ≤ 1 := by rw [div_le_one hLj_pos]; linarith only [hLj_ge]
            have h4 : (1 / L j.1) * (8 / (L (j.1 + 1)) ^ 2) ≤ 1 / (4 * L (j.1 + 1)) := by
              have := mul_le_mul_of_nonneg_right h3
                (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg (L (j.1 + 1))))
              linarith only [this, h2]
            have hsum : 1 / (4 * L (j.1 + 1)) + 1 / (4 * L (j.1 + 1)) + 1 / (4 * L (j.1 + 1)) ≤
                1 / L (j.1 + 1) := by
              have : 1 / (4 * L (j.1 + 1)) = (1 / L (j.1 + 1)) / 4 := by ring
              have hnn : 0 ≤ 1 / L (j.1 + 1) := by positivity
              linarith only [this, hnn]
            nlinarith only [h1, h2, h4, hsum]
          have hfac2 : (f_pre + δ) * (1 + 8 / (L (j.1 + 1)) ^ 2) ≤
              7 * (1 + 1 / L (j.1 + 1)) * γ / (L (m + 1)) ^ 2 + 2 * δ := by
            have h8 : 8 / (L (j.1 + 1)) ^ 2 ≤ 1 / 10 := by
              rw [div_le_iff₀ (pow_pos hLpos 2)]; nlinarith only [hLge]
            have hpart1 : (7 * (1 + 1 / L j.1) * γ / (L (m + 1)) ^ 2) *
                (1 + 8 / (L (j.1 + 1)) ^ 2) ≤
                7 * (1 + 1 / L (j.1 + 1)) * γ / (L (m + 1)) ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_right hprod1
                (show 0 ≤ 7 * γ / (L (m + 1)) ^ 2 by positivity)
              have heqL : (7 * (1 + 1 / L j.1) * γ / (L (m + 1)) ^ 2) *
                  (1 + 8 / (L (j.1 + 1)) ^ 2) =
                  (1 + 1 / L j.1) * (1 + 8 / (L (j.1 + 1)) ^ 2) *
                    (7 * γ / (L (m + 1)) ^ 2) := by ring
              have heqR : (1 + 1 / L (j.1 + 1)) * (7 * γ / (L (m + 1)) ^ 2) =
                  7 * (1 + 1 / L (j.1 + 1)) * γ / (L (m + 1)) ^ 2 := by ring
              linarith only [hmul, heqL, heqR]
            have hpart2 : (2 * (L j.1) ^ (-(0.25 : ℝ)) + δ) * (1 + 8 / (L (j.1 + 1)) ^ 2) ≤
                2 * δ := by
              have hnn : 0 ≤ (L j.1) ^ (-(0.25 : ℝ)) := Real.rpow_nonneg hLj_pos.le _
              nlinarith only [hδprev_le, h8, hδ0, hnn]
            have hsplit : (f_pre + δ) * (1 + 8 / (L (j.1 + 1)) ^ 2) =
                (7 * (1 + 1 / L j.1) * γ / (L (m + 1)) ^ 2) * (1 + 8 / (L (j.1 + 1)) ^ 2) +
                (2 * (L j.1) ^ (-(0.25 : ℝ)) + δ) * (1 + 8 / (L (j.1 + 1)) ^ 2) := by
              dsimp only [f_pre]; ring
            linarith only [hsplit, hpart1, hpart2]
          have hf_nn : 0 ≤ f_pre + δ := by
            dsimp only [f_pre]
            have : 0 ≤ (L j.1) ^ (-(0.25 : ℝ)) := Real.rpow_nonneg hLj_pos.le _
            positivity
          have hmul := mul_le_mul_of_nonneg_left hnpre_div_hi hf_nn
          have hmul2 := mul_le_mul_of_nonneg_left hfac2 (Nat.cast_nonneg (nTarget j.succ))
          have hreassoc : (f_pre + δ) *
              ((Nat.cast (nTarget j.succ) : ℝ) * (1 + 8 / (L (j.1 + 1)) ^ 2)) =
              (Nat.cast (nTarget j.succ) : ℝ) *
                ((f_pre + δ) * (1 + 8 / (L (j.1 + 1)) ^ 2)) := by ring
          linarith only [hstep1, hmul, hmul2, hreassoc]
        have hlb := assembly_lightest_bin Aspl' (mBin j) (hmBin_le j) hAspl_good hδ0 adv
        simp only [Set.indicator_apply, Set.mem_ofPred_eq] at hlb
        have hrew : (𝔼 y : ↥Bᶜ → Bool,
            if ¬(step j A (mergeY y)).IsGood B (bTarget j.succ) then (1 : ℝ) else 0) ≤
          𝔼 y : ↥Bᶜ → Bool,
            if ¬(Aspl'.lightestBin (mBin j) (hmBin_le j) (mergeY y)).IsGood B
              (b_pre / β + δ * ((Nat.cast (nTarget j.castSucc * t) : ℝ) - b_pre) / β)
            then (1 : ℝ) else 0 := by
          refine expect_le_expect fun y _ => ?_
          have hstep_eq : step j A (mergeY y) =
              (Aspl'.lightestBin (mBin j) (hmBin_le j) (mergeY y)).cast hEqNext rfl := by
            dsimp only [step]; simp only [hj0, ↓reduceDIte]; rfl
          rw [hstep_eq, Assembly.cast_isGood]
          by_cases h : (Aspl'.lightestBin (mBin j) (hmBin_le j) (mergeY y)).IsGood B
              (b_pre / β + δ * ((Nat.cast (nTarget j.castSucc * t) : ℝ) - b_pre) / β)
          · have hg : (Aspl'.lightestBin (mBin j) (hmBin_le j) (mergeY y)).IsGood B
                (bTarget j.succ) := h.mono (by rw [hnpre_eq]; exact hbudget)
            rw [ite_eq_right (not_not.mpr hg), ite_eq_right (not_not.mpr h)]
          · rw [ite_eq_left h]; split_ifs <;> norm_num
        refine hrew.trans (hlb.trans ?_)
        rw [hnpre_eq]
        exact hfail_exp hbpre_half
    -- Telescoping sum `∑ j : Fin m, 1 / L (j + 1) ≤ 2 / L m`.
    have htel : ∑ j : Fin m, fail j ≤ 2 / L m := by
      have hind : ∀ t : ℕ, 1 ≤ t → t ≤ m → ∑ j : Fin t, 1 / L (j.1 + 1) ≤ 2 / L t := by
        intro t
        induction t with
        | zero => intro h0; omega
        | succ t ih =>
          intro _ htm
          by_cases ht0 : t = 0
          · subst ht0
            rw [show (0 + 1 : ℕ) = 1 from rfl, Fin.sum_univ_one]
            simp only [Fin.val_zero, zero_add]
            have hpos := hL_pos 1 htm
            rw [div_le_div_iff₀ hpos hpos]; linarith only [hpos]
          · rw [Fin.sum_univ_castSucc]
            have hprev := ih (by omega) (by omega)
            have hbig := hL_big_pow t htm
            have hLge := hL_ge30 (t + 1) htm
            have hL3 : (1 : ℝ) ≤ (L (t + 1)) ^ 3 := by
              have h2 : (1 : ℝ) ≤ (L (t + 1)) ^ 2 := by nlinarith only [hLge]
              nlinarith only [hLge, h2]
            have h2Lle : 2 * L (t + 1) ≤ L t := by nlinarith only [hbig, hL3, hLge]
            have hdiv : 2 / L t ≤ 1 / L (t + 1) := by
              rw [div_le_div_iff₀ (hL_pos t (by omega)) (hL_pos (t + 1) htm)]
              linarith only [h2Lle]
            have hsum_eq : 1 / L (t + 1) + 1 / L (t + 1) = 2 / L (t + 1) := by ring
            simp only [Fin.val_castSucc, Fin.val_last] at hprev ⊢
            linarith only [hprev, hdiv, hsum_eq]
      exact hind m hm1 le_rfl
    have hb_last : bTarget (Fin.last m) = (Nat.cast (nTarget (Fin.last m)) : ℝ) *
        (7 * (1 + 1 / L m) * γ / (L (m + 1)) ^ 2 + 2 * (L m) ^ (-(0.25 : ℝ))) := by
      dsimp only [bTarget]
      have hm0 : m ≠ 0 := by omega
      simp only [Fin.val_last, hm0, ↓reduceIte]
    have hbn_nn : 0 ≤ bTarget (Fin.last m) := by
      rw [hb_last]
      have : 0 ≤ (L m) ^ (-(0.25 : ℝ)) := Real.rpow_nonneg (hL_pos m le_rfl).le _
      have : 0 ≤ 1 / L m := div_nonneg zero_le_one (hL_pos m le_rfl).le
      positivity
    have hbias := multiround_coinflip_bias_bound nTarget sTarget (Assembly.singleton ℓ) step
      hnLast_pos (hs_pos (Fin.last m)) B bTarget fail hfail_nn hA0_good hstep_fail σ hbn_nn
    change |execProb π B σ {true} - 1 / 2| ≤ _ at hbias
    have hnm_inv := (hnTarget_inv m hm1 le_rfl).1
    have hfin := construct_protocol_final_bound (hL_ge30 m le_rfl) hLk_pos (hL_succ_eq m le_rfl)
      hnm_inv.1 hnm_inv.2 hγ0
    change (3 * 10 ^ 6 : ℝ) * ((Nat.cast (nTarget (Fin.last m)) : ℝ) *
        (7 * (1 + 1 / L m) * γ / (L (m + 1)) ^ 2 + 2 * (L m) ^ (-(0.25 : ℝ)))) *
        (Real.logb 2 (Nat.cast (nTarget (Fin.last m)) : ℝ)) ^ 2 /
      (Nat.cast (nTarget (Fin.last m)) : ℝ) +
      (2 ^ 60 : ℝ) * (Nat.cast (nTarget (Fin.last m)) : ℝ) ^ (-(0.99 : ℝ)) + 2 / L m ≤
      (2 : ℝ) ^ (64 : ℕ) * (γ + (L m) ^ (-(0.2 : ℝ))) at hfin
    rw [hb_last] at hbias
    change |execProb π B σ {true} - 1 / 2| ≤ (2 : ℝ) ^ (64 : ℕ) * (γ + (L m) ^ (-(0.2 : ℝ)))
    linarith only [hbias, htel, hfin]

/-- **Introductory constant-round coin flipping construction** (`sections/introduction.tex:70-72`):
there exist universal constants `c > 0` and `L₀` such that for every `k ≥ 2` and `ℓ` with
`L₀ ≤ log₂^(k - 1)(ℓ)`, there exists a `k`-round 1-bit-per-round protocol over `ℓ` players whose
output is `0.01`-close to uniform against any coalition of at most
`c * ℓ / (log₂ ℓ * (log₂^(k) ℓ)²)` bad players. -/
theorem construct_protocol_intro :
    ∃ (c : ℝ) (L₀ : ℝ), 0 < c ∧
      ∀ {k ℓ : ℕ}, 2 ≤ k → L₀ ≤ iterLogReal (k - 1) (ℓ : ℝ) →
        ∃ π : UniformProtocol k ℓ 1 Bool,
          ∀ (B : Finset (Fin ℓ)),
            (#B : ℝ) ≤ c * (ℓ : ℝ) / (Real.logb 2 (ℓ : ℝ) * (iterLogReal k (ℓ : ℝ)) ^ 2) →
            ∀ (σ : Strategy k ℓ (fun _ => 1) B),
              |execProb π B σ {true} - 1 / 2| ≤ 0.01 := by
  obtain ⟨C, hC0, hmain⟩ := construct_protocol
  refine ⟨min (1 / 4) (0.005 / C), max 2 ((200 * C) ^ 5), by positivity, fun {k ℓ} hk hL => ?_⟩
  have hLk1_ge2 : 2 ≤ iterLogReal (k - 1) (ℓ : ℝ) := le_trans (le_max_left _ _) hL
  have hLk_pos : 0 < iterLogReal k (ℓ : ℝ) := by
    have h1 : k = (k - 1) + 1 := by omega
    rw [h1, iterLogReal_succ_of_one_lt (by linarith)]
    exact Real.logb_pos one_lt_two (by linarith)
  obtain ⟨π, hπ⟩ := hmain hk hLk_pos
  refine ⟨π, fun B hB σ => ?_⟩
  set γ := min (1 / 4) (0.005 / C)
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hdist := hπ hγ0 hγ1 B hB σ
  have hCγ : C * γ ≤ 0.005 := by
    have : γ ≤ 0.005 / C := min_le_right _ _
    have := mul_le_mul_of_nonneg_left this hC0.le
    rwa [mul_div_cancel₀ _ hC0.ne'] at this
  have hCL : C * iterLogReal (k - 1) (ℓ : ℝ) ^ (-(0.2 : ℝ)) ≤ 0.005 := by
    have h200 : (200 * C) ^ (5 : ℕ) ≤ iterLogReal (k - 1) (ℓ : ℝ) := le_trans (le_max_right _ _) hL
    have hpos : 0 < iterLogReal (k - 1) (ℓ : ℝ) := by linarith
    have hpow : iterLogReal (k - 1) (ℓ : ℝ) ^ (-(0.2 : ℝ)) ≤ 1 / (200 * C) := by
      rw [Real.rpow_neg hpos.le, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc 200 * C = ((200 * C) ^ (5 : ℕ)) ^ (0.2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ iterLogReal (k - 1) (ℓ : ℝ) ^ (0.2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h200 (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left hpow hC0.le
    have h2 : C * (1 / (200 * C)) = 0.005 := by field_simp [hC0.ne']; norm_num
    linarith
  linarith

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- Joint non-vacuity witness on non-degenerate intended-domain objects: a concrete `(2, 8, 2)`-
assembly over `16` players grouped into `4` blocks of size `4` and split back into `8` blocks of
size `2`, together with a concrete `2`-round `1`-bit-per-round collective coin flipping protocol on
`4` players whose unbiased probability of `true` is `1 / 2`. -/
theorem nonvacuity_assembly_and_protocol :
    (∃ (A : Assembly 16 8 2) (B : Finset (Fin 16)),
      #B = 2 ∧ A.IsGood B 2 ∧ (A.group 2 (by omega)).IsGood B 2 ∧
      ((A.group 2 (by omega)).split 2 2 (by omega)).IsGood B 4) ∧
    (∃ (π : UniformProtocol 2 4 1 Bool),
      unbiasedProb π {true} = 1 / 2 ∧
      ∀ (B : Finset (Fin 4)), #B = 1 →
        ∀ (σ : Strategy 2 4 (fun _ => 1) B), execProb π B σ {true} ≤ 1) := by
  refine ⟨?_, ?_⟩
  · let A : Assembly 16 8 2 := (Assembly.singleton 16).group 2 (by omega)
    let B : Finset (Fin 16) := {0, 3}
    have hBcard : #B = 2 := by decide
    have hA : A.IsGood B 2 := assembly_grouping (Assembly.singleton 16) 2 (by omega)
      (Assembly.singleton_isGood (by simp [hBcard]))
    exact ⟨A, B, hBcard, hA, assembly_grouping A 2 (by omega) hA, by
      have hsp := assembly_splitting (A.group 2 (by omega)) 2 2 (by omega)
        (assembly_grouping A 2 (by omega) hA)
      norm_num at hsp
      exact hsp⟩
  · let π : UniformProtocol 2 4 1 Bool := fun t => t 0 0 0
    refine ⟨π, ?_, fun B _ σ => ?_⟩
    · rw [unbiasedProb_eq_expect]
      let e : Transcript 2 4 (fun _ => 1) ≃
          Bool × ({ p : Fin 2 × Fin 4 × Fin 1 // p ≠ (0, 0, 0) } → Bool) :=
        { toFun := fun t => (t 0 0 0, fun p => t p.1.1 p.1.2.1 p.1.2.2)
          invFun := fun u i j k =>
            if h : (i, j, k) = (0, 0, 0) then u.1 else u.2 ⟨(i, j, k), h⟩
          left_inv := fun t => funext fun i => funext fun j => funext fun k => by
            by_cases h : (i, j, k) = (0, 0, 0)
            · rcases Prod.mk.inj h with ⟨rfl, h2⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              simp
            · simp [h]
          right_inv := fun u => Prod.ext (by simp) (funext fun ⟨p, hp⟩ => by simp [hp]) }
      rw [Fintype.expect_equiv e _
        (fun p => if p.1 = true then (1 : ℝ) else 0)
        (fun t => by simp [e, π]),
        Fintype.expect_prod_type]
      simp only [expect_eq_sum_div_card, card_univ, Fintype.card_bool, Fintype.sum_bool]
      norm_num
    · rw [execProb_eq_expect]
      exact expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num

end Papers.arxiv_2504_01856
