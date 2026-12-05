module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13222.ClockedVerifier

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clocked Arthur–Merlin Reduction Without Sample-Count Computability

Extends `AMReduction.claim_nondeterministic_reduction` to arbitrary learners `alg` with
`alg.samples n ≤ m n` (without assuming `alg.samples` is computable), provided `m` is computable
in unary and `T n ≤ B n` for a binary-computable clock bound `B`. Merlin supplies
`s = alg.samples n` in `Nat.size (m n) ≤ m n` bits alongside the `m n` example labels, and Arthur
simulates both `alg.learn` and `alg.evalHyp` via `Universal.universal` with step clocks derived
from `B n`.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Complexity Cslib.MachineLearning Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal Finset
open scoped ENNReal NNReal

private theorem clocked_base_le {a b c d e B : ℕ}
    (h : 2000 * (a + b + c + d + (e + 1) ^ 2 + 10) ≤ B) :
    a ≤ B ∧ b ≤ B ∧ (e + 1) ^ 2 ≤ B ∧ c + d ≤ B ∧ c + 1 ≤ B ∧
      240 * (e + 2) ≤ B ∧ 24 * c ≤ B ∧ 120 ≤ B := by
  have : (e + 1) ^ 2 + 10 ≥ e + 2 := by nlinarith
  omega

private theorem clocked_rhs_bound {lhs Cq Cdec ct Cbase K : ℕ}
    (h : lhs ≤ 2000 * (Cq * K) + 2000 * (Cdec * K) + 2000 * (Cbase * K) +
      2000 * Cq + 2000 * Cdec + 2000 * Cbase + 20000) :
    lhs ≤ 2000 * (Cq + Cdec + ct + Cbase + 10) * K + 2000 * (Cq + Cdec + ct + Cbase + 10) := by
  have heq : 2000 * (Cq + Cdec + ct + Cbase + 10) * K + 2000 * (Cq + Cdec + ct + Cbase + 10) =
      2000 * (Cq * K) + 2000 * (Cdec * K) + 2000 * (ct * K) + 2000 * (Cbase * K) + 20000 * K +
      2000 * Cq + 2000 * Cdec + 2000 * ct + 2000 * Cbase + 20000 := by ring
  linarith only [h, heq, Nat.zero_le (ct * K), Nat.zero_le K, Nat.zero_le ct]

private theorem clocked_ce_le (CL CE cA : ℕ) :
    2 * CE + 1 ≤ 4 * (CL + CE + cA + 10) ∧ 2 * CE + 2 ≤ (CL + CE + 4) * 2 ∧
      2 * CE + 1 ≤ 2 * (CL + CE + 1) := by omega

private theorem clocked_len_log (a : ℕ) : (encNat a).length ≤ Nat.log 2 (a + 1) + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact (Nat.lt_succ_self a).trans (Nat.lt_pow_succ_log_self (by decide) (a + 1))

/-- Phase 2 runtime helper: bounds `T_Rnat`, `T_kIdx`, `T_B`, `T_resL`, and the hypothesis bit
length `h.length` whenever `ℓ |z| > 0` and `s ≤ m |z|`. -/
private theorem clocked_resL_bound {ℓ m B coins : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    (E : EfficientBinaryECC) {dL dE : Desc} {CL CE cA : ℕ}
    {Tℓ : List Bool → ℕ} {Tv : List Bool × List Bool → ℕ} {Tc Tm TB : ℕ → ℕ}
    (bnd : ClockedAMTimeBundle E ℓ m B coins V dL dE CL CE Tℓ Tv Tc Tm TB)
    {z ρ y : List Bool} {P K M0 C_log C_clk C_base d : ℕ}
    (hρ : ρ.length = clockedR E ℓ m coins z) (hy_le : y.length ≤ 2 * m z.length)
    (hℓpos : 0 < ℓ z.length) (hnP : z.length ≤ P)
    (hcB : coins z.length ≤ cA * B z.length + cA)
    (hK_TB : TB z.length ≤ K) (hK_MP : (m z.length + 1) * (P + 1) ≤ K)
    (hK_M : m z.length + 1 ≤ K) (hK_P : P + 1 ≤ K)
    (hK_BL : (B z.length + 1) * (Nat.log 2 (B z.length + 1) + 1) ≤ K)
    (hK_B : B z.length + 1 ≤ K)
    (hkIdx_le : idxBits E ℓ z.length ≤ M0 * (P + 1))
    (hC_pos : 1 ≤ C_base) (hC_log_base : C_log ≤ C_base) (hC_clk_base : C_clk ≤ C_base)
    (h240M0_base : 240 * (M0 + 2) ≤ C_base) (h24cA_base : 24 * cA ≤ C_base)
    (h120_base : 120 ≤ C_base) (hdL_base : descLen dL ≤ C_base)
    (hℓK : ℓ z.length ≤ C_base * K) (hRK : E.rateConst * ℓ z.length ≤ C_base * K)
    (hkK : idxBits E ℓ z.length ≤ C_base * K)
    (hmk_CK : m z.length * idxBits E ℓ z.length ≤ C_base * K)
    (hTℓ_CK : z.length + Tℓ z ≤ C_base * K + C_base)
    (hρ_CK : ρ.length ≤ 2 * (C_base * K))
    (hEAM_K : (clockedEAM ((z, ρ), y)).length ≤ 16 * (C_base * K) + 8)
    (hdm_Mn : ((encNat (m z.length)).length + (encNat (idxBits E ℓ z.length)).length + 2) ^ bnd.dm ≤
      C_base * K)
    (hT_m_bd : bnd.T_m ((z, ρ), y) ≤ 18 * (C_base * K) + 18 * C_base)
    (hT_wS_bd : bnd.T_wS ((z, ρ), y) ≤ 20 * (C_base * K) + 20 * C_base)
    (hT_sNat_bd : bnd.T_sNat ((z, ρ), y) ≤ 44 * (C_base * K) + 44 * C_base)
    (hpair_y_wS : (encPair encBits encUnary (y, Nat.size (m z.length))).length ≤ 6 * m z.length + 1)
    (hs_le_Mn : BitString.binaryValue (y.take (Nat.size (m z.length))) ≤ m z.length)
    (hdm_s : ((encNat (BitString.binaryValue (y.take (Nat.size (m z.length))))).length +
      (encNat (idxBits E ℓ z.length)).length + 2) ^ bnd.dm ≤ C_log * K)
    (hB_pow : ∀ {deg : ℕ}, deg ≤ d →
      ((encNat (B z.length)).length + 1) ^ deg ≤ C_log * (B z.length + 1))
    (hdcL_d : bnd.dcL ≤ d)
    (hDL6_clk : (descLen dL + 3) ^ 6 * ((CL + 1) * (Nat.log 2 (CL + 1) + 3)) ≤ C_clk)
    (hlog_CL_le : Nat.log 2 (CL + 1) ≤ C_clk)
    (hcoeff : bnd.cU_len * (300 * (M0 + 2) + 30 * cA + C_clk + 200) ≤ C_base)
    (hconst : bnd.cU_len * (2 * descLen dL + C_clk + 200) ≤ C_base) :
    let n := z.length
    let Mn := m n
    let Bn := B n
    let LB := Nat.log 2 (Bn + 1) + 1
    let wS := Nat.size Mn
    let s := BitString.binaryValue (y.take wS)
    let kIdx := idxBits E ℓ n
    let S := buildSample kIdx z (ρ.take (s * kIdx)) ((y.drop wS).take s)
    let ρc := ρ.drop (Mn * kIdx)
    let resL := Universal.universal (dL, (encLearnIn ((n, S), ρc)).map eBit, clockedClockL CL Bn)
    bnd.T_Rnat ((z, ρ), y) ≤ 22 * (C_base * K) + 22 * C_base ∧
    bnd.T_kIdx ((z, ρ), y) ≤ 22 * (C_base * K) + 22 * C_base ∧
    bnd.T_B ((z, ρ), y) ≤ 18 * (C_base * K) + 18 * C_base ∧
    bnd.T_resL ((z, ρ), y) ≤ 450 * (C_base * K) + 450 * C_base ∧
    (unmapEBit resL.1).length ≤ C_base * ((Mn + 1) * (P + 1) + (Bn + 1) * LB) + C_base := by
  intro n Mn Bn LB wS s kIdx S ρc resL
  set CK := C_base * K
  set sk := s * kIdx
  set mk := Mn * kIdx
  set ρidx := ρ.take sk
  set yDrop := y.drop wS
  set yLbl := yDrop.take s
  set clkL := clockedClockL CL Bn
  set xL := (encLearnIn ((n, S), ρc)).map eBit
  have hK_CK : K ≤ CK := Nat.le_mul_of_pos_left K hC_pos
  have hkIdx_pos : 0 < kIdx := Nat.size_pos.mpr (Nat.mul_pos E.rateConst_pos hℓpos)
  have hsk_le : sk ≤ mk := Nat.mul_le_mul_right kIdx hs_le_Mn
  have hρidx_len : ρidx.length ≤ mk := (List.length_take_le ..).trans hsk_le
  have hρc_len : ρc.length ≤ cA * Bn + cA := by
    rw [List.length_drop, hρ, clockedR_eq]; dsimp only [mk, Mn, kIdx, n]
    rw [Nat.add_sub_cancel_left]; exact hcB
  have hyLbl_len : yLbl.length ≤ Mn := (List.length_take_le ..).trans hs_le_Mn
  have hchunk_enc : (encList encBits (chunkPrefix kIdx z ρidx)).length ≤
      4 * (M0 + 2) * ((Mn + 1) * (P + 1)) := by
    have hle := length_encList_chunkPrefix_le hkIdx_pos z ρidx
    have hdiv : ρidx.length / kIdx ≤ Mn := by
      have := Nat.div_le_div_right (c := kIdx) hρidx_len
      rwa [Nat.mul_div_cancel Mn hkIdx_pos] at this
    have h1 : ρidx.length / kIdx + 1 ≤ Mn + 1 := Nat.add_le_add_right hdiv 1
    have h2 : 2 * n + 2 * kIdx + 1 ≤ 4 * (M0 + 2) * (P + 1) := by nlinarith only [hnP, hkIdx_le]
    calc (encList encBits (chunkPrefix kIdx z ρidx)).length
        ≤ (Mn + 1) * (4 * (M0 + 2) * (P + 1)) := hle.trans (Nat.mul_le_mul h1 h2)
      _ = 4 * (M0 + 2) * ((Mn + 1) * (P + 1)) := by ring
  have hS_enc_le : (encSample S).length ≤ 16 * (M0 + 2) * ((Mn + 1) * (P + 1)) + 6 * Mn := by
    have h1 := length_encSample_zip_le (chunkPrefix kIdx z ρidx) yLbl
    dsimp only [S]; rw [buildSample_eq_zip]
    nlinarith only [h1, hchunk_enc, hyLbl_len]
  have hencLearn_le : (encLearnIn ((n, S), ρc)).length ≤
      40 * (M0 + 2) * ((Mn + 1) * (P + 1)) + 4 * cA * (Bn + 1) + 20 * Mn + 20 * P + 16 := by
    rw [length_encLearnIn]
    nlinarith only [hnP, hS_enc_le, hρc_len]
  have hlog_clkL_add : Nat.log 2 (clkL + 1) + 1 ≤ Nat.log 2 (CL + 1) + LB + 2 := by
    have h2 := log_mul_le CL (Bn + 1)
    have h3 : Nat.log 2 (Bn + 1 + 1) ≤ LB := by
      have hle : Bn + 1 + 1 ≤ (Bn + 1) * 2 := by linarith only []
      have hlog := Nat.log_mono_right (b := 2) hle
      rw [Nat.log_mul_base (by decide) (Nat.succ_ne_zero Bn)] at hlog
      exact hlog
    dsimp only [clkL]; rw [clockedClockL_eq]
    exact Nat.add_le_add_right (h2.trans (Nat.add_le_add_right (Nat.add_le_add_left h3 _) 1)) 1
  have hlog_clkL : Nat.log 2 (clkL + 1) + 1 ≤ (Nat.log 2 (CL + 1) + 3) * LB := by
    have hLB1 : 1 ≤ LB := Nat.succ_pos _; nlinarith only [hlog_clkL_add, hLB1]
  have hsimL_le : (descLen dL + listMax id xL + 2) ^ 6 *
      ((clkL + 1) * (Nat.log 2 (clkL + 1) + 1)) ≤ C_clk * ((Bn + 1) * LB) := by
    have hm1 : listMax id xL ≤ 1 := listMax_map_eBit_le_one _
    have hd6 : (descLen dL + listMax id xL + 2) ^ 6 ≤ (descLen dL + 3) ^ 6 :=
      Nat.pow_le_pow_left (by linarith only [hm1]) 6
    have hclk1 : clkL + 1 ≤ (CL + 1) * (Bn + 1) := by
      dsimp only [clkL]; rw [clockedClockL_eq]; nlinarith only []
    have hprod : (clkL + 1) * (Nat.log 2 (clkL + 1) + 1) ≤
        (CL + 1) * (Nat.log 2 (CL + 1) + 3) * ((Bn + 1) * LB) := by
      calc (clkL + 1) * (Nat.log 2 (clkL + 1) + 1)
          ≤ ((CL + 1) * (Bn + 1)) * ((Nat.log 2 (CL + 1) + 3) * LB) :=
            Nat.mul_le_mul hclk1 hlog_clkL
        _ = (CL + 1) * (Nat.log 2 (CL + 1) + 3) * ((Bn + 1) * LB) := by ring
    calc (descLen dL + listMax id xL + 2) ^ 6 * ((clkL + 1) * (Nat.log 2 (clkL + 1) + 1))
        ≤ (descLen dL + 3) ^ 6 * ((CL + 1) * (Nat.log 2 (CL + 1) + 3) * ((Bn + 1) * LB)) :=
          Nat.mul_le_mul hd6 hprod
      _ = ((descLen dL + 3) ^ 6 * ((CL + 1) * (Nat.log 2 (CL + 1) + 3))) * ((Bn + 1) * LB) := by
          ring
      _ ≤ C_clk * ((Bn + 1) * LB) := Nat.mul_le_mul_right _ hDL6_clk
  have heInL_le : (eIn (dL, xL, clkL)).length ≤
      2 * descLen dL + 6 * (encLearnIn ((n, S), ρc)).length + LB + Nat.log 2 (CL + 1) + 10 := by
    have hlen_e : (eIn (dL, xL, clkL)).length = 2 * descLen dL + 1 +
        (2 * (encList encUnary xL).length + 1 + (encNat clkL).length) := by
      dsimp only [eIn, descLen]; rw [length_encPair, length_encPair]
    rw [hlen_e]
    have h1 := length_encList_map_eBit_le (encLearnIn ((n, S), ρc))
    have h2 := clocked_len_log clkL
    linarith only [h1, h2, hlog_clkL_add]
  have hdcL : ((encNat Bn).length + 1) ^ bnd.dcL ≤ CK :=
    (hB_pow hdcL_d).trans (Nat.mul_le_mul hC_log_base hK_B)
  have hdm_s_CK : ((encNat s).length + (encNat kIdx).length + 2) ^ bnd.dm ≤ CK :=
    hdm_s.trans (Nat.mul_le_mul_right K hC_log_base)
  have hpair_ρsk : (encPair encBits encUnary (ρ, sk)).length ≤ 5 * CK + 2 := by
    rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
    linarith only [hρ_CK, hsk_le, hmk_CK]
  have hpair_ρmk : (encPair encBits encUnary (ρ, mk)).length ≤ 5 * CK + 2 := by
    rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
    linarith only [hρ_CK, hmk_CK]
  have hpair_yDs : (encPair encBits encUnary (yDrop, s)).length ≤ 5 * Mn + 1 := by
    rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
    have hd : yDrop.length ≤ y.length := by rw [List.length_drop]; omega
    linarith only [hd, hy_le, hs_le_Mn]
  have hpair_S : (encPair encBits (encPair encBits (encPair encUnary encBits))
      (yLbl, (z, (kIdx, ρidx)))).length ≤ 8 * CK + 8 := by
    rw [length_encPair, length_encPair, length_encPair, encBits_apply, encBits_apply,
      encUnary_apply, List.length_replicate, encBits_apply]
    change 2 * yLbl.length + 1 + (2 * n + 1 + (2 * kIdx + 1 + ρidx.length)) ≤ _
    linarith only [hyLbl_len, hK_M, hnP, hK_P, hkK, hρidx_len, hmk_CK, hK_CK]
  have hchunk_CK : (encList encBits (chunkPrefix kIdx z ρidx)).length ≤ CK := by
    have h1 : 4 * (M0 + 2) ≤ C_base :=
      (Nat.mul_le_mul_right (M0 + 2) (by decide : 4 ≤ 240)).trans h240M0_base
    exact hchunk_enc.trans (Nat.mul_le_mul h1 hK_MP)
  have hlearn_CK : 6 * (encLearnIn ((n, S), ρc)).length ≤ 4 * CK + C_base := by
    have h4 : 240 * (M0 + 2) * ((Mn + 1) * (P + 1)) ≤ CK := Nat.mul_le_mul h240M0_base hK_MP
    have h5 : 24 * cA * (Bn + 1) ≤ CK := Nat.mul_le_mul h24cA_base hK_B
    have h6 : 6 * (40 * (M0 + 2) * ((Mn + 1) * (P + 1)) + 4 * cA * (Bn + 1) +
        20 * Mn + 20 * P + 16) =
        240 * (M0 + 2) * ((Mn + 1) * (P + 1)) + 24 * cA * (Bn + 1) +
        120 * Mn + 120 * P + 96 := by ring
    have h7 : 120 * Mn ≤ CK := Nat.mul_le_mul h120_base ((Nat.le_succ Mn).trans hK_M)
    have h9 : 120 * P ≤ CK := Nat.mul_le_mul h120_base ((Nat.le_succ P).trans hK_P)
    linarith only [hencLearn_le, h4, h5, h6, h7, h9, h120_base]
  have hsimL_CK : (descLen dL + listMax id xL + 2) ^ 6 *
      ((clkL + 1) * (Nat.log 2 (clkL + 1) + 1)) ≤ CK :=
    hsimL_le.trans (Nat.mul_le_mul hC_clk_base hK_BL)
  have hT_sUn_bd : bnd.T_sUn ((z, ρ), y) ≤ 46 * CK + 46 * C_base := by
    rw [bnd.hT_sUn]; change bnd.T_sNat ((z, ρ), y) + s ≤ _
    linarith only [hT_sNat_bd, hs_le_Mn, hK_M, hK_CK]
  have hT_Rnat_bd : bnd.T_Rnat ((z, ρ), y) ≤ 22 * CK + 22 * C_base := by
    rw [bnd.hT_Rnat]
    change ((clockedEAM ((z, ρ), y)).length + Tℓ z + ℓ n) + E.rateConst * ℓ n ≤ _
    linarith only [hEAM_K, hTℓ_CK, hℓK, hRK, hC_pos]
  have hT_kIdx_bd : bnd.T_kIdx ((z, ρ), y) ≤ 22 * CK + 22 * C_base := by
    rw [bnd.hT_kIdx]; exact hT_Rnat_bd
  have hT_sk_bd : bnd.T_sk ((z, ρ), y) ≤ 74 * CK + 74 * C_base := by
    rw [bnd.hT_sk]
    change (bnd.T_sUn ((z, ρ), y) + bnd.T_kIdx ((z, ρ), y)) +
      (s + kIdx + sk + ((encNat s).length + (encNat kIdx).length + 2) ^ bnd.dm) ≤ _
    linarith only [hT_sUn_bd, hT_kIdx_bd, hs_le_Mn, hK_M, hK_CK, hkK, hsk_le, hmk_CK, hdm_s_CK]
  have hT_mk_bd : bnd.T_mk ((z, ρ), y) ≤ 46 * CK + 46 * C_base := by
    rw [bnd.hT_mk]
    change (bnd.T_m ((z, ρ), y) + bnd.T_kIdx ((z, ρ), y)) +
      (Mn + kIdx + mk + ((encNat Mn).length + (encNat kIdx).length + 2) ^ bnd.dm) ≤ _
    linarith only [hT_m_bd, hT_kIdx_bd, hK_M, hK_CK, hkK, hmk_CK, hdm_Mn]
  have hT_ρidx_bd : bnd.T_ρidx ((z, ρ), y) ≤ 98 * CK + 98 * C_base := by
    rw [bnd.hT_ρidx]
    change ((clockedEAM ((z, ρ), y)).length + bnd.T_sk ((z, ρ), y)) +
      (encPair encBits encUnary (ρ, sk)).length ≤ _
    linarith only [hEAM_K, hT_sk_bd, hpair_ρsk, hC_pos]
  have hT_ρc_bd : bnd.T_ρc ((z, ρ), y) ≤ 70 * CK + 70 * C_base := by
    rw [bnd.hT_ρc]
    change ((clockedEAM ((z, ρ), y)).length + bnd.T_mk ((z, ρ), y)) +
      (encPair encBits encUnary (ρ, mk)).length ≤ _
    linarith only [hEAM_K, hT_mk_bd, hpair_ρmk, hC_pos]
  have hT_yDrop_bd : bnd.T_yDrop ((z, ρ), y) ≤ 44 * CK + 44 * C_base := by
    rw [bnd.hT_yDrop]
    change ((clockedEAM ((z, ρ), y)).length + bnd.T_wS ((z, ρ), y)) +
      (encPair encBits encUnary (y, wS)).length ≤ _
    linarith only [hEAM_K, hT_wS_bd, hpair_y_wS, hK_M, hK_CK, hC_pos]
  have hT_yLbl_bd : bnd.T_yLbl ((z, ρ), y) ≤ 98 * CK + 98 * C_base := by
    rw [bnd.hT_yLbl]
    change (bnd.T_yDrop ((z, ρ), y) + bnd.T_sUn ((z, ρ), y)) +
      (encPair encBits encUnary (yDrop, s)).length ≤ _
    linarith only [hT_yDrop_bd, hT_sUn_bd, hpair_yDs, hK_M, hK_CK, hC_pos]
  have hT_S_bd : bnd.T_S ((z, ρ), y) ≤ 260 * CK + 260 * C_base := by
    rw [bnd.hT_S]
    change (bnd.T_yLbl ((z, ρ), y) +
      ((clockedEAM ((z, ρ), y)).length + (bnd.T_kIdx ((z, ρ), y) + bnd.T_ρidx ((z, ρ), y)))) +
      ((encPair encBits (encPair encBits (encPair encUnary encBits))
        (yLbl, (z, (kIdx, ρidx)))).length +
        (encList encBits (chunkPrefix kIdx z ρidx)).length) ≤ _
    linarith only [hT_yLbl_bd, hEAM_K, hT_kIdx_bd, hT_ρidx_bd, hpair_S, hchunk_CK, hC_pos]
  have hT_B_bd : bnd.T_B ((z, ρ), y) ≤ 18 * CK + 18 * C_base := by
    rw [bnd.hT_B]; change (clockedEAM ((z, ρ), y)).length + TB n ≤ _
    linarith only [hEAM_K, hK_TB, hK_CK, hC_pos]
  have hT_resL_bd : bnd.T_resL ((z, ρ), y) ≤ 450 * CK + 450 * C_base := by
    rw [bnd.hT_resL]
    change ((clockedEAM ((z, ρ), y)).length +
      ((((clockedEAM ((z, ρ), y)).length + bnd.T_S ((z, ρ), y)) + bnd.T_ρc ((z, ρ), y)) +
        (bnd.T_B ((z, ρ), y) + ((encNat Bn).length + 1) ^ bnd.dcL))) +
      ((eIn (dL, xL, clkL)).length +
        (descLen dL + listMax id xL + 2) ^ 6 * ((clkL + 1) * (Nat.log 2 (clkL + 1) + 1))) ≤ _
    have hLB_K : LB ≤ K := (Nat.le_mul_of_pos_left LB (Nat.succ_pos Bn)).trans hK_BL
    linarith only [hEAM_K, hT_S_bd, hT_ρc_bd, hT_B_bd, hdcL, heInL_le, hdL_base, hlearn_CK,
      hLB_K, hK_CK, hlog_CL_le, hC_clk_base, hsimL_CK, hC_pos]
  have hh_len : (unmapEBit resL.1).length ≤
      C_base * ((Mn + 1) * (P + 1) + (Bn + 1) * LB) + C_base := by
    have h1 : (unmapEBit resL.1).length ≤ (eOut resL).length := by
      have hlen1 : (unmapEBit resL.1).length ≤ (encList encUnary resL.1).length := by
        rw [length_unmapEBit]; exact length_le_length_encList encUnary resL.1
      have hlen2 : (encList encUnary resL.1).length ≤ (eOut resL).length := by
        dsimp only [eOut]; rw [length_encPair]
        exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
          ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
      exact hlen1.trans hlen2
    have h2 := bnd.hcU_len (dL, xL, clkL)
    have htime_resL : (eIn (dL, xL, clkL)).length +
        (descLen dL + listMax id xL + 2) ^ 6 * ((clkL + 1) * (Nat.log 2 (clkL + 1) + 1)) + 1 ≤
        (300 * (M0 + 2) + 30 * cA + C_clk + 200) *
          ((Mn + 1) * (P + 1) + (Bn + 1) * LB) + 2 * descLen dL + C_clk + 200 := by
      have hP1 : P ≤ (Mn + 1) * (P + 1) := by nlinarith only []
      have hM1 : Mn ≤ (Mn + 1) * (P + 1) := by nlinarith only []
      have hB1 : Bn + 1 ≤ (Bn + 1) * LB := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hL1 : LB ≤ (Bn + 1) * LB := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      nlinarith only [heInL_le, hencLearn_le, hsimL_le, hlog_CL_le, hP1, hM1, hB1, hL1]
    calc (unmapEBit resL.1).length ≤ (eOut resL).length := h1
      _ ≤ bnd.cU_len * ((eIn (dL, xL, clkL)).length +
            (descLen dL + listMax id xL + 2) ^ 6 *
              ((clkL + 1) * (Nat.log 2 (clkL + 1) + 1)) + 1) := h2
      _ ≤ bnd.cU_len * ((300 * (M0 + 2) + 30 * cA + C_clk + 200) *
            ((Mn + 1) * (P + 1) + (Bn + 1) * LB) + 2 * descLen dL + C_clk + 200) :=
          Nat.mul_le_mul_left _ htime_resL
      _ = (bnd.cU_len * (300 * (M0 + 2) + 30 * cA + C_clk + 200)) *
            ((Mn + 1) * (P + 1) + (Bn + 1) * LB) +
            bnd.cU_len * (2 * descLen dL + C_clk + 200) := by ring
      _ ≤ C_base * ((Mn + 1) * (P + 1) + (Bn + 1) * LB) + C_base :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hcoeff) hconst
  exact ⟨hT_Rnat_bd, hT_kIdx_bd, hT_B_bd, hT_resL_bd, hh_len⟩

/-- Phase 3 runtime helper: bounds `bnd.T_ycw` (the `queryCodeword` loop + `hPack` construction)
in terms of `CK = C_base * K` and `QK = C_q * K`. -/
private theorem clocked_ycw_bound {ℓ m B coins : ℕ → ℕ} {V : List Bool × List Bool → Bool}
    (E : EfficientBinaryECC) {dL dE : Desc} {CL CE : ℕ}
    {Tℓ : List Bool → ℕ} {Tv : List Bool × List Bool → ℕ} {Tc Tm TB : ℕ → ℕ}
    (bnd : ClockedAMTimeBundle E ℓ m B coins V dL dE CL CE Tℓ Tv Tc Tm TB)
    {z ρ y : List Bool} {P K M0 C_log C_clk C_base C_q d Clog : ℕ}
    (hnP : z.length ≤ P)
    (hK_Pd : (P + 1) ^ d ≤ K)
    (hK_main : (P + 1) * ((m z.length + 1) * (P + 1) +
      (B z.length + 1) * (Nat.log 2 (B z.length + 1) + 1) ^ 2) ≤ K)
    (hK_P : P + 1 ≤ K)
    (hK_BL : (B z.length + 1) * (Nat.log 2 (B z.length + 1) + 1) ≤ K)
    (hK_B : B z.length + 1 ≤ K)
    (hR_le : E.rateConst * ℓ z.length ≤ M0 * (P + 1))
    (hkIdx_le : idxBits E ℓ z.length ≤ M0 * (P + 1))
    (hC_pos : 1 ≤ C_base) (hC_log_base : C_log ≤ C_base) (h10M0_base : 10 * (M0 + 1) ≤ C_base)
    (hdE_le : descLen dE ≤ C_base)
    (hEAM_K : (clockedEAM ((z, ρ), y)).length ≤ 16 * (C_base * K) + 8)
    (hT_Rnat_bd : bnd.T_Rnat ((z, ρ), y) ≤ 22 * (C_base * K) + 22 * C_base)
    (hT_kIdx_bd : bnd.T_kIdx ((z, ρ), y) ≤ 22 * (C_base * K) + 22 * C_base)
    (hT_B_bd : bnd.T_B ((z, ρ), y) ≤ 18 * (C_base * K) + 18 * C_base)
    (hT_resL_bd : bnd.T_resL ((z, ρ), y) ≤ 450 * (C_base * K) + 450 * C_base)
    (hpow_nat : ∀ {a deg : ℕ}, deg ≤ d → ((encNat a).length + 2) ^ deg ≤ 2 ^ d * Clog * (a + 1))
    (hB_pow : ∀ {deg : ℕ}, deg ≤ d →
      ((encNat (B z.length)).length + 1) ^ deg ≤ C_log * (B z.length + 1))
    (hClog_ce : 2 ^ d * Clog * (2 * CE + 1) ≤ C_log)
    (hDE6_clk : (descLen dE + 3) ^ 6 * ((2 * CE + 1) * (Nat.log 2 (2 * CE + 2) + 5)) ≤ C_clk)
    (hCq_sum : (M0 + 1) * (2 * M0 + 2) ^ (d - 1) + (M0 + 1) * (95 * C_base + C_clk) +
      (M0 + 1) * (95 * C_base) ≤ C_q)
    (hd_dbv : bnd.dbv ≤ d) (hd_dq : bnd.dq ≤ d - 1) (hd_dcE : bnd.dcE ≤ d)
    (hd_drev : bnd.drev ≤ d) (hd1 : 1 ≤ d)
    (hh_len :
      let n := z.length
      let Mn := m n
      let Bn := B n
      let LB := Nat.log 2 (Bn + 1) + 1
      let wS := Nat.size Mn
      let s := BitString.binaryValue (y.take wS)
      let kIdx := idxBits E ℓ n
      let S := buildSample kIdx z (ρ.take (s * kIdx)) ((y.drop wS).take s)
      let ρc := ρ.drop (Mn * kIdx)
      let resL := Universal.universal (dL, (encLearnIn ((n, S), ρc)).map eBit, clockedClockL CL Bn)
      (unmapEBit resL.1).length ≤ C_base * ((Mn + 1) * (P + 1) + (Bn + 1) * LB) + C_base) :
    bnd.T_ycw ((z, ρ), y) ≤ 650 * (C_base * K) + C_q * K + 650 * C_base + C_q := by
  set n := z.length
  set Mn := m n
  set Bn := B n
  set LB := Nat.log 2 (Bn + 1) + 1
  set wS := Nat.size Mn
  set s := BitString.binaryValue (y.take wS)
  set R := E.rateConst * ℓ n
  set kIdx := idxBits E ℓ n
  set S := buildSample kIdx z (ρ.take (s * kIdx)) ((y.drop wS).take s)
  set ρc := ρ.drop (Mn * kIdx)
  set resL := Universal.universal (dL, (encLearnIn ((n, S), ρc)).map eBit, clockedClockL CL Bn)
  set h := unmapEBit resL.1
  set clkE := clockedClockE CE Bn
  set hPack := frame h ++ (encNat clkE).reverse
  set CK := C_base * K
  set QK := C_q * K
  set U := (Mn + 1) * (P + 1) + (Bn + 1) * LB
  set W := (Mn + 1) * (P + 1) + (Bn + 1) * LB ^ 2
  set CU := C_base * U
  have hP1_U : P + 1 ≤ U := (Nat.le_mul_of_pos_left _ (Nat.succ_pos Mn)).trans (Nat.le_add_right ..)
  have hU_W : U ≤ W := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by nlinarith only [])) _
  have hCU_CW : CU ≤ C_base * W := Nat.mul_le_mul_left C_base hU_W
  have h10_base : 10 ≤ C_base := by omega
  have h5nk_CU : 5 * n + kIdx ≤ CU := by
    have h1 : 5 * n + kIdx ≤ (10 * (M0 + 1)) * (P + 1) := by nlinarith only [hnP, hkIdx_le]
    exact h1.trans (Nat.mul_le_mul h10M0_base hP1_U)
  have h3R_CU : 3 * R + 6 * n + 2 * kIdx ≤ CU := by
    have h1 : 3 * R + 6 * n + 2 * kIdx ≤ (10 * (M0 + 1)) * (P + 1) := by
      nlinarith only [hR_le, hnP, hkIdx_le]
    exact h1.trans (Nat.mul_le_mul h10M0_base hP1_U)
  have hclkE_eq : clkE = CE * ((Bn + 1) * LB + 1) := by
    dsimp only [clkE, LB]; rw [clockedClockE_eq, size_succ_eq_log_succ]
  have hclkE_le : clkE + 1 ≤ (2 * CE + 1) * ((Bn + 1) * LB) := by
    rw [hclkE_eq]
    have h1 : 1 ≤ (Bn + 1) * LB := Nat.succ_le_of_lt (by positivity)
    nlinarith only [h1]
  have hlog_clkE : Nat.log 2 (clkE + 1) + 1 ≤ (Nat.log 2 (2 * CE + 2) + 5) * LB := by
    have hsq : (Bn + 1) * LB ≤ (Bn + 1) * (Bn + 1) :=
      Nat.mul_le_mul_left _ (Nat.log_lt_self 2 (Nat.succ_ne_zero Bn))
    have h1 : clkE + 1 ≤ (2 * CE + 1) * ((Bn + 1) * (Bn + 1)) + 1 := by
      nlinarith only [hclkE_le, hsq]
    have h2 := (Nat.log_mono_right (b := 2) h1).trans
      (log_mul_le (2 * CE + 1) ((Bn + 1) * (Bn + 1)))
    have h3 : Nat.log 2 ((Bn + 1) * (Bn + 1) + 1) ≤ 2 * LB + 1 := by
      have h0 := log_mul_le (Bn + 1) (Bn + 1)
      have hlb : Nat.log 2 (Bn + 1 + 1) ≤ LB := by
        have hle : Bn + 1 + 1 ≤ (Bn + 1) * 2 := by linarith only []
        have := Nat.log_mono_right (b := 2) hle
        rw [Nat.log_mul_base (by decide) (Nat.succ_ne_zero Bn)] at this; exact this
      linarith only [h0, hlb]
    have hLB1 : 1 ≤ LB := Nat.succ_pos _
    nlinarith only [h2, h3, hLB1]
  have hclkE_len_pow : ∀ {deg : ℕ}, deg ≤ d →
      ((encNat clkE).length + 1) ^ deg ≤ C_log * ((Bn + 1) * LB) := by
    intro deg hdeg
    have h1 : ((encNat clkE).length + 1) ^ deg ≤ ((encNat clkE).length + 2) ^ deg :=
      Nat.pow_le_pow_left (Nat.le_succ _) deg
    have h2 := hpow_nat (a := clkE) hdeg
    have h3 : 2 ^ d * Clog * (clkE + 1) ≤ 2 ^ d * Clog * ((2 * CE + 1) * ((Bn + 1) * LB)) :=
      Nat.mul_le_mul_left _ hclkE_le
    exact h1.trans (h2.trans (h3.trans (by
      have heq : 2 ^ d * Clog * ((2 * CE + 1) * ((Bn + 1) * LB)) =
          (2 ^ d * Clog * (2 * CE + 1)) * ((Bn + 1) * LB) := by ring
      rw [heq]; exact Nat.mul_le_mul_right _ hClog_ce)))
  have hcl : (encNat clkE).length ≤ CU := by
    have h1 := hclkE_len_pow (deg := 1) hd1
    have h2 : (encNat clkE).length ≤ C_log * ((Bn + 1) * LB) := by
      simpa using (Nat.le_succ _).trans h1
    exact h2.trans (Nat.mul_le_mul hC_log_base (Nat.le_add_left ..))
  have hsimE_le : (descLen dE + 1 + 2) ^ 6 * ((clkE + 1) * (Nat.log 2 (clkE + 1) + 1)) ≤
      C_clk * ((Bn + 1) * LB ^ 2) := by
    have h1 : (clkE + 1) * (Nat.log 2 (clkE + 1) + 1) ≤
        ((2 * CE + 1) * (Nat.log 2 (2 * CE + 2) + 5)) * ((Bn + 1) * LB ^ 2) := by
      calc (clkE + 1) * (Nat.log 2 (clkE + 1) + 1)
          ≤ ((2 * CE + 1) * ((Bn + 1) * LB)) * ((Nat.log 2 (2 * CE + 2) + 5) * LB) :=
            Nat.mul_le_mul hclkE_le hlog_clkE
        _ = ((2 * CE + 1) * (Nat.log 2 (2 * CE + 2) + 5)) * ((Bn + 1) * LB ^ 2) := by ring
    calc (descLen dE + 1 + 2) ^ 6 * ((clkE + 1) * (Nat.log 2 (clkE + 1) + 1))
        ≤ (descLen dE + 3) ^ 6 *
            (((2 * CE + 1) * (Nat.log 2 (2 * CE + 2) + 5)) * ((Bn + 1) * LB ^ 2)) :=
          Nat.mul_le_mul le_rfl h1
      _ = ((descLen dE + 3) ^ 6 * ((2 * CE + 1) * (Nat.log 2 (2 * CE + 2) + 5))) *
            ((Bn + 1) * LB ^ 2) := by ring
      _ ≤ C_clk * ((Bn + 1) * LB ^ 2) := Nat.mul_le_mul_right _ hDE6_clk
  have hh_len' : h.length ≤ CU + C_base := hh_len
  have hhPack_len : hPack.length ≤ 3 * CU + 3 * C_base := by
    simp only [hPack, List.length_append, length_frame, List.length_reverse]
    linarith only [hh_len', hcl, hC_pos]
  have hTeSup_le : ((Finset.range (R + 1)).sup fun i =>
        bnd.Tev ((n, hPack), z ++ BitString.binaryWord kIdx i ++ [])) ≤
      75 * CU + C_clk * ((Bn + 1) * LB ^ 2) + 75 * C_base := by
    refine Finset.sup_le fun i hi => ?_
    have htev := bnd.hTev_le ((n, hPack), z ++ BitString.binaryWord kIdx i ++ [])
    have hi_lt : i < 2 ^ kIdx := lt_of_le_of_lt (by simpa [Finset.mem_range] using hi)
      (lt_two_pow_idxBits E ℓ n)
    have hxq_len : (z ++ BitString.binaryWord kIdx i ++ []).length = n + kIdx := by
      rw [List.append_nil, List.length_append, BitString.length_binaryWord hi_lt]
    have hunf : unframe hPack = h := unframe_frame_append h _
    have htail : unframeTail hPack = (encNat clkE).reverse := unframeTail_frame_append h _
    have hclki : BitString.binaryValue (unframeTail hPack) = clkE := by
      rw [htail, encNat_apply, BitString.binaryValue_reverse_bits]
    dsimp only at htev
    rw [hunf, hclki] at htev
    have htail_len : (unframeTail hPack).length = (encNat clkE).length := by
      rw [htail, List.length_reverse]
    have hbv_bd : ((unframeTail hPack).length + 1) ^ bnd.dbv ≤ CU := by
      rw [htail_len]
      exact (hclkE_len_pow hd_dbv).trans (Nat.mul_le_mul hC_log_base (Nat.le_add_left ..))
    have hep_len : (encEvalIn ((n, hPack), z ++ BitString.binaryWord kIdx i ++ [])).length ≤
        7 * CU + 7 * C_base := by
      rw [length_encEvalIn, hxq_len]
      linarith only [h5nk_CU, hhPack_len, h10_base]
    have hxi_len : (encList encUnary
        ((encEvalIn ((n, h), z ++ BitString.binaryWord kIdx i ++ [])).map eBit)).length ≤
        9 * CU + 9 * C_base := by
      have h1 := length_encList_map_eBit_le
        (encEvalIn ((n, h), z ++ BitString.binaryWord kIdx i ++ []))
      have h2 : (encEvalIn ((n, h), z ++ BitString.binaryWord kIdx i ++ [])).length ≤
          3 * CU + 3 * C_base := by
        rw [length_encEvalIn, hxq_len]
        linarith only [h5nk_CU, hh_len', h10_base]
      linarith only [h1, h2]
    have heInE_len : (eIn (dE,
        (encEvalIn ((n, h), z ++ BitString.binaryWord kIdx i ++ [])).map eBit, clkE)).length ≤
        19 * CU + 21 * C_base := by
      have hlen_e : (eIn (dE, (encEvalIn ((n, h),
          z ++ BitString.binaryWord kIdx i ++ [])).map eBit, clkE)).length =
          2 * descLen dE + 1 + (2 * (encList encUnary ((encEvalIn ((n, h),
            z ++ BitString.binaryWord kIdx i ++ [])).map eBit)).length + 1 +
            (encNat clkE).length) := by
        dsimp only [eIn, descLen]; rw [length_encPair, length_encPair]
      rw [hlen_e]
      linarith only [hdE_le, hxi_len, hcl, h10_base]
    have hm1 : listMax id ((encEvalIn ((n, h),
        z ++ BitString.binaryWord kIdx i ++ [])).map eBit) ≤ 1 := listMax_map_eBit_le_one _
    have hsim_i : (descLen dE + listMax id ((encEvalIn ((n, h),
        z ++ BitString.binaryWord kIdx i ++ [])).map eBit) + 2) ^ 6 *
        ((clkE + 1) * (Nat.log 2 (clkE + 1) + 1)) ≤ C_clk * ((Bn + 1) * LB ^ 2) :=
      (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hm1 _) 2) 6)).trans
        hsimE_le
    linarith only [htev, hep_len, hbv_bd, heInE_len, hsim_i, hC_pos]
  have hq_iter : (R + 1) *
      ((encPair encNat (encPair (encPair encUnary encBits)
        (encPair encUnary (encPair encBits encBits)))
        (R, ((n, hPack), (kIdx, (z, []))))).length + R +
        (kIdx + (encNat R).length + 2) ^ bnd.dq +
        ((Finset.range (R + 1)).sup fun i =>
          bnd.Tev ((n, hPack), z ++ BitString.binaryWord kIdx i ++ []))) ≤ QK + C_q := by
    have hR1 : R + 1 ≤ (M0 + 1) * (P + 1) := by nlinarith only [hR_le]
    have hRnat : (encNat R).length ≤ R := length_encNat_le R
    have hencQ_le : (encPair encNat (encPair (encPair encUnary encBits)
        (encPair encUnary (encPair encBits encBits)))
        (R, ((n, hPack), (kIdx, (z, []))))).length + R ≤
        20 * CU + 20 * C_base := by
      rw [length_encPair, length_encPair, length_encPair, length_encPair, length_encPair]
      dsimp only
      rw [encUnary_apply, List.length_replicate, encUnary_apply, List.length_replicate,
        encBits_apply, encBits_apply, encBits_apply, List.length_nil]
      linarith only [hRnat, h3R_CU, hhPack_len, h10_base]
    have hdq_le : (kIdx + (encNat R).length + 2) ^ bnd.dq ≤
        (2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) := by
      have hbase : kIdx + (encNat R).length + 2 ≤ (2 * M0 + 2) * (P + 1) := by
        nlinarith only [hkIdx_le, hRnat, hR_le]
      calc (kIdx + (encNat R).length + 2) ^ bnd.dq
          ≤ ((2 * M0 + 2) * (P + 1)) ^ bnd.dq := Nat.pow_le_pow_left hbase bnd.dq
        _ ≤ ((2 * M0 + 2) * (P + 1)) ^ (d - 1) :=
            Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hd_dq
        _ = (2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) := mul_pow ..
    have hP_pow : (P + 1) * (P + 1) ^ (d - 1) = (P + 1) ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd1]
    have hinner : (encPair encNat (encPair (encPair encUnary encBits)
        (encPair encUnary (encPair encBits encBits)))
        (R, ((n, hPack), (kIdx, (z, []))))).length + R +
        (kIdx + (encNat R).length + 2) ^ bnd.dq +
        ((Finset.range (R + 1)).sup fun i =>
          bnd.Tev ((n, hPack), z ++ BitString.binaryWord kIdx i ++ [])) ≤
        (2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) +
          (95 * C_base + C_clk) * W + 95 * C_base := by
      have hclk_W : C_clk * ((Bn + 1) * LB ^ 2) ≤ C_clk * W :=
        Nat.mul_le_mul_left C_clk (Nat.le_add_left ..)
      have hdist_W : (95 * C_base + C_clk) * W = 95 * (C_base * W) + C_clk * W := by ring
      linarith only [hencQ_le, hdq_le, hTeSup_le, hCU_CW, hclk_W, hdist_W]
    have hmul_inner := Nat.mul_le_mul hR1 hinner
    have hterm1 : ((M0 + 1) * (P + 1)) * ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1)) ≤
        ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * K := by
      have heq : ((M0 + 1) * (P + 1)) * ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1)) =
          ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * ((P + 1) * (P + 1) ^ (d - 1)) := by ring
      rw [heq, hP_pow]; exact Nat.mul_le_mul_left _ hK_Pd
    have hterm2 : ((M0 + 1) * (P + 1)) * ((95 * C_base + C_clk) * W) ≤
        ((M0 + 1) * (95 * C_base + C_clk)) * K := by
      have heq : ((M0 + 1) * (P + 1)) * ((95 * C_base + C_clk) * W) =
          ((M0 + 1) * (95 * C_base + C_clk)) * ((P + 1) * W) := by ring
      rw [heq]; exact Nat.mul_le_mul_left _ hK_main
    have hterm3 : ((M0 + 1) * (P + 1)) * (95 * C_base) ≤ ((M0 + 1) * (95 * C_base)) * K := by
      have heq : ((M0 + 1) * (P + 1)) * (95 * C_base) = ((M0 + 1) * (95 * C_base)) * (P + 1) := by
        ring
      rw [heq]; exact Nat.mul_le_mul_left _ hK_P
    have hdist : ((M0 + 1) * (P + 1)) *
        ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1) +
          (95 * C_base + C_clk) * W + 95 * C_base) =
        ((M0 + 1) * (P + 1)) * ((2 * M0 + 2) ^ (d - 1) * (P + 1) ^ (d - 1)) +
        ((M0 + 1) * (P + 1)) * ((95 * C_base + C_clk) * W) +
        ((M0 + 1) * (P + 1)) * (95 * C_base) := by ring
    have hsum_QK :
        ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * K +
        ((M0 + 1) * (95 * C_base + C_clk)) * K +
        ((M0 + 1) * (95 * C_base)) * K ≤ QK := by
      have hmul_q := Nat.mul_le_mul_right K hCq_sum
      have heq2 : ((M0 + 1) * (2 * M0 + 2) ^ (d - 1) +
          (M0 + 1) * (95 * C_base + C_clk) + (M0 + 1) * (95 * C_base)) * K =
          ((M0 + 1) * (2 * M0 + 2) ^ (d - 1)) * K +
          ((M0 + 1) * (95 * C_base + C_clk)) * K +
          ((M0 + 1) * (95 * C_base)) * K := by ring
      dsimp only [QK]; linarith only [hmul_q, heq2]
    linarith only [hmul_inner, hdist, hterm1, hterm2, hterm3, hsum_QK, Nat.zero_le C_q]
  have hdcE : ((encNat Bn).length + 1) ^ bnd.dcE ≤ CK :=
    (hB_pow hd_dcE).trans (Nat.mul_le_mul hC_log_base hK_B)
  have hdrev : ((encNat clkE).length + 1) ^ bnd.drev ≤ CK :=
    (hclkE_len_pow hd_drev).trans (Nat.mul_le_mul hC_log_base hK_BL)
  have hT_h_bd : bnd.T_h ((z, ρ), y) ≤ 450 * CK + 450 * C_base := by
    rw [bnd.hT_h]; exact hT_resL_bd
  have hT_hPack_bd : bnd.T_hPack ((z, ρ), y) ≤ 500 * CK + 500 * C_base := by
    rw [bnd.hT_hPack]
    change bnd.T_h ((z, ρ), y) +
      ((bnd.T_B ((z, ρ), y) + ((encNat Bn).length + 1) ^ bnd.dcE) +
        ((encNat clkE).length + 1) ^ bnd.drev) ≤ _
    linarith only [hT_h_bd, hT_B_bd, hdcE, hdrev]
  rw [bnd.hT_ycw]
  change (bnd.T_Rnat ((z, ρ), y) + (((clockedEAM ((z, ρ), y)).length +
    bnd.T_hPack ((z, ρ), y)) + (bnd.T_kIdx ((z, ρ), y) +
      ((clockedEAM ((z, ρ), y)).length + (clockedEAM ((z, ρ), y)).length)))) +
    (R + 1) * ((encPair encNat (encPair (encPair encUnary encBits)
      (encPair encUnary (encPair encBits encBits)))
      (R, ((n, hPack), (kIdx, (z, []))))).length + R +
      (kIdx + (encNat R).length + 2) ^ bnd.dq +
      ((Finset.range (R + 1)).sup fun i =>
        bnd.Tev ((n, hPack), z ++ BitString.binaryWord kIdx i ++ []))) ≤ _
  linarith only [hT_Rnat_bd, hEAM_K, hT_hPack_bd, hT_kIdx_bd, hq_iter, hC_pos]

/-! ### 1. Clocked AM reduction (`claim_nondeterministic_reduction_of_le`) -/

/-- Opaque bundle of big-`O` constants for `claim_nondeterministic_reduction_of_le_at`, kept out of
the main theorem context so `whnf` never unfolds `6`th-power or nested constant definitions. -/
private structure ClockedConsts (d Clog M0 DL6 DE6 CL CE cA ct cU_len ce_dec descL descE : ℕ) where
  C_log : ℕ
  C_clk : ℕ
  C_base : ℕ
  C_q : ℕ
  C_dec : ℕ
  hC_pos : 1 ≤ C_base
  hC_log_base : C_log ≤ C_base
  hC_clk_base : C_clk ≤ C_base
  hcA_base : cA + ct ≤ C_base
  hcA1_base : cA + 1 ≤ C_base
  h240M0_base : 240 * (M0 + 2) ≤ C_base
  h24cA_base : 24 * cA ≤ C_base
  h120_base : 120 ≤ C_base
  h10M0_base : 10 * (M0 + 1) ≤ C_base
  hM0_le : M0 ≤ C_base
  hdL_base : descL ≤ C_base
  hdE_le : descE ≤ C_base
  h2d_Clog : 2 ^ d * Clog ≤ C_log
  hClog_ce : 2 ^ d * Clog * (2 * CE + 1) ≤ C_log
  hClog_sum : 2 ^ d * (Clog + (M0 + 2) ^ d) ≤ C_log
  hDL6_clk : DL6 * ((CL + 1) * (Nat.log 2 (CL + 1) + 3)) ≤ C_clk
  hDE6_clk : DE6 * ((2 * CE + 1) * (Nat.log 2 (2 * CE + 2) + 5)) ≤ C_clk
  hlog_CL_le : Nat.log 2 (CL + 1) ≤ C_clk
  hcoeff : cU_len * (300 * (M0 + 2) + 30 * cA + C_clk + 200) ≤ C_base
  hconst : cU_len * (2 * descL + C_clk + 200) ≤ C_base
  hCq_sum : (M0 + 1) * (2 * M0 + 2) ^ (d - 1) + (M0 + 1) * (95 * C_base + C_clk) +
    (M0 + 1) * (95 * C_base) ≤ C_q
  hM0d_dec : (M0 + 1) ^ d ≤ C_dec
  hce_dec_le : ce_dec * (M0 + 1) ^ d ≤ C_dec
  hce_le : ce_dec ≤ C_dec

private def clocked_consts_make (d Clog M0 DL6 DE6 CL CE cA ct cU_len ce_dec descL descE : ℕ) :
    ClockedConsts d Clog M0 DL6 DE6 CL CE cA ct cU_len ce_dec descL descE := by
  let C_log : ℕ := 2 ^ d * (Clog * (4 * (CL + CE + cA + 10)) + (M0 + 2) ^ d) + 10
  let C_clk : ℕ :=
    200 * (DL6 + DE6 + 1) * (CL + CE + 1) * (Nat.log 2 (CL + CE + 4) + 10) ^ 2 + 100
  let C_base : ℕ :=
    200 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10) *
      (cU_len + 1) * (descL + descE + 10) + 100
  let C_q : ℕ :=
    100 * (M0 + 1) * (2 * M0 + 2) ^ (d - 1) + 200 * (M0 + 1) * C_base +
      100 * (M0 + 1) * C_clk + 100
  let C_dec : ℕ := (ce_dec + 1) * (M0 + 1) ^ d + 10
  have hC_pos : 1 ≤ C_base := (by decide : 1 ≤ 100).trans (Nat.le_add_left 100 _)
  have hC_big : 2000 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10) ≤ C_base := by
    have h1 : 10 ≤ (cU_len + 1) * (descL + descE + 10) := by
      have := Nat.mul_le_mul (Nat.succ_pos cU_len) (Nat.le_add_left 10 (descL + descE))
      simpa using this
    have h2 := Nat.mul_le_mul_left (200 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10)) h1
    have h3 : 2000 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10) =
        200 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10) * 10 := by
      set X := C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10; ring
    have heq : 200 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10) *
        ((cU_len + 1) * (descL + descE + 10)) =
        200 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10) *
          (cU_len + 1) * (descL + descE + 10) := (Nat.mul_assoc ..).symm
    have h4 : 200 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10) *
        (cU_len + 1) * (descL + descE + 10) ≤ C_base := Nat.le_add_right _ 100
    rw [← heq] at h4
    exact (h3.trans_le h2).trans h4
  obtain ⟨hC_log_base, hC_clk_base, hM0_base, hcA_base, hcA1_base, h240M0_base, h24cA_base,
    h120_base⟩ := clocked_base_le hC_big
  have h10M0_base : 10 * (M0 + 1) ≤ C_base := by omega
  have hM0_le : M0 ≤ C_base := by omega
  have hdLE_base : descL + descE ≤ C_base := by
    have h1 : 1 ≤ 200 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10) * (cU_len + 1) :=
      Nat.succ_le_of_lt (by positivity)
    exact (Nat.le_add_right _ 10).trans
      ((Nat.le_mul_of_pos_left (descL + descE + 10) h1).trans (Nat.le_add_right _ 100))
  have hdL_base : descL ≤ C_base := (Nat.le_add_right ..).trans hdLE_base
  have hdE_le : descE ≤ C_base := (Nat.le_add_left ..).trans hdLE_base
  have h2d_Clog : 2 ^ d * Clog ≤ C_log :=
    (Nat.mul_le_mul_left (2 ^ d)
      ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.succ_pos _))).trans
        (Nat.le_add_right ..))).trans (Nat.le_add_right _ 10)
  have hClog_ce : 2 ^ d * Clog * (2 * CE + 1) ≤ C_log := by
    have hce : Clog * (2 * CE + 1) ≤ Clog * (4 * (CL + CE + cA + 10)) + (M0 + 2) ^ d :=
      (Nat.mul_le_mul_left Clog (clocked_ce_le CL CE cA).1).trans (Nat.le_add_right ..)
    have hmul := Nat.mul_le_mul_left (2 ^ d) hce
    rw [← Nat.mul_assoc] at hmul
    exact hmul.trans (Nat.le_add_right _ 10)
  have hClog_sum : 2 ^ d * (Clog + (M0 + 2) ^ d) ≤ C_log := by
    have hmul : Clog ≤ Clog * (4 * (CL + CE + cA + 10)) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.succ_pos _))
    exact (Nat.mul_le_mul_left (2 ^ d) (Nat.add_le_add_right hmul ((M0 + 2) ^ d))).trans
      (Nat.le_add_right _ 10)
  have hCclk_200 : (DL6 + DE6 + 1) * (CL + CE + 1) *
      (Nat.log 2 (CL + CE + 4) + 10) ^ 2 ≤ C_clk := by
    dsimp only [C_clk]
    exact ((Nat.le_mul_of_pos_left _ (by decide : 0 < 200)).trans_eq (by ring)).trans
      (Nat.le_add_right _ 100)
  have hDL6_clk : DL6 * ((CL + 1) * (Nat.log 2 (CL + 1) + 3)) ≤ C_clk := by
    have hlog1 : Nat.log 2 (CL + 1) + 3 ≤ (Nat.log 2 (CL + CE + 4) + 10) ^ 2 := by
      have h0 := Nat.log_mono_right (b := 2) (by linarith only [] : CL + 1 ≤ CL + CE + 4)
      nlinarith only [h0]
    have h2 := Nat.mul_le_mul ((Nat.le_add_right DL6 DE6).trans (Nat.le_succ _))
      (Nat.mul_le_mul (by linarith only [] : CL + 1 ≤ CL + CE + 1) hlog1)
    have heq : (DL6 + DE6 + 1) * ((CL + CE + 1) * (Nat.log 2 (CL + CE + 4) + 10) ^ 2) =
        (DL6 + DE6 + 1) * (CL + CE + 1) * (Nat.log 2 (CL + CE + 4) + 10) ^ 2 := by ring
    exact (h2.trans_eq heq).trans hCclk_200
  have hDE6_clk : DE6 * ((2 * CE + 1) * (Nat.log 2 (2 * CE + 2) + 5)) ≤ C_clk := by
    have hlog2 : Nat.log 2 (2 * CE + 2) + 5 ≤ (Nat.log 2 (CL + CE + 4) + 10) ^ 2 := by
      have hlog := Nat.log_mono_right (b := 2) (clocked_ce_le CL CE cA).2.1
      rw [Nat.log_mul_base (by decide) (Nat.succ_ne_zero _)] at hlog
      nlinarith only [hlog]
    have hprod := Nat.mul_le_mul (Nat.le_add_left DE6 (DL6 + 1))
      (Nat.mul_le_mul (clocked_ce_le CL CE cA).2.2 hlog2)
    have heq : (DL6 + 1 + DE6) * (2 * (CL + CE + 1) * (Nat.log 2 (CL + CE + 4) + 10) ^ 2) =
        2 * ((DL6 + DE6 + 1) * (CL + CE + 1) * (Nat.log 2 (CL + CE + 4) + 10) ^ 2) := by ring
    have h200 : 2 * ((DL6 + DE6 + 1) * (CL + CE + 1) * (Nat.log 2 (CL + CE + 4) + 10) ^ 2) ≤
        200 * (DL6 + DE6 + 1) * (CL + CE + 1) * (Nat.log 2 (CL + CE + 4) + 10) ^ 2 :=
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 200)).trans_eq (by ring)
    exact (hprod.trans_eq heq).trans (h200.trans (Nat.le_add_right _ 100))
  have hlog_CL_le : Nat.log 2 (CL + 1) ≤ C_clk := by
    have h1 : Nat.log 2 (CL + 1) ≤ CL + 1 := Nat.log_le_self ..
    have h2 : 1 ≤ (DL6 + DE6 + 1) * (Nat.log 2 (CL + CE + 4) + 10) ^ 2 :=
      Nat.succ_le_of_lt (by positivity)
    have h3 : CL + 1 ≤ (DL6 + DE6 + 1) * (CL + CE + 1) * (Nat.log 2 (CL + CE + 4) + 10) ^ 2 := by
      have hmul := Nat.mul_le_mul_left (CL + CE + 1) h2; nlinarith only [hmul]
    exact (h1.trans h3).trans hCclk_200
  have hC_mul : ∀ {x : ℕ}, x ≤ 200 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10) *
      (descL + descE + 10) → cU_len * x ≤ C_base := fun hx => by
    have h2 := Nat.mul_le_mul (Nat.le_succ cU_len) hx
    have heq : (cU_len + 1) * (200 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10) *
        (descL + descE + 10)) =
        200 * (C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10) *
          (cU_len + 1) * (descL + descE + 10) := by
      set X := C_log + C_clk + cA + ct + (M0 + 1) ^ 2 + 10; ring
    rw [Nat.succ_eq_add_one] at h2
    exact (h2.trans_eq heq).trans (Nat.le_add_right _ 100)
  have hcoeff : cU_len * (300 * (M0 + 2) + 30 * cA + C_clk + 200) ≤ C_base :=
    hC_mul (by nlinarith only [])
  have hconst : cU_len * (2 * descL + C_clk + 200) ≤ C_base :=
    hC_mul (by nlinarith only [])
  have hCq_sum : (M0 + 1) * (2 * M0 + 2) ^ (d - 1) + (M0 + 1) * (95 * C_base + C_clk) +
      (M0 + 1) * (95 * C_base) ≤ C_q := by
    have heq : (M0 + 1) * (2 * M0 + 2) ^ (d - 1) + (M0 + 1) * (95 * C_base + C_clk) +
        (M0 + 1) * (95 * C_base) + (99 * (M0 + 1) * (2 * M0 + 2) ^ (d - 1) +
        10 * (M0 + 1) * C_base + 99 * (M0 + 1) * C_clk + 100) = C_q := by
      dsimp only [C_q]; ring
    exact (Nat.le_add_right _ _).trans_eq heq
  have hM0d_dec : (M0 + 1) ^ d ≤ C_dec :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos ce_dec)).trans (Nat.le_add_right _ 10)
  have hce_dec_le : ce_dec * (M0 + 1) ^ d ≤ C_dec :=
    (Nat.mul_le_mul_right ((M0 + 1) ^ d) (Nat.le_succ ce_dec)).trans (Nat.le_add_right _ 10)
  have hce_le : ce_dec ≤ C_dec :=
    (Nat.le_mul_of_pos_right ce_dec (Nat.one_le_pow _ _ (Nat.succ_pos M0))).trans hce_dec_le
  exact ⟨C_log, C_clk, C_base, C_q, C_dec, hC_pos, hC_log_base, hC_clk_base, hcA_base, hcA1_base,
    h240M0_base, h24cA_base, h120_base, h10M0_base, hM0_le, hdL_base, hdE_le, h2d_Clog, hClog_ce,
    hClog_sum, hDL6_clk, hDE6_clk, hlog_CL_le, hcoeff, hconst, hCq_sum, hM0d_dec, hce_dec_le,
    hce_le⟩

/-- **Clocked Arthur–Merlin reduction (explicit proof-length constant `cp = 2`, no computability
hypothesis on `alg.samples`)**: if `alg` learns `C_{L,V}` to error `eccErrorConst E` in time
`O(T n)` with `alg.samples n ≤ m n` and `T n ≤ B n`, where `m` is unary-computable in `O(Tm n)`
and `B` is binary-computable in `O(TB n)`, then `L` lies in `AMTIMEPerfectSoundnessAt` with
explicit proof-length constant `2` and Arthur runtime
`Tm + TB + (p + 1) * ((m + 1) * (p + 1) + (B + 1) * (log₂(B + 1) + 1)^2) + (p + 1)^d + t`. -/
theorem claim_nondeterministic_reduction_of_le_at {t p ℓ : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L) (hp_ge : ∀ n, n ≤ p n)
    {alg : CompPACLearner (certDim E ℓ)} {m T B Tm Sm TB SB : ℕ → ℕ}
    (hm_samp : ∀ n, alg.samples n ≤ m n) (hTime : alg.RunsInTime T) (hTB : ∀ n, T n ≤ B n)
    (hLearn : alg.LearnsPAC (certConceptClass E V ℓ) (eccErrorConst E) (1 / 3))
    (hm_comp : ComputableInO m encUnary encUnary Tm Sm)
    (hB_comp : ComputableInO B encUnary encNat TB SB) :
    ∃ d : ℕ, L ∈ AMTIMEPerfectSoundnessAt encBits
      (fun n => Tm n + TB n +
        (p n + 1) * ((m n + 1) * (p n + 1) + (B n + 1) * (Nat.log 2 (B n + 1) + 1) ^ 2) +
        (p n + 1) ^ d + t n) m 2 := by
  classical
  obtain ⟨Tℓ, Sℓ, Tv, Sv, ct, cp, hℓ_inO, hV_inO, hℓ_le, hV_time, hV_iff⟩ := hV
  obtain ⟨cA, Tc, Sc, Tl, Sl, Te, Se, hcoins_inO, hlearn_inO, heval_inO,
    hsamp_T, hcoins_T, hTc_le, hTl_le, hTe_le⟩ := hTime
  obtain ⟨cL_tm, ⟨kL, StateL, hfinL, tmL, htmL⟩, -⟩ := hlearn_inO
  have : Fintype StateL := Fintype.ofFinite StateL
  let eSL : StateL ↪ ℕ := (Fintype.equivFin StateL).toEmbedding.trans Fin.valEmbedding
  let dL : Desc := desc eSL eBit tmL
  obtain ⟨cE_tm, ⟨kE, StateE, hfinE, tmE, htmE⟩, -⟩ := heval_inO
  have : Fintype StateE := Fintype.ofFinite StateE
  let eSE : StateE ↪ ℕ := (Fintype.equivFin StateE).toEmbedding.trans Fin.valEmbedding
  let dE : Desc := desc eSE eBit tmE
  let CL : ℕ := cL_tm * (cA + 1) + 1
  let CE : ℕ := cE_tm * (cA + 1) + 1
  obtain ⟨bnd⟩ := clockedAM_computableInO E dL dE CL CE hℓ_inO hV_inO hcoins_inO hm_comp hB_comp
  set dBv := max bnd.dbv bnd.ebv
  set d := max (max (max (max bnd.dm bnd.dq) (max bnd.ddec bnd.edec))
    (max (max dBv bnd.dcL) (max bnd.dcE bnd.drev))) 2 + 2
  have hd_bds : bnd.dq ≤ d - 1 ∧ bnd.ddec ≤ d ∧ bnd.edec ≤ d ∧
      bnd.dcE ≤ d ∧ bnd.drev ≤ d ∧ 1 ≤ d := by omega
  have hdbv_d : bnd.dbv ≤ d := (le_max_left bnd.dbv bnd.ebv).trans
    ((le_max_left dBv bnd.dcL).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans (Nat.le_add_right _ 2)))))
  have hdcL_d : bnd.dcL ≤ d := (le_max_right dBv bnd.dcL).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ 2))))
  have hdm_le_d : bnd.dm ≤ d := (le_max_left bnd.dm bnd.dq).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ 2))))
  obtain ⟨Clog, hClog⟩ := exists_pow_log_le_mul d
  let T_AM : ℕ → ℕ := fun n =>
    Tm n + TB n +
      (p n + 1) * ((m n + 1) * (p n + 1) + (B n + 1) * (Nat.log 2 (B n + 1) + 1) ^ 2) +
      (p n + 1) ^ d + t n
  set M0 : ℕ := (E.rateConst + 1) * (cp + 1) + 4
  obtain ⟨C_log, C_clk, C_base, C_q, C_dec, hC_pos, hC_log_base, hC_clk_base, hcA_base, hcA1_base,
    h240M0_base, h24cA_base, h120_base, h10M0_base, hM0_le, hdL_base, hdE_le, h2d_Clog, hClog_ce,
    hClog_sum, hDL6_clk, hDE6_clk, hlog_CL_le, hcoeff, hconst, hCq_sum, hM0d_dec, hce_dec_le,
    hce_le⟩ := clocked_consts_make d Clog M0 ((descLen dL + 3) ^ 6) ((descLen dE + 3) ^ 6)
      CL CE cA ct bnd.cU_len bnd.ce_dec (descLen dL) (descLen dE)
  refine ⟨d, clockedR E ℓ m alg.coins, clockedQ m, clockedV_AM E ℓ m B V dL dE CL CE,
    bnd.Tr_AM, bnd.Sr_AM, bnd.Tq_AM, bnd.Sq_AM, bnd.T_full, bnd.S_full,
    2000 * (C_q + C_dec + ct + C_base + 10),
    bnd.hr_inO, bnd.hq_inO, bnd.hAM_full,
    fun z => by
      simp only [clockedQ_eq, encBits_apply]
      have : Nat.size (m z.length) ≤ m z.length := Nat.size_le.mpr Nat.lt_two_pow_self
      omega,
    ?_,
    clockedAM_completeness E hV_iff hm_samp hTB hLearn htmL htmE
      (fun n S ρ hS hdim hρ => (hTl_le n S ρ hS hdim hρ).1)
      (fun n S ρ x hS hdim hρ hx => (hTe_le n S ρ x hS hdim hρ hx).1),
    clockedAM_soundness E dL dE CL CE hV_iff⟩
  -- Arthur runtime bound on valid `(z, ρ, y)`
  intro z ρ y hρ hy
  simp only [encBits_apply]
  set n := z.length
  set P := p n
  set Mn := m n
  set Bn := B n
  set LB := Nat.log 2 (Bn + 1) + 1
  set K := T_AM n
  have hK_def : K = Tm n + TB n + (P + 1) * ((Mn + 1) * (P + 1) + (Bn + 1) * LB ^ 2) +
      (P + 1) ^ d + t n := rfl
  have hnP : n ≤ P := hp_ge n
  have hℓP : ℓ n ≤ cp * P + cp := hℓ_le n
  have hTBn : T n ≤ Bn := hTB n
  have hcB : alg.coins n ≤ cA * Bn + cA := (hcoins_T n).trans (by nlinarith only [hTBn])
  have hTcB : Tc n ≤ cA * Bn + cA := (hTc_le n).1.trans (by nlinarith only [hTBn])
  have hTℓ_t : n + Tℓ z ≤ ct * t n + ct := by
    have h0 := hV_time z (List.replicate (ℓ n) false) (by simp [n])
    simp only [encBits_apply] at h0
    change n + Tℓ z + Tv (z, List.replicate (ℓ n) false) ≤ ct * t n + ct at h0
    omega
  have hK_Tm : Tm n ≤ K := ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans_eq hK_def.symm
  have hK_TB : TB n ≤ K := ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans_eq hK_def.symm
  have hK_t : t n ≤ K := (Nat.le_add_left ..).trans_eq hK_def.symm
  have hK_Pd : (P + 1) ^ d ≤ K := ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans_eq
    hK_def.symm
  have hK_main : (P + 1) * ((Mn + 1) * (P + 1) + (Bn + 1) * LB ^ 2) ≤ K :=
    ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).trans_eq
      hK_def.symm
  have hK_MP2 : (Mn + 1) * (P + 1) ^ 2 ≤ K := by
    have : (Mn + 1) * (P + 1) ^ 2 = (P + 1) * ((Mn + 1) * (P + 1)) := by ring
    rw [this]; exact (Nat.mul_le_mul_left (P + 1) (Nat.le_add_right ..)).trans hK_main
  have hK_PBL2 : (P + 1) * ((Bn + 1) * LB ^ 2) ≤ K :=
    (Nat.mul_le_mul_left (P + 1) (Nat.le_add_left ..)).trans hK_main
  have hK_MP : (Mn + 1) * (P + 1) ≤ K :=
    (Nat.mul_le_mul_left (Mn + 1) (by nlinarith only [] : P + 1 ≤ (P + 1) ^ 2)).trans hK_MP2
  have hK_M : Mn + 1 ≤ K := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hK_MP
  have hK_P : P + 1 ≤ K := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hK_MP
  have hK_BL2 : (Bn + 1) * LB ^ 2 ≤ K := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hK_PBL2
  have hK_BL : (Bn + 1) * LB ≤ K :=
    (Nat.mul_le_mul_left (Bn + 1) (by nlinarith only [] : LB ≤ LB ^ 2)).trans hK_BL2
  have hK_B : Bn + 1 ≤ K := (Nat.le_mul_of_pos_right (Bn + 1) (Nat.succ_pos _)).trans hK_BL
  have hR_le : E.rateConst * ℓ n ≤ M0 * (P + 1) := by
    have h1 : E.rateConst * ℓ n ≤ E.rateConst * (cp * P + cp) := Nat.mul_le_mul_left _ hℓP
    have h2 : E.rateConst * (cp * P + cp) = E.rateConst * cp * (P + 1) := by ring
    have h3 : E.rateConst * cp ≤ M0 := by dsimp only [M0]; nlinarith only []
    exact (h1.trans_eq h2).trans (Nat.mul_le_mul_right _ h3)
  have hkIdx_le : idxBits E ℓ n ≤ M0 * (P + 1) := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hR_le
  have hmk_le : Mn * idxBits E ℓ n ≤ M0 * ((Mn + 1) * (P + 1)) := by
    have h1 := Nat.mul_le_mul (Nat.le_succ Mn) hkIdx_le
    have heq : (Mn + 1) * (M0 * (P + 1)) = M0 * ((Mn + 1) * (P + 1)) := by ring
    exact h1.trans_eq (by rw [Nat.succ_eq_add_one]; exact heq)
  have hρ_le : ρ.length ≤ M0 * ((Mn + 1) * (P + 1)) + cA * (Bn + 1) := by
    rw [hρ, clockedR_eq]
    have hadd := Nat.add_le_add hmk_le hcB
    nlinarith only [hadd]
  have hy_le : y.length ≤ 2 * Mn := by
    rw [hy, clockedQ_eq]
    have hsz : Nat.size Mn ≤ Mn := Nat.size_le.mpr Nat.lt_two_pow_self
    change Nat.size Mn + Mn ≤ 2 * Mn; linarith only [hsz]
  have hEAM_le : (clockedEAM ((z, ρ), y)).length ≤
      4 * M0 * ((Mn + 1) * (P + 1)) + 4 * cA * (Bn + 1) + 4 * Mn + 4 * P + 8 := by
    rw [length_clockedEAM]
    change 2 * (2 * n + 1 + ρ.length) + 1 + y.length ≤ _
    nlinarith only [hnP, hρ_le, hy_le]
  have hpow_nat : ∀ {a deg : ℕ}, deg ≤ d →
      ((encNat a).length + 2) ^ deg ≤ 2 ^ d * Clog * (a + 1) := by
    intro a deg hdeg
    have hbase : (encNat a).length + 2 ≤ 2 * (Nat.log 2 (a + 1) + 2) := by
      have := clocked_len_log a; linarith only [this]
    calc ((encNat a).length + 2) ^ deg
        ≤ (2 * (Nat.log 2 (a + 1) + 2)) ^ deg := Nat.pow_le_pow_left hbase deg
      _ ≤ (2 * (Nat.log 2 (a + 1) + 2)) ^ d := Nat.pow_le_pow_right (by positivity) hdeg
      _ = 2 ^ d * (Nat.log 2 (a + 1) + 2) ^ d := mul_pow ..
      _ ≤ 2 ^ d * (Clog * (a + 1)) := Nat.mul_le_mul_left _ (hClog a)
      _ = 2 ^ d * Clog * (a + 1) := (Nat.mul_assoc ..).symm
  have hpow_pair_dm : ∀ {s' : ℕ}, s' ≤ Mn →
      ((encNat s').length + (encNat (idxBits E ℓ n)).length + 2) ^ bnd.dm ≤ C_log * K := by
    intro s' hs'
    have hs_len : (encNat s').length ≤ Nat.log 2 (Mn + 1) + 1 := by
      have h1 : (encNat s').length ≤ (encNat Mn).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hs'
      exact h1.trans (clocked_len_log Mn)
    have hk_len : (encNat (idxBits E ℓ n)).length ≤ idxBits E ℓ n := length_encNat_le _
    have hsum : (encNat s').length + (encNat (idxBits E ℓ n)).length + 2 ≤
        2 * max (Nat.log 2 (Mn + 1) + 2) (idxBits E ℓ n + 2) := by
      have h1 := le_max_left (Nat.log 2 (Mn + 1) + 2) (idxBits E ℓ n + 2)
      have h2 := le_max_right (Nat.log 2 (Mn + 1) + 2) (idxBits E ℓ n + 2)
      linarith only [hs_len, hk_len, h1, h2]
    have h1 : ((encNat s').length + (encNat (idxBits E ℓ n)).length + 2) ^ bnd.dm ≤
        2 ^ d * ((Nat.log 2 (Mn + 1) + 2) ^ d + (idxBits E ℓ n + 2) ^ d) := by
      calc ((encNat s').length + (encNat (idxBits E ℓ n)).length + 2) ^ bnd.dm
          ≤ (2 * max (Nat.log 2 (Mn + 1) + 2) (idxBits E ℓ n + 2)) ^ bnd.dm :=
            Nat.pow_le_pow_left hsum bnd.dm
        _ ≤ (2 * max (Nat.log 2 (Mn + 1) + 2) (idxBits E ℓ n + 2)) ^ d :=
            Nat.pow_le_pow_right (by positivity) hdm_le_d
        _ = 2 ^ d * (max (Nat.log 2 (Mn + 1) + 2) (idxBits E ℓ n + 2)) ^ d := mul_pow ..
        _ ≤ 2 ^ d * ((Nat.log 2 (Mn + 1) + 2) ^ d + (idxBits E ℓ n + 2) ^ d) := by
            refine Nat.mul_le_mul_left _ ?_
            rcases le_total (Nat.log 2 (Mn + 1) + 2) (idxBits E ℓ n + 2) with h | h
            · rw [max_eq_right h]; exact Nat.le_add_left ..
            · rw [max_eq_left h]; exact Nat.le_add_right ..
    have ht1 : (Nat.log 2 (Mn + 1) + 2) ^ d ≤ Clog * K :=
      (hClog Mn).trans (Nat.mul_le_mul_left Clog hK_M)
    have ht2 : (idxBits E ℓ n + 2) ^ d ≤ (M0 + 2) ^ d * K := by
      calc (idxBits E ℓ n + 2) ^ d ≤ ((M0 + 2) * (P + 1)) ^ d :=
            Nat.pow_le_pow_left (by nlinarith only [hkIdx_le]) d
        _ = (M0 + 2) ^ d * (P + 1) ^ d := mul_pow ..
        _ ≤ (M0 + 2) ^ d * K := Nat.mul_le_mul_left _ hK_Pd
    have h2 : 2 ^ d * (Clog * K + (M0 + 2) ^ d * K) = (2 ^ d * (Clog + (M0 + 2) ^ d)) * K := by
      ring
    exact h1.trans (((Nat.mul_le_mul_left _ (Nat.add_le_add ht1 ht2)).trans_eq h2).trans
      (Nat.mul_le_mul_right K hClog_sum))
  have hB_pow : ∀ {deg : ℕ}, deg ≤ d → ((encNat Bn).length + 1) ^ deg ≤ C_log * (Bn + 1) :=
    fun hdeg => (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      ((hpow_nat (a := Bn) hdeg).trans (Nat.mul_le_mul_right _ h2d_Clog))
  set CK := C_base * K
  set QK := C_q * K
  set DK := C_dec * K
  have hK_CK : K ≤ CK := Nat.le_mul_of_pos_left K hC_pos
  have hℓK : ℓ n ≤ CK :=
    (Nat.le_mul_of_pos_left _ E.rateConst_pos).trans
      ((hR_le.trans (Nat.mul_le_mul_left M0 hK_P)).trans (Nat.mul_le_mul_right K hM0_le))
  have hRK : E.rateConst * ℓ n ≤ CK :=
    (hR_le.trans (Nat.mul_le_mul_left M0 hK_P)).trans (Nat.mul_le_mul_right K hM0_le)
  have hkK : idxBits E ℓ n ≤ CK :=
    (hkIdx_le.trans (Nat.mul_le_mul_left M0 hK_P)).trans (Nat.mul_le_mul_right K hM0_le)
  have hmk_CK : Mn * idxBits E ℓ n ≤ CK :=
    (hmk_le.trans (Nat.mul_le_mul_left M0 hK_MP)).trans (Nat.mul_le_mul_right K hM0_le)
  have hTc_CK : Tc n ≤ CK :=
    (by nlinarith only [hTcB] : Tc n ≤ (cA + 1) * (Bn + 1)).trans (Nat.mul_le_mul hcA1_base hK_B)
  have hTℓ_CK : n + Tℓ z ≤ CK + C_base :=
    hTℓ_t.trans (Nat.add_le_add (Nat.mul_le_mul ((Nat.le_add_left ..).trans hcA_base) hK_t)
      ((Nat.le_add_left ..).trans hcA_base))
  have hρ_CK : ρ.length ≤ 2 * CK := by
    have h1 : M0 * ((Mn + 1) * (P + 1)) ≤ CK := Nat.mul_le_mul hM0_le hK_MP
    have h2 : cA * (Bn + 1) ≤ CK := Nat.mul_le_mul ((Nat.le_add_right ..).trans hcA_base) hK_B
    linarith only [hρ_le, h1, h2]
  have hEAM_K : (clockedEAM ((z, ρ), y)).length ≤ 16 * CK + 8 := by
    have h1 : 4 * M0 * ((Mn + 1) * (P + 1)) ≤ 4 * CK := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hM0_le hK_MP)
    have h2 : 4 * cA * (Bn + 1) ≤ 4 * CK := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul ((Nat.le_add_right ..).trans hcA_base) hK_B)
    linarith only [hEAM_le, h1, h2, hK_M, hK_P, hK_CK]
  have hdm_Mn : ((encNat Mn).length + (encNat (idxBits E ℓ n)).length + 2) ^ bnd.dm ≤ CK :=
    (hpow_pair_dm (s' := Mn) le_rfl).trans (Nat.mul_le_mul_right K hC_log_base)
  have hTr_bd : bnd.Tr_AM z ≤ 12 * CK + 12 * C_base := by
    rw [bnd.hTr_AM]
    linarith only [hnP, hK_P, hK_Tm, hTℓ_CK, hℓK, hRK, hK_M, hkK, hmk_CK, hdm_Mn, hTc_CK, hK_CK]
  have hTq_bd : bnd.Tq_AM z ≤ 6 * CK + 6 * C_base := by
    rw [bnd.hTq_AM]; linarith only [hnP, hK_P, hK_Tm, hK_M, hK_CK]
  have hT_ℓnat_bd : bnd.T_ℓnat ((z, ρ), y) ≤ 20 * CK + 20 * C_base := by
    rw [bnd.hT_ℓnat]; linarith only [hEAM_K, hTℓ_CK, hℓK, hC_pos]
  change n + bnd.Tr_AM z + bnd.Tq_AM z + bnd.T_full ((z, ρ), y) ≤
    2000 * (C_q + C_dec + ct + C_base + 10) * K + 2000 * (C_q + C_dec + ct + C_base + 10)
  refine clocked_rhs_bound ?_
  change _ ≤ 2000 * QK + 2000 * DK + 2000 * CK + 2000 * C_q + 2000 * C_dec + 2000 * C_base + 20000
  have h0Q : 0 ≤ QK := Nat.zero_le _; have h0D : 0 ≤ DK := Nat.zero_le _
  have h0Cq : 0 ≤ C_q := Nat.zero_le _; have h0Cd : 0 ≤ C_dec := Nat.zero_le _
  by_cases hℓz : ℓ n = 0
  · rw [bnd.hT_full_ℓ0 z ρ y hℓz]
    have hV0 : Tv (z, []) ≤ CK + C_base := by
      have h0 := hV_time z [] (by simp [n, hℓz])
      simp only [encBits_apply] at h0
      change n + Tℓ z + Tv (z, []) ≤ ct * t n + ct at h0
      have h1 : ct * t n + ct ≤ CK + C_base :=
        Nat.add_le_add (Nat.mul_le_mul ((Nat.le_add_left ..).trans hcA_base) hK_t)
          ((Nat.le_add_left ..).trans hcA_base)
      linarith only [h0, h1]
    linarith only [hnP, hK_P, hK_CK, hTr_bd, hTq_bd, hT_ℓnat_bd, hEAM_K, hV0,
      h0Q, h0D, h0Cq, h0Cd]
  · have hℓpos : 0 < ℓ n := Nat.pos_of_ne_zero hℓz
    set wS := Nat.size Mn
    set sBits := y.take wS
    set s := BitString.binaryValue sBits
    have hwS_le : wS ≤ Mn := Nat.size_le.mpr Nat.lt_two_pow_self
    have hsBits_len : sBits.length ≤ (encNat Mn).length := by
      have h1 : sBits.length ≤ wS := List.length_take_le ..
      rw [encNat_apply, Nat.size_eq_bits_len]; exact h1
    have hsbv : (sBits.length + 1) ^ bnd.dbv ≤ CK := by
      have h1 : (sBits.length + 1) ^ bnd.dbv ≤ ((encNat Mn).length + 2) ^ bnd.dbv :=
        Nat.pow_le_pow_left (Nat.add_le_add hsBits_len (by decide)) bnd.dbv
      have h2 := hpow_nat (a := Mn) (deg := bnd.dbv) hdbv_d
      exact (h1.trans (h2.trans (Nat.mul_le_mul h2d_Clog hK_M))).trans
        (Nat.mul_le_mul_right K hC_log_base)
    have hs_nat_le : (encNat s).length ≤ wS := by
      have hlt : s < 2 ^ sBits.length := BitString.binaryValue_lt_two_pow sBits
      have h1 : (encNat s).length ≤ sBits.length := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact hlt
      exact h1.trans (List.length_take_le ..)
    have hpair_y_wS : (encPair encBits encUnary (y, wS)).length ≤ 6 * Mn + 1 := by
      simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
      linarith only [hy_le, hwS_le]
    have hpair_s_mn : (encPair encNat encNat (s, Mn)).length ≤ 3 * Mn + 1 := by
      simp only [length_encPair]
      have h1 : (encNat Mn).length ≤ Mn := length_encNat_le Mn
      linarith only [hs_nat_le, hwS_le, h1]
    have hT_m_bd : bnd.T_m ((z, ρ), y) ≤ 18 * CK + 18 * C_base := by
      rw [bnd.hT_m]; linarith only [hEAM_K, hK_Tm, hK_CK, hC_pos]
    have hT_mnat_bd : bnd.T_mnat ((z, ρ), y) ≤ 20 * CK + 20 * C_base := by
      rw [bnd.hT_mnat]; linarith only [hT_m_bd, hK_M, hK_CK]
    have hT_wS_bd : bnd.T_wS ((z, ρ), y) ≤ 20 * CK + 20 * C_base := by
      rw [bnd.hT_wS]; exact hT_mnat_bd
    have hT_sBits_bd : bnd.T_sBits ((z, ρ), y) ≤ 42 * CK + 42 * C_base := by
      rw [bnd.hT_sBits]; linarith only [hEAM_K, hT_wS_bd, hpair_y_wS, hK_M, hK_CK, hC_pos]
    have hT_sNat_bd : bnd.T_sNat ((z, ρ), y) ≤ 44 * CK + 44 * C_base := by
      rw [bnd.hT_sNat]; linarith only [hT_sBits_bd, hsbv]
    by_cases hs_le_Mn : s ≤ Mn
    · obtain ⟨hT_Rnat_bd, hT_kIdx_bd, hT_B_bd, hT_resL_bd, hh_len⟩ :=
        clocked_resL_bound E bnd hρ hy_le hℓpos hnP hcB hK_TB hK_MP hK_M hK_P hK_BL hK_B
          hkIdx_le hC_pos hC_log_base hC_clk_base h240M0_base h24cA_base h120_base hdL_base
          hℓK hRK hkK hmk_CK hTℓ_CK hρ_CK hEAM_K hdm_Mn hT_m_bd hT_wS_bd hT_sNat_bd
          hpair_y_wS hs_le_Mn (hpow_pair_dm hs_le_Mn) hB_pow hdcL_d hDL6_clk hlog_CL_le
          hcoeff hconst
      have hT_resL_bd' : bnd.T_resL ((z, ρ), y) ≤ 450 * CK + 450 * C_base := hT_resL_bd
      set R := E.rateConst * ℓ n
      set kIdx := idxBits E ℓ n
      set S := buildSample kIdx z (ρ.take (s * kIdx)) ((y.drop wS).take s)
      set ρc := ρ.drop (Mn * kIdx)
      set resL := Universal.universal (dL, (encLearnIn ((n, S), ρc)).map eBit, clockedClockL CL Bn)
      by_cases hHalt : resL.2 = true
      · have hT_ycw_bd : bnd.T_ycw ((z, ρ), y) ≤ 650 * CK + QK + 650 * C_base + C_q :=
          clocked_ycw_bound E bnd hnP hK_Pd hK_main hK_P hK_BL hK_B hR_le hkIdx_le
            hC_pos hC_log_base h10M0_base hdE_le hEAM_K hT_Rnat_bd hT_kIdx_bd hT_B_bd hT_resL_bd
            hpow_nat hB_pow hClog_ce hDE6_clk hCq_sum hdbv_d hd_bds.1 hd_bds.2.2.2.1
            hd_bds.2.2.2.2.1 hd_bds.2.2.2.2.2 hh_len
        set hPack := frame (unmapEBit resL.1) ++ (encNat (clockedClockE CE Bn)).reverse
        set y_cw := queryCodeword (clockedEval dE) n R kIdx hPack z []
        set wT := E.dec y_cw
        have hdec_pow : (y_cw.length + 1) ^ bnd.ddec ≤ DK := by
          rw [length_queryCodeword]
          have hR1 : R + 1 ≤ (M0 + 1) * (P + 1) := by nlinarith only [hR_le]
          have h1 : (R + 1) ^ bnd.ddec ≤ (M0 + 1) ^ d * (P + 1) ^ d := by
            calc (R + 1) ^ bnd.ddec ≤ ((M0 + 1) * (P + 1)) ^ bnd.ddec :=
                  Nat.pow_le_pow_left hR1 bnd.ddec
              _ ≤ ((M0 + 1) * (P + 1)) ^ d :=
                  Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hd_bds.2.1
              _ = (M0 + 1) ^ d * (P + 1) ^ d := mul_pow ..
          exact h1.trans ((Nat.mul_le_mul_right _ hM0d_dec).trans (Nat.mul_le_mul_left _ hK_Pd))
        have hT_w_bd : bnd.T_w ((z, ρ), y) ≤ 650 * CK + QK + DK + 650 * C_base + C_q + C_dec := by
          rw [bnd.hT_w]; change bnd.T_ycw ((z, ρ), y) + (y_cw.length + 1) ^ bnd.ddec ≤ _
          linarith only [hT_ycw_bd, hdec_pow]
        have hwT_len_le : wT.length ≤ DK + C_dec := by
          have h1 := bnd.hce_dec y_cw
          rw [length_queryCodeword] at h1
          have hR1 : R + 1 ≤ (M0 + 1) * (P + 1) := by nlinarith only [hR_le]
          have hpow : (R + 1) ^ bnd.edec ≤ (M0 + 1) ^ d * K := by
            calc (R + 1) ^ bnd.edec ≤ ((M0 + 1) * (P + 1)) ^ bnd.edec :=
                  Nat.pow_le_pow_left hR1 bnd.edec
              _ ≤ ((M0 + 1) * (P + 1)) ^ d :=
                  Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
                    hd_bds.2.2.1
              _ = (M0 + 1) ^ d * (P + 1) ^ d := mul_pow ..
              _ ≤ (M0 + 1) ^ d * K := Nat.mul_le_mul_left _ hK_Pd
          have hmul := Nat.mul_le_mul_left bnd.ce_dec hpow
          have hmul2 : bnd.ce_dec * (R + 1) ^ bnd.edec ≤ DK :=
            hmul.trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right K hce_dec_le)
          linarith only [h1, hmul2, hce_le]
        have hpair_eq_le : (encPair encNat encNat (wT.length, ℓ n)).length ≤
            2 * DK + CK + 2 * C_dec + 2 := by
          rw [length_encPair]
          have h1 : (encNat wT.length).length ≤ wT.length := length_encNat_le _
          have h2 : (encNat (ℓ n)).length ≤ ℓ n := length_encNat_le _
          linarith only [h1, h2, hwT_len_le, hℓK]
        by_cases hwEq : wT.length = ℓ n
        · rw [bnd.hT_full_wEq z ρ y hℓz hs_le_Mn hHalt hwEq]
          change n + bnd.Tr_AM z + bnd.Tq_AM z + (bnd.T_ℓnat ((z, ρ), y) +
            (((bnd.T_sNat ((z, ρ), y) + bnd.T_mnat ((z, ρ), y)) +
              (encPair encNat encNat (s, Mn)).length) +
              (bnd.T_resL ((z, ρ), y) + (((bnd.T_w ((z, ρ), y) + bnd.T_ℓnat ((z, ρ), y)) +
                (encPair encNat encNat (wT.length, ℓ n)).length) +
                (((clockedEAM ((z, ρ), y)).length + bnd.T_w ((z, ρ), y)) + Tv (z, wT)))))) ≤ _
          have hVw : Tv (z, wT) ≤ CK + C_base := by
            have h0 := hV_time z wT (by simpa [n] using hwEq)
            simp only [encBits_apply] at h0
            change n + Tℓ z + Tv (z, wT) ≤ ct * t n + ct at h0
            have h1 : ct * t n + ct ≤ CK + C_base :=
              Nat.add_le_add (Nat.mul_le_mul ((Nat.le_add_left ..).trans hcA_base) hK_t)
                ((Nat.le_add_left ..).trans hcA_base)
            linarith only [h0, h1]
          linarith only [hnP, hK_P, hK_M, hK_CK, hTr_bd, hTq_bd, hT_ℓnat_bd, hT_sNat_bd,
            hT_mnat_bd, hpair_s_mn, hT_resL_bd', hT_w_bd, hpair_eq_le, hEAM_K, hVw,
            h0Q, h0D, h0Cq, h0Cd]
        · rw [bnd.hT_full_wNe z ρ y hℓz hs_le_Mn hHalt hwEq]
          change n + bnd.Tr_AM z + bnd.Tq_AM z + (bnd.T_ℓnat ((z, ρ), y) +
            (((bnd.T_sNat ((z, ρ), y) + bnd.T_mnat ((z, ρ), y)) +
              (encPair encNat encNat (s, Mn)).length) +
              (bnd.T_resL ((z, ρ), y) + (((bnd.T_w ((z, ρ), y) + bnd.T_ℓnat ((z, ρ), y)) +
                (encPair encNat encNat (wT.length, ℓ n)).length) +
                (clockedEAM ((z, ρ), y)).length)))) ≤ _
          linarith only [hnP, hK_P, hK_M, hK_CK, hTr_bd, hTq_bd, hT_ℓnat_bd, hT_sNat_bd,
            hT_mnat_bd, hpair_s_mn, hT_resL_bd', hT_w_bd, hpair_eq_le, hEAM_K,
            h0Q, h0D, h0Cq, h0Cd]
      · rw [bnd.hT_full_noHalt z ρ y hℓz hs_le_Mn hHalt]
        change n + bnd.Tr_AM z + bnd.Tq_AM z + (bnd.T_ℓnat ((z, ρ), y) +
          (((bnd.T_sNat ((z, ρ), y) + bnd.T_mnat ((z, ρ), y)) +
            (encPair encNat encNat (s, Mn)).length) +
            (bnd.T_resL ((z, ρ), y) + (clockedEAM ((z, ρ), y)).length))) ≤ _
        linarith only [hnP, hK_P, hK_M, hK_CK, hTr_bd, hTq_bd, hT_ℓnat_bd, hT_sNat_bd,
          hT_mnat_bd, hpair_s_mn, hT_resL_bd', hEAM_K, h0Q, h0D, h0Cq, h0Cd]
    · rw [bnd.hT_full_sGt z ρ y hℓz hs_le_Mn]
      change n + bnd.Tr_AM z + bnd.Tq_AM z + (bnd.T_ℓnat ((z, ρ), y) +
        (((bnd.T_sNat ((z, ρ), y) + bnd.T_mnat ((z, ρ), y)) +
          (encPair encNat encNat (s, Mn)).length) + (clockedEAM ((z, ρ), y)).length)) ≤ _
      linarith only [hnP, hK_P, hK_M, hK_CK, hTr_bd, hTq_bd, hT_ℓnat_bd, hT_sNat_bd,
        hT_mnat_bd, hpair_s_mn, hEAM_K, h0Q, h0D, h0Cq, h0Cd]

/-- **Clocked Arthur–Merlin reduction (no computability hypothesis on `alg.samples`)**:
wrapper of `claim_nondeterministic_reduction_of_le_at` into `AMTIMEPerfectSoundness`. -/
theorem claim_nondeterministic_reduction_of_le {t p ℓ : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L) (hp_ge : ∀ n, n ≤ p n)
    {alg : CompPACLearner (certDim E ℓ)} {m T B Tm Sm TB SB : ℕ → ℕ}
    (hm_samp : ∀ n, alg.samples n ≤ m n) (hTime : alg.RunsInTime T) (hTB : ∀ n, T n ≤ B n)
    (hLearn : alg.LearnsPAC (certConceptClass E V ℓ) (eccErrorConst E) (1 / 3))
    (hm_comp : ComputableInO m encUnary encUnary Tm Sm)
    (hB_comp : ComputableInO B encUnary encNat TB SB) :
    ∃ d : ℕ, L ∈ AMTIMEPerfectSoundness encBits
      (fun n => Tm n + TB n +
        (p n + 1) * ((m n + 1) * (p n + 1) + (B n + 1) * (Nat.log 2 (B n + 1) + 1) ^ 2) +
        (p n + 1) ^ d + t n) m :=
  let ⟨d, hAM⟩ :=
    claim_nondeterministic_reduction_of_le_at E hV hp_ge hm_samp hTime hTB hLearn hm_comp hB_comp
  ⟨d, AMTIMEPerfectSoundnessAt_subset hAM⟩

/-- **Clocked randomized reduction with uniform exponent `5 * m n` (no computability hypothesis on
`alg.samples`)**: composes `claim_nondeterministic_reduction_of_le_at` with
`prop_amtime_upper_bounds_at` (`5` is uniform across all parameters). -/
theorem cor_randomized_reduction_of_le {t p ℓ : ℕ → ℕ}
    {V : List Bool × List Bool → Bool} {L : Set (List Bool)} (E : EfficientBinaryECC)
    (hV : IsBoundedCertVerifier encBits t p ℓ V L) (hp_ge : ∀ n, n ≤ p n)
    {alg : CompPACLearner (certDim E ℓ)} {m T B Tm Sm TB SB : ℕ → ℕ}
    (hm_samp : ∀ n, alg.samples n ≤ m n) (hTime : alg.RunsInTime T) (hTB : ∀ n, T n ≤ B n)
    (hLearn : alg.LearnsPAC (certConceptClass E V ℓ) (eccErrorConst E) (1 / 3))
    (hm_comp : ComputableInO m encUnary encUnary Tm Sm)
    (hB_comp : ComputableInO B encUnary encNat TB SB) :
    ∃ d : ℕ, L ∈ RTIME encBits fun n =>
      2 ^ (5 * m n) *
        (Tm n + TB n +
          (p n + 1) * ((m n + 1) * (p n + 1) + (B n + 1) * (Nat.log 2 (B n + 1) + 1) ^ 2) +
          (p n + 1) ^ d + t n) := by
  obtain ⟨d, hAM⟩ :=
    claim_nondeterministic_reduction_of_le_at E hV hp_ge hm_samp hTime hTB hLearn hm_comp hB_comp
  refine ⟨d, RTIME_mono_of_le_mul_add (C := 64) (fun n => ?_) (prop_amtime_upper_bounds_at hAM)⟩
  have hpow : 2 ^ ((2 * 2 + 1) * m n + (2 * 2 + 1)) = 32 * 2 ^ (5 * m n) := by
    rw [show (2 * 2 + 1) * m n + (2 * 2 + 1) = 5 * m n + 5 by ring, pow_add, mul_comm]; norm_num
  rw [hpow]
  set A := Tm n + TB n +
    (p n + 1) * ((m n + 1) * (p n + 1) + (B n + 1) * (Nat.log 2 (B n + 1) + 1) ^ 2) +
    (p n + 1) ^ d + t n
  have hA1 : 1 ≤ A := by have := Nat.one_le_pow d (p n + 1) (Nat.succ_pos _); omega
  calc 32 * 2 ^ (5 * m n) * (A + 1) ≤ 32 * 2 ^ (5 * m n) * (2 * A) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 64 * (2 ^ (5 * m n) * A) := by ring
    _ ≤ 64 * (2 ^ (5 * m n) * A) + 64 := Nat.le_add_right ..

end Papers.arxiv_2507_13222
