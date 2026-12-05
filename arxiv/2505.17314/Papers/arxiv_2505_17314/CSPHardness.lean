module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPDegreeRed
public import Papers.arxiv_2505_17314.CSPHardness2
public import Papers.arxiv_2505_17314.CSPHardness3Calc

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4.2: Fine-Grained Hardness of Boolean CSPs (`d = 2` and `d ≥ 3`)

Completes the Word-RAM hardness reduction for degree `d ≥ 3` (`Theorem 4.2 Part 2`,
`article.tex:469–471`) by wiring `padInPlaceCode`, `regularizeCode 3 k`, `cleanResetCode`,
`deg3EmitCode`, and `deg3CalcAuxCode` into `composeCleanScalarPipe` + `wrapGuardAuxProg`, and
combines Part 1 (`d = 2`) and Part 2 (`d ≥ 3`) into **Theorem 4.2** (`csp_hardness`,
`article.tex:465–471`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private abbrev exec_bin' := @reg_exec_bin

/-! ### 3. Combined `O(N^3)` Preprocessing Pipeline (`deg3PreCode`) and Rate Reduction -/

/-- `Code .standard 26` reduction chaining `padInPlaceCode`, `regularizeCode 3 k`, `cleanResetCode`,
and `deg3EmitCode` to map `encodeUniformHypergraph N H` directly to
`encodeCSPInstance (deg3TargetInstance φ G)`. -/
noncomputable def deg3PreCode (φ : (Fin 3 → Bool) → Bool) (k : ℕ) : Code .standard 26 :=
  .seq (padInPlaceCode (deg3PadCap φ k)) <|
  .seq (regularizeCode 3 k (by decide)) <|
  .seq (cleanResetCode (by decide : 7 ≤ 26) ⟨6, by decide⟩ ⟨19, by decide⟩) <|
  deg3EmitCode (decide (0 < symAlpha φ)) (deg3NeedIntra φ) k

private lemma exec_deg3PreCode (φ : (Fin 3 → Bool) → Bool) {k N w : ℕ}
    (hk : 3 < k) (H : TauCeti.UniformHypergraph 3 (Fin N))
    (hfit : Fits w (60 * ((k * templateSize 3 k + 4) * (N + deg3PadCap φ k + 4)) ^ 5)) :
    let N_cap := deg3PadCap φ k
    let N_pad := N + N_cap
    let B := templateSize 3 k
    let n := N_pad * B
    let Cv := k * B
    let G := regularizeHypergraph (k := k) (by decide : 2 ≤ 3) (padHypergraph N_cap H)
    let out := encodeCSPInstance (deg3TargetInstance φ G)
    let C_step := 250 + 30 * 3 + (2 * 3 + 5) * Nat.factorial 3 + 4 * Cv ^ 3
    let T_pre := 8 + C_step * (Cv ^ 3 * N_pad ^ 3 + 1) +
      (6 * ((6 * Cv ^ 3 + 20) * (N_pad ^ 3 + 1)) + 38) + 250 * ((k * n) ^ 3 + 1)
    ∃ y : Data 26,
      ExecWithin w (deg3PreCode φ k) (.init (encodeUniformHypergraph N H)) y T_pre ∧
      outputList y.mem (y.regs ⟨6, by decide⟩) = out ∧
      y.regs ⟨6, by decide⟩ + out.length + 1 ≤ y.regs ⟨19, by decide⟩ ∧
      y.regs ⟨19, by decide⟩ ≤ 55 * ((k * n) ^ 3 + 1) ∧
      y.regs ⟨19, by decide⟩ ≤ 60 * (k * n + 3) ^ 3 ∧
      ∀ a, y.regs ⟨19, by decide⟩ ≤ a → y.mem a = 0 := by
  extract_lets N_cap N_pad B n Cv G out C_step T_pre
  have hNcap_ge : 16 ≤ N_cap := by
    dsimp only [N_cap]; rw [deg3PadCap_eq]
    exact (by decide : 16 ≤ 4 * 4).trans (Nat.mul_le_mul (by omega) (by omega))
  have hB_pos : 1 ≤ B := templateSize_pos (by decide) k
  have hn_pos : 1 ≤ n := Nat.mul_pos (by omega) hB_pos
  let P_base := (Cv + 4) * (N_pad + 4)
  have hP_ge : 20 ≤ P_base := by
    dsimp only [P_base, N_pad]
    exact (by decide : 20 ≤ 4 * 5).trans (Nat.mul_le_mul (by omega) (by omega))
  have hfit_pad : Fits w (N + N_cap + 1) := by
    refine hfit.of_le ?_
    have h1 : N + N_cap + 1 ≤ P_base := by
      dsimp only [P_base, N_pad]
      exact (by omega : N + N_cap + 1 ≤ 1 * (N + N_cap + 4)).trans
        (Nat.mul_le_mul_right _ (by omega))
    have h2 : P_base ≤ P_base ^ 5 := Nat.le_self_pow (by decide) P_base
    exact h1.trans (h2.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hfit_reg : Fits w (4 * (Cv * N_pad + 4) ^ 5) := by
    refine hfit.of_le ?_
    have h1 : Cv * N_pad + 4 ≤ P_base := by
      dsimp only [P_base]
      calc Cv * N_pad + 4 ≤ Cv * (N_pad + 4) + 4 * (N_pad + 4) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
        _ = (Cv + 4) * (N_pad + 4) := by ring
    calc 4 * (Cv * N_pad + 4) ^ 5 ≤ 4 * P_base ^ 5 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 5)
      _ ≤ 60 * P_base ^ 5 := Nat.mul_le_mul_right _ (by decide)
  have hfit_emit : Fits w (60 * (k * n + 3) ^ 3) := by
    refine hfit.of_le ?_
    have hkn : k * n + 3 ≤ P_base := by
      have : k * n = Cv * N_pad := by dsimp [n, Cv]; ring
      rw [this]; dsimp only [P_base]
      calc Cv * N_pad + 3 ≤ Cv * (N_pad + 4) + 4 * (N_pad + 4) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
        _ = (Cv + 4) * (N_pad + 4) := by ring
    have h35 : (k * n + 3) ^ 3 ≤ P_base ^ 5 := by
      calc (k * n + 3) ^ 3 ≤ P_base ^ 3 := Nat.pow_le_pow_left hkn 3
        _ ≤ P_base ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    exact Nat.mul_le_mul_left 60 h35
  have e1 := exec_padInPlaceCode N_cap H hfit_pad
  obtain ⟨yReg, e2, hyReg_out, hyReg_len, hyReg_b1, hyReg_b2, hyReg_zero⟩ :=
    exec_regularizeCode (h := 3) (k := k) (by decide) hk (padHypergraph N_cap H) hfit_reg
  have e3 := exec_cleanResetCode (by decide : 7 ≤ 26) ⟨6, by decide⟩ ⟨19, by decide⟩
    yReg (encodePartiteHypergraph n G) hyReg_out hyReg_len hyReg_zero
    (hfit_reg.of_le hyReg_b2)
  obtain ⟨yEmit, e4, hyE_out, hyE_len, hyE_b1, hyE_b2, hyE_zero⟩ :=
    exec_deg3EmitCode φ hk hn_pos G hfit_emit
  have eAll := e1.seq (e2.seq (e3.seq e4))
  refine ⟨yEmit, eAll.mono ?_, hyE_out, hyE_len, hyE_b1, hyE_b2, hyE_zero⟩
  dsimp only [T_pre, C_step, Cv, N_pad, B, n] at hyReg_b1 ⊢
  change yReg.regs ⟨19, by decide⟩ ≤
    (6 * (k * templateSize 3 k) ^ 3 + 20) * ((N + N_cap) ^ 3 + 1) at hyReg_b1
  have h6 := Nat.mul_le_mul_left 6 hyReg_b1
  have hkn_eq : (k * n) ^ 3 = (k * ((N + deg3PadCap φ k) * templateSize 3 k)) ^ 3 := rfl
  rw [hkn_eq]
  omega

private lemma le_three_pow_choose_three (m : ℕ) (hm : 3 < m) : m ≤ 3 ^ m.choose 3 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m = 3
    · subst hm3; decide
    · have hih := ih (by omega)
      have hch : m.choose 3 < (m + 1).choose 3 := by
        rw [Nat.choose_succ_succ m 2]
        have := Nat.choose_pos (n := m) (k := 2) (by omega)
        change m.choose 3 < m.choose 2 + m.choose 3; omega
      calc m + 1 ≤ 3 ^ m.choose 3 + 1 := Nat.add_le_add_right hih 1
        _ ≤ 3 ^ m.choose 3 * 3 := by
            have := Nat.one_le_pow (m.choose 3) 3 (by decide); omega
        _ = 3 ^ (m.choose 3 + 1) := by rw [pow_succ]
        _ ≤ 3 ^ (m + 1).choose 3 := Nat.pow_le_pow_right (by decide) hch

private lemma nat_2_3_2_le_20 (a b c : ℕ) :
    a * (2 * b * c) + a * (3 * b * c) + a * (2 * b * c) ≤ 20 * a * b * c := by
  have h : a * (2 * b * c) + a * (3 * b * c) + a * (2 * b * c) = 7 * (a * b * c) := by ring
  have h2 : 20 * a * b * c = 20 * (a * b * c) := by ring
  rw [h, h2]
  exact Nat.mul_le_mul_right _ (by decide)

private lemma deg3NegPart_le_deg3CalcBound (φ : (Fin 3 → Bool) → Bool) {k : ℕ}
    (hk : 3 < k) (N : ℕ) :
    deg3NegPart φ k N ≤ deg3CalcBound φ k * (N + 1) ^ 3 := by
  let N_cap := deg3PadCap φ k
  let B := templateSize 3 k
  let n := (N + N_cap) * B
  let S_c := (symAlpha φ).natAbs + (symBeta φ).natAbs + (symGamma φ).natAbs +
    (symDelta φ).natAbs + 10
  let K_f := k + k.choose 2 + k.choose 3 + 4
  let M_n := (N_cap + 1) * B + 4
  let Q := M_n * (N + 1)
  have hB1 : 1 ≤ B := templateSize_pos (by decide) k
  have hNp : N + N_cap ≤ (N_cap + 1) * (N + 1) := by
    calc N + N_cap ≤ 1 * (N + 1) + N_cap * (N + 1) :=
          Nat.add_le_add (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      _ = (N_cap + 1) * (N + 1) := by ring
  have hnQ : n ≤ Q := by
    dsimp only [n, Q, M_n]
    calc (N + N_cap) * B ≤ ((N_cap + 1) * (N + 1)) * B := Nat.mul_le_mul_right B hNp
      _ = ((N_cap + 1) * B) * (N + 1) := by ring
      _ ≤ ((N_cap + 1) * B + 4) * (N + 1) := Nat.mul_le_mul_right _ (by omega)
  have hNpQ : N + N_cap ≤ Q := (Nat.le_mul_of_pos_right _ hB1).trans hnQ
  have hQ_Q3 : Q ≤ Q ^ 3 := Nat.le_self_pow (by decide) Q
  have hlamQ : targetLambda φ k n ((k - 2) * (N + N_cap)) ≤ K_f * Q := by
    rw [targetLambda_eq]; split_ifs
    · exact Nat.mul_le_mul (by dsimp only [K_f]; omega) hNpQ
    · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (by dsimp only [K_f]; omega) hnQ)
  have hbM : (if deg3NeedIntra φ then k.choose 2 *
      targetLambda φ k n ((k - 2) * (N + N_cap)) + k * (k - 1) * (n - 1)
      else k.choose 2 * targetLambda φ k n ((k - 2) * (N + N_cap))) ≤
      2 * K_f ^ 2 * Q ^ 3 := by
    have hKfQ : K_f ^ 2 * Q ≤ K_f ^ 2 * Q ^ 3 := Nat.mul_le_mul_left _ hQ_Q3
    have h1 : k.choose 2 * targetLambda φ k n ((k - 2) * (N + N_cap)) ≤ K_f ^ 2 * Q := by
      calc _ ≤ K_f * (K_f * Q) := Nat.mul_le_mul (by dsimp only [K_f]; omega) hlamQ
        _ = K_f ^ 2 * Q := by ring
    split_ifs
    · have h2 : k * (k - 1) * (n - 1) ≤ K_f ^ 2 * Q := by
        calc _ ≤ K_f * K_f * Q :=
              Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [K_f]; omega)
                (by dsimp only [K_f]; omega)) ((Nat.sub_le n 1).trans hnQ)
          _ = K_f ^ 2 * Q := by ring
      calc _ ≤ K_f ^ 2 * Q + K_f ^ 2 * Q := Nat.add_le_add h1 h2
        _ = 2 * (K_f ^ 2 * Q) := by ring
        _ ≤ 2 * (K_f ^ 2 * Q ^ 3) := Nat.mul_le_mul_left 2 hKfQ
        _ = 2 * K_f ^ 2 * Q ^ 3 := by ring
    · calc _ ≤ K_f ^ 2 * Q ^ 3 := h1.trans hKfQ
        _ ≤ 2 * (K_f ^ 2 * Q ^ 3) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 2 * K_f ^ 2 * Q ^ 3 := by ring
  have hnC2Q : (n * (n - 1)) / 2 ≤ Q * Q :=
    (Nat.div_le_self _ 2).trans (Nat.mul_le_mul hnQ ((Nat.sub_le n 1).trans hnQ))
  have hdeg1Q : (targetLambda φ k n ((k - 2) * (N + N_cap)) * (k - 1) * n) / 2 ≤
      K_f ^ 2 * (Q * Q) := by
    refine (Nat.div_le_self _ 2).trans ?_
    calc _ ≤ ((K_f * Q) * K_f) * Q :=
          Nat.mul_le_mul (Nat.mul_le_mul hlamQ (by dsimp only [K_f]; omega)) hnQ
      _ = K_f ^ 2 * (Q * Q) := by ring
  have hk_le_Q : k ≤ Q := by
    have hpow : k ≤ 3 ^ k.choose 3 := le_three_pow_choose_three k hk
    have hMn_ge : B ≤ M_n :=
      (Nat.le_mul_of_pos_left B (by omega : 0 < N_cap + 1)).trans (Nat.le_add_right _ 4)
    exact (hpow.trans (le_rfl : 3 ^ k.choose 3 ≤ B)).trans
      (hMn_ge.trans (Nat.le_mul_of_pos_right M_n (by omega)))
  have hgM : (if deg3NeedIntra φ then k * (((targetLambda φ k n
      ((k - 2) * (N + N_cap)) * (k - 1) * n) / 2) +
      (((n * (n - 1)) / 2) * k + (n - 1) * (k * n - 3)))
      else k * ((targetLambda φ k n ((k - 2) * (N + N_cap)) * (k - 1) * n) / 2)) ≤
      3 * K_f ^ 2 * Q ^ 3 := by
    have hgB : (if deg3NeedIntra φ then ((targetLambda φ k n
        ((k - 2) * (N + N_cap)) * (k - 1) * n) / 2) +
        (((n * (n - 1)) / 2) * k + (n - 1) * (k * n - 3))
        else (targetLambda φ k n ((k - 2) * (N + N_cap)) * (k - 1) * n) / 2) ≤
        3 * K_f ^ 2 * (Q * Q) := by
      have hKf_le : K_f ≤ K_f ^ 2 := Nat.le_self_pow (by decide) K_f
      split_ifs
      · have h1 : ((n * (n - 1)) / 2) * k ≤ K_f ^ 2 * (Q * Q) := by
          rw [Nat.mul_comm]
          exact (Nat.mul_le_mul (by dsimp only [K_f]; omega) hnC2Q).trans
            (Nat.mul_le_mul_right _ hKf_le)
        have h2 : (n - 1) * (k * n - 3) ≤ K_f ^ 2 * (Q * Q) := by
          calc _ ≤ Q * (K_f * Q) := Nat.mul_le_mul ((Nat.sub_le n 1).trans hnQ)
                ((Nat.sub_le _ 3).trans (Nat.mul_le_mul (by dsimp only [K_f]; omega) hnQ))
            _ = K_f * (Q * Q) := by ring
            _ ≤ K_f ^ 2 * (Q * Q) := Nat.mul_le_mul_right _ hKf_le
        calc _ ≤ K_f ^ 2 * (Q * Q) + (K_f ^ 2 * (Q * Q) + K_f ^ 2 * (Q * Q)) :=
              Nat.add_le_add hdeg1Q (Nat.add_le_add h1 h2)
          _ = 3 * K_f ^ 2 * (Q * Q) := by ring
      · calc _ ≤ K_f ^ 2 * (Q * Q) := hdeg1Q
          _ ≤ 3 * (K_f ^ 2 * (Q * Q)) := Nat.le_mul_of_pos_left _ (by decide)
          _ = 3 * K_f ^ 2 * (Q * Q) := by ring
    have hsplit : (if deg3NeedIntra φ then k * (((targetLambda φ k n
        ((k - 2) * (N + N_cap)) * (k - 1) * n) / 2) +
        (((n * (n - 1)) / 2) * k + (n - 1) * (k * n - 3)))
        else k * ((targetLambda φ k n ((k - 2) * (N + N_cap)) * (k - 1) * n) / 2)) =
        k * (if deg3NeedIntra φ then ((targetLambda φ k n
        ((k - 2) * (N + N_cap)) * (k - 1) * n) / 2) +
        (((n * (n - 1)) / 2) * k + (n - 1) * (k * n - 3))
        else (targetLambda φ k n ((k - 2) * (N + N_cap)) * (k - 1) * n) / 2) := by
      split_ifs <;> rfl
    rw [hsplit]
    calc _ ≤ Q * (3 * K_f ^ 2 * (Q * Q)) := Nat.mul_le_mul hk_le_Q hgB
      _ = 3 * K_f ^ 2 * Q ^ 3 := by ring
  have hdM : (if deg3NeedIntra φ then
      (targetLambda φ k n ((k - 2) * (N + N_cap)) * k.choose 2 * (n * n)) / 3 +
        k * ((n * (n - 1)) / 2) * (k * n - 2)
      else (targetLambda φ k n ((k - 2) * (N + N_cap)) * k.choose 2 * (n * n)) / 3) ≤
      2 * K_f ^ 2 * Q ^ 3 := by
    have hm1 : (targetLambda φ k n ((k - 2) * (N + N_cap)) * k.choose 2 * (n * n)) / 3 ≤
        K_f ^ 2 * Q ^ 3 := by
      refine (Nat.div_le_self _ 3).trans ?_
      calc _ ≤ (K_f * Q) * K_f * (Q * Q) :=
            Nat.mul_le_mul (Nat.mul_le_mul hlamQ (by dsimp only [K_f]; omega))
              (Nat.mul_le_mul hnQ hnQ)
        _ = K_f ^ 2 * Q ^ 3 := by ring
    split_ifs
    · have hm2 : k * ((n * (n - 1)) / 2) * (k * n - 2) ≤ K_f ^ 2 * Q ^ 3 := by
        calc _ ≤ K_f * (Q * Q) * (K_f * Q) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [K_f]; omega) hnC2Q)
                ((Nat.sub_le _ 2).trans (Nat.mul_le_mul (by dsimp only [K_f]; omega) hnQ))
          _ = K_f ^ 2 * Q ^ 3 := by ring
      calc _ ≤ K_f ^ 2 * Q ^ 3 + K_f ^ 2 * Q ^ 3 := Nat.add_le_add hm1 hm2
        _ = 2 * K_f ^ 2 * Q ^ 3 := by ring
    · calc _ ≤ K_f ^ 2 * Q ^ 3 := hm1
        _ ≤ 2 * (K_f ^ 2 * Q ^ 3) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 2 * K_f ^ 2 * Q ^ 3 := by ring
  have hbN : (if 0 ≤ symBeta φ then 0 else (symBeta φ).natAbs) ≤ S_c := by
    dsimp only [S_c]; split_ifs <;> omega
  have hgN : (if 0 ≤ symGamma φ then 0 else (symGamma φ).natAbs) ≤ S_c := by
    dsimp only [S_c]; split_ifs <;> omega
  have hdN : (if 0 ≤ symDelta φ then 0 else (symDelta φ).natAbs) ≤ S_c := by
    dsimp only [S_c]; split_ifs <;> omega
  have hU_id : deg3CalcBound φ k * (N + 1) ^ 3 = 20 * S_c * K_f ^ 2 * Q ^ 3 := by
    rw [deg3CalcBound_eq]; dsimp only [S_c, K_f, Q, M_n, N_cap, B]
    rw [Nat.mul_pow]; ring
  rw [hU_id]
  have t1 := Nat.mul_le_mul hbN hbM
  have t2 := Nat.mul_le_mul hgN hgM
  have t3 := Nat.mul_le_mul hdN hdM
  rw [deg3NegPart_eq]
  dsimp only [N_cap, B, n] at t1 t2 t3 ⊢
  exact (Nat.add_le_add (Nat.add_le_add t1 t2) t3).trans
    (nat_2_3_2_le_20 S_c (K_f ^ 2) (Q ^ 3))

/-- Core degree-3 Word-RAM hardness reduction: if `3 < k`, `charDeg φ = 3`, `ε' ≤ 1 / 2`, and
`MaxCSPInLinearPlusRate [ConstraintPred.mk 3 φ] k ((k : ℝ) - ε')`, then general `3`-uniform
`k`-clique detection is solvable at rate `(k : ℝ) - ε'` (`GeneralHypercliqueAtRate 3 k ((k : ℝ) -
ε')`). -/
theorem generalHypercliqueAtRate_three_of_maxCSPInLinearPlusRate
    (φ : (Fin 3 → Bool) → Bool) {k : ℕ} {ε' : ℝ}
    (hk : 3 < k) (hdeg : charDeg φ = 3) (hε' : ε' ≤ 1 / 2)
    (hsolv : MaxCSPInLinearPlusRate [ConstraintPred.mk 3 φ] k ((k : ℝ) - ε')) :
    GeneralHypercliqueAtRate 3 k ((k : ℝ) - ε') := by
  obtain ⟨kW_s, r_s, p_s, time_s, K_s, hkW_s, hK_s, hp_s, hb_s⟩ := hsolv
  let N_cap := deg3PadCap φ k
  let B := templateSize 3 k
  let Cv := k * B
  let R_pipe := max 26 r_s
  have hR7 : 7 ≤ R_pipe := by dsimp [R_pipe]; omega
  have hr_le : r_s ≤ R_pipe := le_max_right 26 r_s
  have h26_le : 26 ≤ R_pipe := le_max_left 26 r_s
  let preCode : Code .standard R_pipe := (deg3PreCode φ k).rename (Fin.castLE h26_le)
  let p_pipe : Program .standard R_pipe :=
    composeCleanScalarPipe hR7 hr_le preCode ⟨6, by omega⟩ ⟨19, by omega⟩ p_s ⟨0, by omega⟩
      (.op (.copy ⟨0, by omega⟩ ⟨0, by omega⟩)) ⟨0, by omega⟩
  let postCode : Code .standard (R_pipe + 8) :=
    .seq (.op (.bin .add ⟨R_pipe + 7, by omega⟩ ⟨R_pipe + 3, by omega⟩ ⟨R_pipe + 2, by omega⟩)) <|
    .branch (.lt ⟨R_pipe + 7, by omega⟩ ⟨R_pipe + 1, by omega⟩)
      (.op (.const ⟨R_pipe + 4, by omega⟩ 0))
      (.op (.const ⟨R_pipe + 4, by omega⟩ 1))
  let fullProg : Program .standard (R_pipe + 8) :=
    wrapGuardAuxProg p_pipe (deg3CalcAuxCode (r := R_pipe) φ k) postCode
  let C_pre_w := 60 * ((Cv + 4) * (N_cap + 5)) ^ 5
  let C_calc_w := deg3CalcBound φ k
  let C_mult := C_pre_w + 4 * C_calc_w + 20
  let kW_red := Nat.log 2 (C_mult + 1) + 1 + 5
  let C_scale := 20 * (Cv * (N_cap + 2) + 4) ^ 3
  let kW_sub := (max kW_s 3 * (Nat.log 2 C_scale + 2)) * 3
  let kW := max kW_red kW_sub
  let C_step := 250 + 30 * 3 + (2 * 3 + 5) * Nat.factorial 3 + 4 * Cv ^ 3
  let targetCSP (x : Σ N : ℕ, TauCeti.UniformHypergraph 3 (Fin N)) :
      CSPInstance [ConstraintPred.mk 3 φ] :=
    deg3TargetInstance φ (regularizeHypergraph (k := k) (by decide : 2 ≤ 3)
      (padHypergraph N_cap x.2))
  let T_pre_fn (N : ℕ) : ℕ :=
    let N_pad := N + N_cap
    let n := N_pad * B
    8 + C_step * (Cv ^ 3 * N_pad ^ 3 + 1) +
      (6 * ((6 * Cv ^ 3 + 20) * (N_pad ^ 3 + 1)) + 38) + 250 * ((k * n) ^ 3 + 1)
  let timeFn (x : Σ N : ℕ, TauCeti.UniformHypergraph 3 (Fin N)) (w : ℕ) : ℕ :=
    let n := (x.1 + N_cap) * B
    80 + R_pipe + 8 +
      (T_pre_fn x.1 + 6 * (55 * ((k * n) ^ 3 + 1)) + R_pipe + 16 + time_s (targetCSP x) w) + 5
  let M_v1 := Cv * (N_cap + 1)
  let γ := (k : ℝ) - ε'
  obtain ⟨C_Mvγ, hCMvγ⟩ := exists_nat_gt ((M_v1 : ℝ) ^ γ)
  let C_ovh := 200 + 2 * R_pipe + (C_step + 40 * Cv ^ 3 + 700) * (M_v1 ^ 3 + 2)
  let K_tot := C_ovh + K_s * (12 * M_v1 ^ 3 + max C_Mvγ 1)
  have hCSP_bounds : ∀ x : Σ N : ℕ, TauCeti.UniformHypergraph 3 (Fin N),
      (targetCSP x).n = k * ((x.1 + N_cap) * B) ∧
      (targetCSP x).constraints.length ≤ 12 * (k * ((x.1 + N_cap) * B)) ^ 3 ∧
      (targetCSP x).scale ≤ C_scale * (x.1 + 3) ^ 3 := fun x ↦ by
    let n := (x.1 + N_cap) * B
    let G := regularizeHypergraph (k := k) (by decide : 2 ≤ 3) (padHypergraph N_cap x.2)
    have hn_eq : (targetCSP x).n = k * n := (constraints_deg3TargetInstance_eq φ G).1
    have hcon_eq := (constraints_deg3TargetInstance_eq φ G).2
    have hlenA : (hypergraphSymConstraints φ (targetGraph φ G)).length ≤ 6 * (k * n) ^ 3 := by
      rw [hypergraphSymConstraints_eq]
      split_ifs with hMv
      · rw [List.length_flatMap]
        have h6 : ∀ u₀ u₁ u₂ : Fin (k * n), (symTripleConstraints φ u₀ u₁ u₂).length = 6 :=
          fun _ _ _ ↦ rfl
        simp only [h6, List.map_const', List.sum_replicate, Finset.length_sort, smul_eq_mul]
        have hcard_le : ((toFinUniform (targetGraph φ G)).edges.image
            (fun e ↦ listBaseCode (k * n) (edgeSortedList e))).card ≤ (k * n) ^ 3 :=
          Finset.card_image_le.trans (card_edges_le_pow _)
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right 6 hcard_le
      · simp
    have hlenB : (intraPartSymConstraints φ k n).length ≤ 6 * (k * n) ^ 3 := by
      have hB_pos : 1 ≤ B := templateSize_pos (by decide) k
      have hNcap_pos : 1 ≤ N_cap := by
        dsimp only [N_cap]; rw [deg3PadCap_eq]; exact Nat.mul_pos (by omega) (by omega)
      have hn0 : 0 < n := Nat.mul_pos (by omega) hB_pos
      have hMv : 0 < k * n := Nat.mul_pos (by omega) hn0
      have hfl4 : ((intraPartSymConstraints φ k n).flatMap fun c ↦
          c.predIdx.val :: List.ofFn
            (fun j : Fin (([ConstraintPred.mk 3 φ])[c.predIdx]).arity ↦
              (c.vars j).val)).length = 4 * (intraPartSymConstraints φ k n).length := by
        rw [List.length_flatMap]
        have h4 : ∀ c : CSPConstraint [ConstraintPred.mk 3 φ] (k * n),
            (c.predIdx.val :: List.ofFn
              (fun j : Fin (([ConstraintPred.mk 3 φ])[c.predIdx]).arity ↦
                (c.vars j).val)).length = 4 := fun c ↦ by
          rcases c with ⟨⟨i, hi⟩, vars⟩
          simp only [List.length_singleton, Nat.lt_one_iff] at hi
          subst hi; rfl
        rw [List.map_congr_left (fun c _ ↦ h4 c), List.map_const', List.sum_replicate,
          smul_eq_mul, Nat.mul_comm]
      rw [intraPartSymConstraints_words_eq φ hn0 hMv, List.length_flatMap,
        List.map_congr_left (g := fun _ ↦ 24) (fun _ _ ↦ length_deg3TripleWords φ _ _ _),
        List.map_const', List.sum_replicate, List.length_map, smul_eq_mul] at hfl4
      have hfilt_le : (((List.range ((k * n) * n * (k * n))).filter
          (deg3PhaseBValid hn0 hMv)).length) ≤ (k * n) ^ 3 := by
        calc _ ≤ (List.range ((k * n) * n * (k * n))).length := List.length_filter_le _ _
          _ = (k * n) * n * (k * n) := List.length_range
          _ ≤ (k * n) * (k * n) * (k * n) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left n (by omega)))
          _ = (k * n) ^ 3 := by ring
      omega
    have hm_le : (targetCSP x).constraints.length ≤ 12 * (k * n) ^ 3 := by
      have hlen_eq : (targetCSP x).constraints.length =
          (hypergraphSymConstraints φ (targetGraph φ G) ++
            if deg3NeedIntra φ then intraPartSymConstraints φ k n else []).length :=
        congrArg List.length hcon_eq
      rw [hlen_eq, List.length_append]
      split_ifs
      · omega
      · simp only [List.length_nil]; omega
    have hsc_le : (targetCSP x).scale ≤ C_scale * (x.1 + 3) ^ 3 := by
      have hkn_le : k * n ≤ (Cv * (N_cap + 2)) * (x.1 + 3) := by
        calc k * n = Cv * (x.1 + N_cap) := by dsimp only [n, Cv]; ring
          _ ≤ Cv * ((N_cap + 2) * (x.1 + 3)) :=
              Nat.mul_le_mul_left Cv (by
                calc x.1 + N_cap ≤ 1 * (x.1 + 3) + N_cap * (x.1 + 3) :=
                      Nat.add_le_add (by omega) (Nat.le_mul_of_pos_right _ (by omega))
                  _ = (N_cap + 1) * (x.1 + 3) := by ring
                  _ ≤ (N_cap + 2) * (x.1 + 3) := Nat.mul_le_mul_right _ (by omega))
          _ = (Cv * (N_cap + 2)) * (x.1 + 3) := by ring
      have hkn3_le : (k * n) ^ 3 ≤ (Cv * (N_cap + 2)) ^ 3 * (x.1 + 3) ^ 3 := by
        calc (k * n) ^ 3 ≤ ((Cv * (N_cap + 2)) * (x.1 + 3)) ^ 3 := Nat.pow_le_pow_left hkn_le 3
          _ = (Cv * (N_cap + 2)) ^ 3 * (x.1 + 3) ^ 3 := Nat.mul_pow _ _ 3
      have h1_cube : 27 ≤ (x.1 + 3) ^ 3 := by
        calc 27 = 3 ^ 3 := by decide
          _ ≤ (x.1 + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hkn1_le : k * n ≤ (k * n) ^ 3 := Nat.le_self_pow (by decide) (k * n)
      have hfam : ([ConstraintPred.mk 3 φ] : ConstraintFamily).length = 1 ∧
          familyMaxArity [ConstraintPred.mk 3 φ] = 3 := ⟨rfl, rfl⟩
      rw [CSPInstance.scale_eq]
      rw [hfam.1, hfam.2]
      dsimp only [C_scale]
      have hbase_pos : 1 ≤ (Cv * (N_cap + 2) + 4) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      have hbase_ge : (Cv * (N_cap + 2)) ^ 3 ≤ (Cv * (N_cap + 2) + 4) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have hkn3_big : (k * n) ^ 3 ≤ (Cv * (N_cap + 2) + 4) ^ 3 * (x.1 + 3) ^ 3 :=
        hkn3_le.trans (Nat.mul_le_mul_right _ hbase_ge)
      have h7_le : 7 ≤ (Cv * (N_cap + 2) + 4) ^ 3 * (x.1 + 3) ^ 3 :=
        (by omega : 7 ≤ 1 * 27).trans (Nat.mul_le_mul hbase_pos h1_cube)
      have htot : (targetCSP x).n + (targetCSP x).constraints.length + 1 + 3 + 3 ≤
          14 * ((Cv * (N_cap + 2) + 4) ^ 3 * (x.1 + 3) ^ 3) := by omega
      exact htot.trans (by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    exact ⟨hn_eq, hm_le, hsc_le⟩
  refine ⟨kW, R_pipe + 8, fullProg, timeFn, K_tot,
    by dsimp [kW, kW_red]; omega, by dsimp [K_tot, C_ovh]; omega,
    fun x w hw _ ↦ ?_, fun x w hn hw ↦ ?_⟩
  · -- Correctness (`ComputesInTime`):
    have hw_red : logWidth kW_red (x.1 + 3) ≤ w :=
      (logWidth_mono (le_max_left _ _) le_rfl).trans hw
    have hfit_mult : Fits w (C_mult * (x.1 + 3) ^ 5) :=
      fits_const_mul_pow_of_logWidth (by omega : 2 ≤ x.1 + 3) hw_red
    have h35_pos : 1 ≤ (x.1 + 3) ^ 5 := Nat.one_le_pow 5 _ (by omega)
    have hf1 : Fits w 1 :=
      hfit_mult.of_le (Nat.mul_pos (by dsimp only [C_mult]; omega) h35_pos)
    have hfit_calc : Fits w (deg3CalcBound φ k * (x.1 + 1) ^ 3) := by
      refine hfit_mult.of_le ?_
      have h1 : (x.1 + 1) ^ 3 ≤ (x.1 + 3) ^ 5 := by
        calc (x.1 + 1) ^ 3 ≤ (x.1 + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ ≤ (x.1 + 3) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      exact Nat.mul_le_mul (by dsimp only [C_mult, C_calc_w]; omega) h1
    have hfit_pre : Fits w (60 * ((Cv + 4) * (x.1 + N_cap + 4)) ^ 5) := by
      refine hfit_mult.of_le ?_
      have h1 : (Cv + 4) * (x.1 + N_cap + 4) ≤ ((Cv + 4) * (N_cap + 5)) * (x.1 + 3) := by
        rw [Nat.mul_assoc]
        refine Nat.mul_le_mul_left (Cv + 4) ?_
        calc x.1 + N_cap + 4 = (x.1 + 3) + (N_cap + 1) := by omega
          _ ≤ 1 * (x.1 + 3) + (N_cap + 1) * (x.1 + 3) :=
              Nat.add_le_add (by omega) (Nat.le_mul_of_pos_right _ (by omega))
          _ = (N_cap + 2) * (x.1 + 3) := by ring
          _ ≤ (N_cap + 5) * (x.1 + 3) := Nat.mul_le_mul_right _ (by omega)
      calc 60 * ((Cv + 4) * (x.1 + N_cap + 4)) ^ 5
          ≤ 60 * (((Cv + 4) * (N_cap + 5)) * (x.1 + 3)) ^ 5 :=
            Nat.mul_le_mul_left 60 (Nat.pow_le_pow_left h1 5)
        _ = C_pre_w * (x.1 + 3) ^ 5 := by dsimp only [C_pre_w]; rw [Nat.mul_pow]; ring
        _ ≤ C_mult * (x.1 + 3) ^ 5 := Nat.mul_le_mul_right _ (by dsimp only [C_mult]; omega)
    obtain ⟨_, _, hsc_le⟩ := hCSP_bounds x
    have hw_sub : logWidth (max kW_s 3) (targetCSP x).scale ≤ w := by
      calc logWidth (max kW_s 3) (targetCSP x).scale
          ≤ logWidth (max kW_s 3) (C_scale * (x.1 + 3) ^ 3) := logWidth_mono le_rfl hsc_le
        _ ≤ logWidth (max kW_s 3 * (Nat.log 2 C_scale + 2)) ((x.1 + 3) ^ 3) :=
            logWidth_const_mul_le _ _ _
        _ ≤ logWidth kW_sub (x.1 + 3) := logWidth_pow_le _ _ 3 (by decide)
        _ ≤ logWidth kW (x.1 + 3) := logWidth_mono (le_max_right _ _) le_rfl
        _ ≤ w := hw
    have hw_s1 : logWidth kW_s (targetCSP x).scale ≤ w :=
      (logWidth_mono (le_max_left _ _) le_rfl).trans hw_sub
    have hw_s3 : logWidth 3 (targetCSP x).scale ≤ w :=
      (logWidth_mono (le_max_right _ _) le_rfl).trans hw_sub
    obtain ⟨n_s, hexec_s, hns_le⟩ :=
      hp_s (targetCSP x) w hw_s1 ((inputFits_encodeCSPInstance (targetCSP x)).mono hw_s3)
    obtain ⟨y0, ⟨n0, hn0_le, ey0⟩, hy0_out, hy0_len, hy0_b1, hy0_b2, hy0_zero⟩ :=
      exec_deg3PreCode φ hk x.2 hfit_pre
    have hinj := Fin.castLE_injective h26_le
    let inp := encodeUniformHypergraph x.1 x.2
    let yR := y0.extend (Fin.castLE h26_le) (.init inp)
    have eyR : Exec w preCode (.init inp) yR n0 :=
      (ey0 : Exec w (deg3PreCode φ k)
        ((Data.init inp : Data R_pipe).comap (Fin.castLE h26_le)) y0 n0).rename hinj
    have hyR_6 : yR.regs ⟨6, by omega⟩ = y0.regs ⟨6, by decide⟩ :=
      congrFun (congrArg Data.regs (Data.comap_extend hinj y0 _)) ⟨6, by decide⟩
    have hyR_19 : yR.regs ⟨19, by omega⟩ = y0.regs ⟨19, by decide⟩ :=
      congrFun (congrArg Data.regs (Data.comap_extend hinj y0 _)) ⟨19, by decide⟩
    let n := (x.1 + N_cap) * B
    let bnd := min (55 * ((k * n) ^ 3 + 1)) (60 * (k * n + 3) ^ 3)
    have hfit_bnd : Fits w bnd := by
      refine (hfit_pre.of_le ?_).of_le (min_le_right _ _)
      have hkn : k * n + 3 ≤ (Cv + 4) * (x.1 + N_cap + 4) := by
        have : k * n = Cv * (x.1 + N_cap) := by dsimp only [n, Cv]; ring
        rw [this]
        calc Cv * (x.1 + N_cap) + 3 ≤ Cv * (x.1 + N_cap + 4) + 4 * (x.1 + N_cap + 4) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
          _ = (Cv + 4) * (x.1 + N_cap + 4) := by ring
      have h35 : (k * n + 3) ^ 3 ≤ ((Cv + 4) * (x.1 + N_cap + 4)) ^ 5 := by
        calc (k * n + 3) ^ 3 ≤ ((Cv + 4) * (x.1 + N_cap + 4)) ^ 3 := Nat.pow_le_pow_left hkn 3
          _ ≤ ((Cv + 4) * (x.1 + N_cap + 4)) ^ 5 :=
              Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) (by decide)
      exact Nat.mul_le_mul_left 60 h35
    obtain ⟨nPipe, hexec_pipe, hpipe_le⟩ :=
      executes_cleanScalarPipe (T_post := 1) (ans := maxCSPVal k (targetCSP x))
        hR7 hr_le preCode ⟨6, by omega⟩ ⟨19, by omega⟩ p_s ⟨0, by omega⟩
        (.op (.copy ⟨0, by omega⟩ ⟨0, by omega⟩)) ⟨0, by omega⟩
        inp (encodeCSPInstance (targetCSP x))
        ⟨yR, ⟨n0, hn0_le, eyR⟩, by rwa [show yR.mem = y0.mem from rfl, hyR_6],
          by rwa [hyR_6, hyR_19],
          by rw [hyR_19]; exact le_min hy0_b1 hy0_b2,
          by intro a ha; rw [hyR_19] at ha; exact hy0_zero a ha⟩
        hfit_bnd
        hexec_s
        (fun z hz ↦ ⟨z.set ⟨0, by omega⟩ (z.regs ⟨0, by omega⟩), ExecWithin.copy, by simp [hz]⟩)
    -- Threshold comparison `deg3PosPart ≤ maxCSPVal + deg3NegPart`:
    have hiff_clq := maxCSPVal_deg3TargetInstance_padded_iff φ hk hdeg x.2
    have hthresh_eq := deg3Threshold_eq_sub φ hk hdeg x.2
    dsimp only at hiff_clq hthresh_eq
    rw [← hthresh_eq] at hiff_clq
    have hpos_iff : deg3PosPart φ k x.1 ≤ maxCSPVal k (targetCSP x) + deg3NegPart φ k x.1 ↔
        UniformHypergraph.HasClique x.2 k := by
      have h1 : deg3PosPart φ k x.1 ≤ maxCSPVal k (targetCSP x) + deg3NegPart φ k x.1 ↔
          (deg3PosPart φ k x.1 : ℤ) - (deg3NegPart φ k x.1 : ℤ) ≤
            (maxCSPVal k (targetCSP x) : ℤ) := by omega
      exact h1.trans hiff_clq
    have hmax_le_m : maxCSPVal k (targetCSP x) ≤ 12 * (k * n) ^ 3 := by
      have hle_len : maxCSPVal k (targetCSP x) ≤ (targetCSP x).constraints.length := by
        rw [maxCSPVal_eq_sup]
        exact Finset.sup_le fun a _ ↦ List.length_filter_le _ _
      exact hle_len.trans (hCSP_bounds x).2.1
    have hsum_fits : Fits w (maxCSPVal k (targetCSP x) + deg3NegPart φ k x.1) := by
      refine hfit_mult.of_le ?_
      have hneg_le : deg3NegPart φ k x.1 ≤ C_calc_w * (x.1 + 1) ^ 3 :=
        deg3NegPart_le_deg3CalcBound φ hk x.1
      have h12_le : 12 * (k * n) ^ 3 ≤ C_pre_w * (x.1 + 3) ^ 5 := by
        have hkn : k * n ≤ ((Cv + 4) * (N_cap + 5)) * (x.1 + 3) := by
          calc k * n = Cv * (x.1 + N_cap) := by dsimp only [n, Cv]; ring
            _ ≤ (Cv + 4) * ((N_cap + 5) * (x.1 + 3)) :=
                Nat.mul_le_mul (by omega) (by
                  calc x.1 + N_cap ≤ 1 * (x.1 + 3) + N_cap * (x.1 + 3) :=
                        Nat.add_le_add (by omega) (Nat.le_mul_of_pos_right _ (by omega))
                    _ = (N_cap + 1) * (x.1 + 3) := by ring
                    _ ≤ (N_cap + 5) * (x.1 + 3) := Nat.mul_le_mul_right _ (by omega))
            _ = ((Cv + 4) * (N_cap + 5)) * (x.1 + 3) := by ring
        have h35 : (k * n) ^ 3 ≤ (((Cv + 4) * (N_cap + 5)) * (x.1 + 3)) ^ 5 := by
          calc (k * n) ^ 3 ≤ (((Cv + 4) * (N_cap + 5)) * (x.1 + 3)) ^ 3 :=
                Nat.pow_le_pow_left hkn 3
            _ ≤ (((Cv + 4) * (N_cap + 5)) * (x.1 + 3)) ^ 5 :=
                Nat.pow_le_pow_right
                  (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by decide)
        calc 12 * (k * n) ^ 3
            ≤ 60 * (((Cv + 4) * (N_cap + 5)) * (x.1 + 3)) ^ 5 :=
              Nat.mul_le_mul (by decide) h35
          _ = C_pre_w * (x.1 + 3) ^ 5 := by dsimp only [C_pre_w]; rw [Nat.mul_pow]; ring
      have h1_35 : (x.1 + 1) ^ 3 ≤ (x.1 + 3) ^ 5 := by
        calc (x.1 + 1) ^ 3 ≤ (x.1 + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ ≤ (x.1 + 3) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      have hneg_35 : C_calc_w * (x.1 + 1) ^ 3 ≤ C_calc_w * (x.1 + 3) ^ 5 :=
        Nat.mul_le_mul_left C_calc_w h1_35
      calc maxCSPVal k (targetCSP x) + deg3NegPart φ k x.1
          ≤ C_pre_w * (x.1 + 3) ^ 5 + C_calc_w * (x.1 + 3) ^ 5 :=
            Nat.add_le_add (hmax_le_m.trans h12_le) (hneg_le.trans hneg_35)
        _ = (C_pre_w + C_calc_w) * (x.1 + 3) ^ 5 := by ring
        _ ≤ C_mult * (x.1 + 3) ^ 5 := Nat.mul_le_mul_right _ (by dsimp only [C_mult]; omega)
    let ans := if x ∈ {x : Σ N : ℕ, TauCeti.UniformHypergraph 3 (Fin N) |
        UniformHypergraph.HasClique x.2 k} then 1 else 0
    have hcalc := exec_deg3CalcAuxCode (r := R_pipe) (w := w) φ hk x.2 hfit_calc
    obtain ⟨nTot, hexec_tot, hnt_le⟩ :=
      executes_wrapGuardAuxProg_sub (T_post := 5) (ans := ans)
        p_pipe (deg3CalcAuxCode (r := R_pipe) φ k) postCode inp hf1 hcalc hexec_pipe
        (fun z hz_res hz_a1 hz_a2 ↦ by
          let sumVal := maxCSPVal k (targetCSP x) + deg3NegPart φ k x.1
          let z1 := z.set ⟨R_pipe + 7, by omega⟩ sumVal
          have e1 : ExecWithin w (.op (.bin .add ⟨R_pipe + 7, by omega⟩ ⟨R_pipe + 3, by omega⟩
              ⟨R_pipe + 2, by omega⟩)) z z1 1 :=
            exec_bin' .add _ _ _ z sumVal
              (by simp [BinOp.eval, hz_res, hz_a2, sumVal]) hsum_fits
          by_cases hlt_p : sumVal < deg3PosPart φ k x.1
          · have hc : Cond.Holds (.lt ⟨R_pipe + 7, by omega⟩ ⟨R_pipe + 1, by omega⟩) z1 := by
              simp [Cond.holds_lt, z1, hz_a1, hlt_p]
            let u := z1.set ⟨R_pipe + 4, by omega⟩ 0
            have hans0 : ans = 0 :=
              ite_eq_right (fun hclq ↦ Nat.not_le_of_gt hlt_p (hpos_iff.mpr hclq))
            exact ⟨u,
              ExecWithin.mono
                (ExecWithin.seq e1 ⟨1 + 1, le_rfl, .branch_pos hc (Exec.const (fits_zero w))⟩)
                (by decide),
              by simp [u, hans0]⟩
          · have hc : ¬Cond.Holds (.lt ⟨R_pipe + 7, by omega⟩ ⟨R_pipe + 1, by omega⟩) z1 := by
              simp [Cond.holds_lt, z1, hz_a1, hlt_p]
            let u := z1.set ⟨R_pipe + 4, by omega⟩ 1
            have hans1 : ans = 1 :=
              ite_eq_left (hpos_iff.mp (Nat.le_of_not_lt hlt_p))
            exact ⟨u,
              ExecWithin.mono
                (ExecWithin.seq e1 ⟨1 + 2, le_rfl, .branch_neg hc (Exec.const hf1)⟩)
                (by decide),
              by simp [u, hans1]⟩)
    have hbnd1 : bnd ≤ 55 * ((k * n) ^ 3 + 1) := min_le_left _ _
    refine ⟨ans, nTot, hexec_tot, ?_, by dsimp [ans]; split_ifs <;> decide,
      by dsimp [ans]; split_ifs with h <;> simp [h]⟩
    dsimp only [timeFn, T_pre_fn, C_step, Cv, N_cap, B, n, bnd] at hnt_le hpipe_le hn0_le hns_le
    dsimp only [timeFn, T_pre_fn, C_step, Cv, N_cap, B, n, bnd] at hbnd1 ⊢
    omega
  · -- Asymptotic `O(N^{k - ε'})` time bound (`1 ≤ x.1`):
    obtain ⟨hn_eq, hm_le, hsc_le⟩ := hCSP_bounds x
    have hw_sub : logWidth kW_s (targetCSP x).scale ≤ w := by
      calc logWidth kW_s (targetCSP x).scale
          ≤ logWidth (max kW_s 3) (targetCSP x).scale := logWidth_mono (le_max_left _ _) le_rfl
        _ ≤ logWidth (max kW_s 3) (C_scale * (x.1 + 3) ^ 3) := logWidth_mono le_rfl hsc_le
        _ ≤ logWidth (max kW_s 3 * (Nat.log 2 C_scale + 2)) ((x.1 + 3) ^ 3) :=
            logWidth_const_mul_le _ _ _
        _ ≤ logWidth kW_sub (x.1 + 3) := logWidth_pow_le _ _ 3 (by decide)
        _ ≤ logWidth kW (x.1 + 3) := logWidth_mono (le_max_right _ _) le_rfl
        _ ≤ w := hw
    have hB_pos : 1 ≤ B := templateSize_pos (by decide) k
    have hn_csp1 : 1 ≤ (targetCSP x).n := by
      rw [hn_eq]
      exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hB_pos)
    have hb0 := hb_s (targetCSP x) w hn_csp1 hw_sub
    have hNpad_le : x.1 + N_cap ≤ (N_cap + 1) * x.1 := by nlinarith
    have hkn_le : k * ((x.1 + N_cap) * B) ≤ M_v1 * x.1 := by
      dsimp only [M_v1, Cv]
      calc k * ((x.1 + N_cap) * B) = (k * B) * (x.1 + N_cap) := by ring
        _ ≤ (k * B) * ((N_cap + 1) * x.1) := Nat.mul_le_mul_left _ hNpad_le
        _ = ((k * B) * (N_cap + 1)) * x.1 := by ring
    have hkn3_le : (k * ((x.1 + N_cap) * B)) ^ 3 ≤ M_v1 ^ 3 * x.1 ^ 3 :=
      (Nat.pow_le_pow_left hkn_le 3).trans_eq (Nat.mul_pow M_v1 x.1 3)
    have hCvNp_le : Cv ^ 3 * (x.1 + N_cap) ^ 3 ≤ M_v1 ^ 3 * x.1 ^ 3 := by
      have : Cv * (x.1 + N_cap) = k * ((x.1 + N_cap) * B) := by dsimp [Cv]; ring
      rw [← Nat.mul_pow, this]
      exact hkn3_le
    have hNp3_le : (x.1 + N_cap) ^ 3 ≤ M_v1 ^ 3 * x.1 ^ 3 := by
      have hCv1 : 1 ≤ Cv ^ 3 := Nat.one_le_pow 3 Cv (Nat.mul_pos (by omega) hB_pos)
      have h1 : (x.1 + N_cap) ^ 3 ≤ Cv ^ 3 * (x.1 + N_cap) ^ 3 := by
        simpa using Nat.mul_le_mul_right ((x.1 + N_cap) ^ 3) hCv1
      exact h1.trans hCvNp_le
    have h1_le_x3 : 1 ≤ x.1 ^ 3 := Nat.one_le_pow 3 x.1 hn
    have hovh_nat : 80 + R_pipe + 8 +
        (T_pre_fn x.1 + 6 * (55 * ((k * ((x.1 + N_cap) * B)) ^ 3 + 1)) + R_pipe + 16) + 5 ≤
        C_ovh * x.1 ^ 3 := by
      dsimp only [T_pre_fn, C_ovh]
      have h6_clean : 6 * ((6 * Cv ^ 3 + 20) * ((x.1 + N_cap) ^ 3 + 1)) =
          (36 * Cv ^ 3 + 120) * (x.1 + N_cap) ^ 3 + (36 * Cv ^ 3 + 120) := by ring
      rw [h6_clean]
      have hmul_step := Nat.mul_le_mul_left C_step hCvNp_le
      have hmul_clean := Nat.mul_le_mul_left (36 * Cv ^ 3 + 120) hNp3_le
      have hmul_emit := Nat.mul_le_mul_left (250 + 330) hkn3_le
      have hconst1 : 200 + 2 * R_pipe ≤ (200 + 2 * R_pipe) * x.1 ^ 3 :=
        Nat.le_mul_of_pos_right _ h1_le_x3
      have hconst2 : C_step + (36 * Cv ^ 3 + 120) + (250 + 330) ≤
          (C_step + 40 * Cv ^ 3 + 700) * (2 * x.1 ^ 3) := by
        have h1 : C_step + (36 * Cv ^ 3 + 120) + (250 + 330) ≤ C_step + 40 * Cv ^ 3 + 700 := by
          omega
        exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))
      have hmain : C_step * (Cv ^ 3 * (x.1 + N_cap) ^ 3) +
          (36 * Cv ^ 3 + 120) * (x.1 + N_cap) ^ 3 +
          (250 + 330) * (k * ((x.1 + N_cap) * B)) ^ 3 ≤
          (C_step + 40 * Cv ^ 3 + 700) * (M_v1 ^ 3 * x.1 ^ 3) := by
        calc _ ≤ C_step * (M_v1 ^ 3 * x.1 ^ 3) + (36 * Cv ^ 3 + 120) * (M_v1 ^ 3 * x.1 ^ 3) +
              (250 + 330) * (M_v1 ^ 3 * x.1 ^ 3) :=
                Nat.add_le_add (Nat.add_le_add hmul_step hmul_clean) hmul_emit
          _ = (C_step + (36 * Cv ^ 3 + 120) + (250 + 330)) * (M_v1 ^ 3 * x.1 ^ 3) := by ring
          _ ≤ (C_step + 40 * Cv ^ 3 + 700) * (M_v1 ^ 3 * x.1 ^ 3) :=
                Nat.mul_le_mul_right _ (by omega)
      have hEqR : (200 + 2 * R_pipe + (C_step + 40 * Cv ^ 3 + 700) * (M_v1 ^ 3 + 2)) * x.1 ^ 3 =
          (200 + 2 * R_pipe) * x.1 ^ 3 + (C_step + 40 * Cv ^ 3 + 700) * (M_v1 ^ 3 * x.1 ^ 3) +
          (C_step + 40 * Cv ^ 3 + 700) * (2 * x.1 ^ 3) := by ring
      rw [hEqR]
      have hEqL : 80 + R_pipe + 8 + (8 + C_step * (Cv ^ 3 * (x.1 + N_cap) ^ 3 + 1) +
            ((36 * Cv ^ 3 + 120) * (x.1 + N_cap) ^ 3 + (36 * Cv ^ 3 + 120) + 38) +
            250 * ((k * ((x.1 + N_cap) * B)) ^ 3 + 1) +
            6 * (55 * ((k * ((x.1 + N_cap) * B)) ^ 3 + 1)) + R_pipe + 16) + 5 =
          (155 + 2 * R_pipe) +
          (C_step * (Cv ^ 3 * (x.1 + N_cap) ^ 3) + (36 * Cv ^ 3 + 120) * (x.1 + N_cap) ^ 3 +
            (250 + 330) * (k * ((x.1 + N_cap) * B)) ^ 3) +
          (C_step + (36 * Cv ^ 3 + 120) + (250 + 330)) := by ring
      rw [hEqL]
      exact Nat.add_le_add (Nat.add_le_add (by omega) hmain) hconst2
    have hγ_ge3 : (3 : ℝ) ≤ γ := by
      dsimp only [γ]
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
      linarith
    have hx1_real : (1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hn
    have hx3_le_γ : ((x.1 ^ 3 : ℕ) : ℝ) ≤ (x.1 : ℝ) ^ γ := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1_real hγ_ge3
    have hovh_real : ((80 + R_pipe + 8 +
        (T_pre_fn x.1 + 6 * (55 * ((k * ((x.1 + N_cap) * B)) ^ 3 + 1)) + R_pipe + 16) + 5 : ℕ) :
          ℝ) ≤ (C_ovh : ℝ) * (x.1 : ℝ) ^ γ := by
      have hc : ((80 + R_pipe + 8 +
          (T_pre_fn x.1 + 6 * (55 * ((k * ((x.1 + N_cap) * B)) ^ 3 + 1)) + R_pipe + 16) + 5 : ℕ) :
            ℝ) ≤ (C_ovh : ℝ) * ((x.1 ^ 3 : ℕ) : ℝ) := by exact_mod_cast hovh_nat
      exact hc.trans (mul_le_mul_of_nonneg_left hx3_le_γ (Nat.cast_nonneg C_ovh))
    have hm_real : ((targetCSP x).constraints.length : ℝ) ≤
        ((12 * M_v1 ^ 3 : ℕ) : ℝ) * (x.1 : ℝ) ^ γ := by
      have hm_nat : (targetCSP x).constraints.length ≤ (12 * M_v1 ^ 3) * x.1 ^ 3 :=
        hm_le.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 12 hkn3_le)
      have hc : ((targetCSP x).constraints.length : ℝ) ≤
          ((12 * M_v1 ^ 3 : ℕ) : ℝ) * ((x.1 ^ 3 : ℕ) : ℝ) := by exact_mod_cast hm_nat
      exact hc.trans (mul_le_mul_of_nonneg_left hx3_le_γ (Nat.cast_nonneg _))
    have hn_rpow : ((targetCSP x).n : ℝ) ^ γ ≤
        ((max C_Mvγ 1 : ℕ) : ℝ) * (x.1 : ℝ) ^ γ := by
      have hn_le_real : ((targetCSP x).n : ℝ) ≤ (M_v1 : ℝ) * (x.1 : ℝ) := by
        rw [hn_eq]; exact_mod_cast hkn_le
      calc ((targetCSP x).n : ℝ) ^ γ
          ≤ ((M_v1 : ℝ) * (x.1 : ℝ)) ^ γ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le_real (by linarith)
        _ = (M_v1 : ℝ) ^ γ * (x.1 : ℝ) ^ γ :=
            Real.mul_rpow (Nat.cast_nonneg M_v1) (Nat.cast_nonneg x.1)
        _ ≤ ((max C_Mvγ 1 : ℕ) : ℝ) * (x.1 : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right
              (hCMvγ.le.trans (by exact_mod_cast le_max_left C_Mvγ 1))
              (Real.rpow_nonneg (Nat.cast_nonneg x.1) γ)
    have hsub_real : (time_s (targetCSP x) w : ℝ) ≤
        (K_s : ℝ) * (((12 * M_v1 ^ 3 + max C_Mvγ 1 : ℕ) : ℝ) * (x.1 : ℝ) ^ γ) := by
      refine hb0.trans ?_
      have hsum : ((targetCSP x).constraints.length : ℝ) + ((targetCSP x).n : ℝ) ^ γ ≤
          ((12 * M_v1 ^ 3 + max C_Mvγ 1 : ℕ) : ℝ) * (x.1 : ℝ) ^ γ := by
        push_cast at hm_real hn_rpow ⊢; linarith
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg K_s)
    dsimp only [timeFn, K_tot]
    push_cast at hovh_real hsub_real ⊢
    linarith

/-! ### 4. Theorem 4.2 Part 2 (`d ≥ 3`) and Full Theorem 4.2 (`article.tex:465–471`) -/

/-- Theorem 4.2 Part 2 (`article.tex:469–471`, `O(m + n^{k - ε})` `maxCSP_k(F)`): if
`3 ≤ familyDegree F`, `3 < k`, and `PartiteHypercliqueConjecture 3 k` holds, then for every `ε > 0`,
`maxCSP_k(F)` cannot be solved in `O(m + n^{k - ε})` Word-RAM time. -/
theorem not_maxCSPInLinearPlusRate_deg3 {F : ConstraintFamily} {k : ℕ}
    (hdeg : 3 ≤ familyDegree F) (hk : 3 < k)
    (hHyp : PartiteHypercliqueConjecture 3 k) :
    ∀ ε : ℝ, 0 < ε → ¬ MaxCSPInLinearPlusRate F k ((k : ℝ) - ε) := by
  intro ε hε hsolv
  obtain ⟨_, φ', ε', hdeg_φ', hε'0, hε'le, _, _, hmax'⟩ := reducing_degree hdeg hε hsolv
  have hGen := generalHypercliqueAtRate_three_of_maxCSPInLinearPlusRate φ' hk hdeg_φ'
    (hε'le.trans (min_le_right _ _)) hmax'
  have hGenHyp := (generalHypercliqueConjecture_iff_partite (by decide : 2 ≤ 3) hk).mpr hHyp
  have htarget : hypercliqueTargetExp 3 k = (k : ℝ) := ite_eq_right (by decide : 3 ≠ 2)
  exact hGenHyp ε' hε'0 (by rwa [htarget])

/-- Theorem 4.2 Part 2 (`article.tex:469–471`, `O(n^{k - ε})` `maxCSP_k(F)`): under
`PartiteHypercliqueConjecture 3 k`, `maxCSP_k(F)` (`3 ≤ familyDegree F`, `3 < k`) cannot be solved
in `O(n^{k - ε})` Word-RAM time. -/
theorem not_maxCSPAtRate_deg3 {F : ConstraintFamily} {k : ℕ}
    (hdeg : 3 ≤ familyDegree F) (hk : 3 < k)
    (hHyp : PartiteHypercliqueConjecture 3 k) :
    ∀ ε : ℝ, 0 < ε → ¬ MaxCSPAtRate F k ((k : ℝ) - ε) :=
  fun ε hε h ↦ not_maxCSPInLinearPlusRate_deg3 hdeg hk hHyp ε hε h.toLinearPlusRate

/-- Theorem 4.2 Part 2 (`article.tex:469–471`, `O(m + n^{k - ε})` `minCSP_k(F)`): under
`PartiteHypercliqueConjecture 3 k`, `minCSP_k(F)` (`3 ≤ familyDegree F`, `3 < k`) cannot be solved
in `O(m + n^{k - ε})` Word-RAM time. -/
theorem not_minCSPInLinearPlusRate_deg3 {F : ConstraintFamily} {k : ℕ}
    (hdeg : 3 ≤ familyDegree F) (hk : 3 < k)
    (hHyp : PartiteHypercliqueConjecture 3 k) :
    ∀ ε : ℝ, 0 < ε → ¬ MinCSPInLinearPlusRate F k ((k : ℝ) - ε) := by
  intro ε hε hsolv
  let ε₁ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁_leε : ε₁ ≤ ε := min_le_left _ _
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hmin₁ : MinCSPInLinearPlusRate F k ((k : ℝ) - ε₁) := hsolv.mono (by linarith)
  have hmax_neg : MaxCSPInLinearPlusRate (negConstraintFamily F) k ((k : ℝ) - ε₁) :=
    (maxCSPInLinearPlusRate_neg_iff_minCSPInLinearPlusRate (by linarith)).mpr hmin₁
  have hdeg_neg : 3 ≤ familyDegree (negConstraintFamily F) := by
    rwa [familyDegree_negConstraintFamily]
  exact not_maxCSPInLinearPlusRate_deg3 hdeg_neg hk hHyp ε₁ hε₁_pos hmax_neg

/-- Theorem 4.2 Part 2 (`article.tex:469–471`, `O(n^{k - ε})` `minCSP_k(F)`): under
`PartiteHypercliqueConjecture 3 k`, `minCSP_k(F)` (`3 ≤ familyDegree F`, `3 < k`) cannot be solved
in `O(n^{k - ε})` Word-RAM time. -/
theorem not_minCSPAtRate_deg3 {F : ConstraintFamily} {k : ℕ}
    (hdeg : 3 ≤ familyDegree F) (hk : 3 < k)
    (hHyp : PartiteHypercliqueConjecture 3 k) :
    ∀ ε : ℝ, 0 < ε → ¬ MinCSPAtRate F k ((k : ℝ) - ε) :=
  fun ε hε h ↦ not_minCSPInLinearPlusRate_deg3 hdeg hk hHyp ε hε h.toLinearPlusRate

/-- **Theorem 4.2** (`article.tex:465–471`): fine-grained Word-RAM hardness of `maxCSP_k(F)` and
`minCSP_k(F)` for any constraint family `F` of degree `d = familyDegree F`:
1. if `d = 2` and `2 < k`, assuming `PartiteHypercliqueConjecture 2 k`, neither `maxCSP_k(F)` nor
   `minCSP_k(F)` is solvable in time `O(n^{(\omega / 3 - \varepsilon) k})` for any `ε > 0` (even on
   duplicate-free set instances);
2. if `d ≥ 3` and `3 < k`, assuming `PartiteHypercliqueConjecture 3 k`, neither `maxCSP_k(F)` nor
   `minCSP_k(F)` is solvable in time `O(m + n^{(1 - \varepsilon) k})` (or
   `O(n^{(1 - \varepsilon) k})`) for any `ε > 0`. -/
theorem csp_hardness (F : ConstraintFamily) (k : ℕ) :
    (familyDegree F = 2 → 2 < k → PartiteHypercliqueConjecture 2 k →
      ∀ ε : ℝ, 0 < ε →
        ¬ MaxCSPSetAtRate F k ((matMulOmega / 3 - ε) * (k : ℝ)) ∧
        ¬ MinCSPSetAtRate F k ((matMulOmega / 3 - ε) * (k : ℝ)) ∧
        ¬ MaxCSPAtRate F k ((matMulOmega / 3 - ε) * (k : ℝ)) ∧
        ¬ MinCSPAtRate F k ((matMulOmega / 3 - ε) * (k : ℝ))) ∧
    (3 ≤ familyDegree F → 3 < k → PartiteHypercliqueConjecture 3 k →
      ∀ ε : ℝ, 0 < ε →
        ¬ MaxCSPInLinearPlusRate F k ((1 - ε) * (k : ℝ)) ∧
        ¬ MinCSPInLinearPlusRate F k ((1 - ε) * (k : ℝ)) ∧
        ¬ MaxCSPAtRate F k ((1 - ε) * (k : ℝ)) ∧
        ¬ MinCSPAtRate F k ((1 - ε) * (k : ℝ))) := by
  refine ⟨fun hdeg hk hHyp ε hε ↦ ?_, fun hdeg hk hHyp ε hε ↦ ?_⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hεk : 0 < ε * (k : ℝ) := mul_pos hε hk_pos
    have hrew : (matMulOmega / 3 - ε) * (k : ℝ) = matMulOmega * (k : ℝ) / 3 - ε * (k : ℝ) := by ring
    rw [hrew]
    exact ⟨not_maxCSPSetAtRate_deg2 hdeg hk hHyp _ hεk,
      not_minCSPSetAtRate_deg2 hdeg hk hHyp _ hεk,
      not_maxCSPAtRate_deg2 hdeg hk hHyp _ hεk,
      not_minCSPAtRate_deg2 hdeg hk hHyp _ hεk⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hεk : 0 < ε * (k : ℝ) := mul_pos hε hk_pos
    have hrew : (1 - ε) * (k : ℝ) = (k : ℝ) - ε * (k : ℝ) := by ring
    rw [hrew]
    exact ⟨not_maxCSPInLinearPlusRate_deg3 hdeg hk hHyp _ hεk,
      not_minCSPInLinearPlusRate_deg3 hdeg hk hHyp _ hεk,
      not_maxCSPAtRate_deg3 hdeg hk hHyp _ hεk,
      not_minCSPAtRate_deg3 hdeg hk hHyp _ hεk⟩

/-! ### 5. Non-Degenerate Witnesses for Theorem 4.2 -/

/-- Non-vacuity witness for Theorem 4.2 Part 1 (`d = 2`): `F = [ConstraintPred.mk 3 nae3]` satisfies
`familyDegree F = 2` and `2 < 4`, and even unconditionally `maxCSP_4(F)` is not solvable at rate `1`
on set instances (`not_maxCSPSetAtRate_deg2_of_lt_two`). -/
theorem csp_hardness_witness_deg2 :
    ∃ (F : ConstraintFamily) (k : ℕ),
      familyDegree F = 2 ∧ 2 < k ∧ F.length = 1 ∧ ¬ MaxCSPSetAtRate F k 1 := by
  refine ⟨[ConstraintPred.mk 3 nae3], 4, ?_, by decide, rfl, ?_⟩
  · simp [section1_degree_two_examples.1]
  · exact not_maxCSPSetAtRate_deg2_of_lt_two
      (by simp [section1_degree_two_examples.1]) (by decide) (by norm_num)

/-- Non-vacuity witness for Theorem 4.2 Part 2 (`d ≥ 3`): `F = [ConstraintPred.mk 4 xor4]` satisfies
`3 ≤ familyDegree F` (`familyDegree F = 4`), `3 < 4`, and for any `4`-clique-containing `3`-uniform
hypergraph `H`, the padded regularized target instance attains `deg3Threshold`. -/
theorem csp_hardness_witness_deg3 :
    ∃ (F : ConstraintFamily) (k : ℕ) (φ : (Fin 3 → Bool) → Bool)
      (H : TauCeti.UniformHypergraph 3 (Fin 4)),
      3 ≤ familyDegree F ∧ 3 < k ∧ charDeg φ = 3 ∧
      UniformHypergraph.HasClique H k ∧
      deg3PosPart φ k 4 ≤
        maxCSPVal k (deg3TargetInstance φ
          (regularizeHypergraph (k := k) (by decide : 2 ≤ 3)
            (padHypergraph (deg3PadCap φ k) H))) + deg3NegPart φ k 4 := by
  let φ : (Fin 3 → Bool) → Bool := fun x ↦ x 0 && x 1 && x 2
  let H : TauCeti.UniformHypergraph 3 (Fin 4) :=
    { edges := (Finset.univ : Finset (Fin 4)).powersetCard 3
      edge_card := fun _ he ↦ (Finset.mem_powersetCard.mp he).2 }
  have hdeg_φ : charDeg φ = 3 := by rw [charDeg_eq_sup]; decide
  have hclq : UniformHypergraph.HasClique H 4 :=
    ⟨Finset.univ, by simp, fun e _ he3 ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he3⟩⟩
  have hiff := maxCSPVal_deg3TargetInstance_padded_iff φ (k := 4) (by decide) hdeg_φ H
  have hsub := deg3Threshold_eq_sub φ (k := 4) (by decide) hdeg_φ H
  dsimp only at hiff hsub
  have hle_z : (deg3PosPart φ 4 4 : ℤ) - (deg3NegPart φ 4 4 : ℤ) ≤
      (maxCSPVal 4 (deg3TargetInstance φ
        (regularizeHypergraph (k := 4) (by decide : 2 ≤ 3)
          (padHypergraph (deg3PadCap φ 4) H))) : ℤ) := by
    rw [hsub]; exact hiff.mpr hclq
  refine ⟨[ConstraintPred.mk 4 xor4], 4, φ, H, ?_, by decide, hdeg_φ, hclq, by omega⟩
  simp [xor4_charDeg_four_and_no_pure_threeVarId.1]

end Papers.arxiv_2505_17314

end
