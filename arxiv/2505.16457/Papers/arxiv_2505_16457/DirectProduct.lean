module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuya Hasegawa, François Le Gall, Augusto
   Modanese, "Maximum Separation of Quantum Communication Complexity With and Without Shared
   Entanglement", arXiv:2505.16457, https://arxiv.org/abs/2505.16457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_16457/README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.PCP.TwoProverGame.CHSH
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import Papers.arxiv_2505_16457.ClassicalAndQuantumLowerBounds
public import Papers.arxiv_2505_16457.DirectProductStep
public import Papers.arxiv_2505_16457.Models
public import Papers.arxiv_2505_16457.Prelims
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entanglement-Assisted Direct Product Theorem and CHSH Separation (`arXiv:2505.16457`)

This module finishes the coordinate-selection induction from `protocol_cond_winProb_exists_coord`
to prove the interactive entanglement-assisted direct product theorem (Theorem 5,
`body.tex:98-102`) and derives the maximum `0` vs. `Ω(n)` separation between
non-signaling and entanglement-assisted quantum communication complexity on `CHSH^{\otimes n}`
(Theorem 3, `main.tex:150-152`, `body.tex:217-221`).

It also collects unconditional, non-degenerate joint-hypothesis non-vacuity witnesses for the
headline definitions and theorems across the formalization.

## Main results

* `Papers.arxiv_2505_16457.theorem_direct_product_explicit`:
  explicit-constant form of Theorem 5 (`body.tex:98-102`).
* `Papers.arxiv_2505_16457.theorem_direct_product`:
  existential base-2 logarithm form of Theorem 5 (`Ω(ν^2 n / log(|A|·|B|))`).
* `Papers.arxiv_2505_16457.theorem_chsh`:
  Theorem 3 (`main.tex:150-152`, `body.tex:217-221`): for `CHSH^{\otimes n}`,
  `Q^{NS}(CHSH^{\otimes n}) = 0` with zero error, `Q^*_ε(CHSH^{\otimes n}) ≤ n`, and
  `Q^*_ε(CHSH^{\otimes n}) = Ω(n)` for every bounded error `ε < 1`.
-/

public section

namespace Papers.arxiv_2505_16457

open Cslib Cslib.PCP Cslib.Quantum Cslib.Probability Filter Finset

/-! ### Elementary real-analysis helpers -/

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hb
    have ha' := Real.sqrt_nonneg a
    have hb' := Real.sqrt_nonneg b
    nlinarith
  calc Real.sqrt (a + b)
      ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt a + Real.sqrt b :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))

private theorem neg_log_one_sub_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hprod : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hinv : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    exact hprod
  have hexp : (1 - t)⁻¹ ≤ Real.exp (2 * t) := hinv.trans (by
    linarith [Real.add_one_le_exp (2 * t)])
  have hlog := Real.log_le_log (inv_pos.mpr hpos) hexp
  rwa [Real.log_inv, Real.log_exp] at hlog

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem log_two_lt_three_quarters : Real.log 2 < (3 / 4 : ℝ) := by
  linarith [Real.log_two_lt_d9]

/-! ### Theorem 5 (`thm:dpt`): Entanglement-assisted direct product theorem -/

/-- **Theorem 5** (explicit constant form, `body.tex:98-102`):
for any two-prover game `G` with product question distribution `pX × pY`, answer alphabet size
`|A| * |B| ≥ 2`, and `ν = 1 - G.quantumValue`, any interactive entanglement-assisted quantum
protocol `P` for `G.pow n` communicating at most `c * n` qubits (`0 ≤ c < 1`) wins `G.pow n` with
probability at most
`(1 - ν / 2 + 2 * √c) ^ (ν ^ 2 * n / (128 * Real.log (|A| * |B|)))`. -/
theorem theorem_direct_product_explicit {X Y A B ιA ιB : Type*}
    [Finite X] [Finite Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [Nonempty ιA] [Nonempty ιB]
    (G : TwoProverGame X Y A B) (pX : PMF X) (pY : PMF Y)
    (hG : G.questions = pX.bind fun x => pY.map (x, ·))
    (hAB : 2 ≤ Fintype.card A * Fintype.card B)
    (n : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (_hc1 : c < 1)
    (P : QuantumProtocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (hcomm : (P.qubits : ℝ) ≤ c * (n : ℝ)) :
    let ν := 1 - G.quantumValue
    P.gameWinProb (G.pow n) ≤
      (1 - ν / 2 + 2 * Real.sqrt c) ^
        (ν ^ 2 * (n : ℝ) / (128 * Real.log ((Fintype.card A : ℝ) * Fintype.card B))) := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  intro ν
  set L : ℝ := Real.log ((Fintype.card A : ℝ) * Fintype.card B)
  set base : ℝ := 1 - ν / 2 + 2 * Real.sqrt c
  set E : ℝ := ν ^ 2 * (n : ℝ) / (128 * L)
  have hAB_real : (2 : ℝ) ≤ (Fintype.card A : ℝ) * Fintype.card B := by exact_mod_cast hAB
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hAB_real
  have hL_gt_half : (1 / 2 : ℝ) < L := half_lt_log_two.trans_le hL_ge
  have hL_pos : 0 < L := by linarith
  have hE_nn : 0 ≤ E := div_nonneg (mul_nonneg (sq_nonneg ν) (Nat.cast_nonneg n)) (by positivity)
  have hwin_le1 : P.gameWinProb (G.pow n) ≤ 1 := by
    rw [← winProbOn_univ P G]
    exact winProbOn_le_one P G Finset.univ
  have hν_nn : 0 ≤ ν := sub_nonneg.mpr G.quantumValue_le_one
  have hν_le1 : ν ≤ 1 := sub_le_self 1 G.quantumValue_nonneg
  by_cases hbase1 : 1 ≤ base
  · exact hwin_le1.trans (Real.one_le_rpow hbase1 hE_nn)
  push Not at hbase1
  by_cases hn0 : n = 0
  · subst hn0
    have hE0 : E = 0 := by simp [E]
    rw [hE0, Real.rpow_zero]
    exact hwin_le1
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hbase_ge_half : (1 / 2 : ℝ) ≤ base := by
    have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
    dsimp only [base]
    linarith
  have hbase_pos : 0 < base := by linarith
  have hneg_log_base : -Real.log base ≤ ν := by
    set t : ℝ := 1 - base
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 / 2 := by linarith
    have ht_eq : base = 1 - t := by ring
    have ht_le : 2 * t ≤ ν := by
      have hsc : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
      dsimp only [t, base]
      linarith
    rw [ht_eq]
    exact (neg_log_one_sub_le_two_mul ht0 ht1).trans ht_le
  set K_real : ℝ := ν ^ 2 * (n : ℝ) / (64 * L)
  have hK_nn : 0 ≤ K_real :=
    div_nonneg (mul_nonneg (sq_nonneg ν) (Nat.cast_nonneg n)) (by positivity)
  set k : ℕ := Nat.floor K_real
  by_cases hk0 : k = 0
  · -- Single coordinate step from `C = ∅` suffices whenever `K_real < 1`!
    have hK_lt1 : K_real < 1 := (Nat.floor_eq_zero.mp hk0)
    have hE_le1 : E ≤ 1 := by
      have hEK : E = K_real / 2 := by dsimp only [E, K_real]; ring
      linarith
    have hC0 : (∅ : Finset (Fin n)).card < n := by simpa using hn_pos
    have hp0 : 0 < winProbOn P G ∅ := by rw [winProbOn_empty]; norm_num
    obtain ⟨i₀, _, hi₀⟩ := protocol_cond_winProb_exists_coord G pX pY hG P ∅ hC0 hp0
    rw [winProbOn_empty, one_mul, Finset.card_empty, Nat.sub_zero] at hi₀
    have harg_le : 2 * (2 * Real.log (1 / 1) + (0 : ℕ) * L +
        2 * Real.log 2 * (P.qubits : ℝ)) / (n : ℝ) ≤ 4 * c := by
      have hlog1 : Real.log (1 / 1 : ℝ) = 0 := by simp
      have hlog2_lt1 : Real.log 2 < 1 := by linarith [log_two_lt_three_quarters]
      rw [hlog1, Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, div_le_iff₀ hnR_pos]
      have h1 : 4 * Real.log 2 * (P.qubits : ℝ) ≤ 4 * 1 * (c * (n : ℝ)) := by
        have hq_nn : (0 : ℝ) ≤ P.qubits := Nat.cast_nonneg _
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith only [hcomm, hlog2_lt1, hlog2_nn, hq_nn]
      linarith
    have hsqrt_le : Real.sqrt (2 * (2 * Real.log (1 / 1) + (0 : ℕ) * L +
        2 * Real.log 2 * (P.qubits : ℝ)) / (n : ℝ)) ≤ 2 * Real.sqrt c := by
      calc Real.sqrt (2 * (2 * Real.log (1 / 1) + (0 : ℕ) * L +
              2 * Real.log 2 * (P.qubits : ℝ)) / (n : ℝ))
          ≤ Real.sqrt (4 * c) := Real.sqrt_le_sqrt harg_le
        _ = Real.sqrt ((2 * Real.sqrt c) ^ 2) := by
            congr 1; rw [mul_pow, Real.sq_sqrt hc0]; ring
        _ = 2 * Real.sqrt c := Real.sqrt_sq (by positivity)
    have hstep_le : winProbOn P G {i₀} ≤ base := by
      have hGeq : G.quantumValue = 1 - ν := by dsimp only [ν]; ring
      have h1 : winProbOn P G {i₀} ≤ G.quantumValue + 2 * Real.sqrt c :=
        hi₀.trans (add_le_add_right hsqrt_le _)
      dsimp only [base]
      linarith
    have hbase_le : base ≤ base ^ E := by
      calc base = base ^ (1 : ℝ) := (Real.rpow_one base).symm
        _ ≤ base ^ E := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase1.le hE_le1
    calc P.gameWinProb (G.pow n)
        = winProbOn P G Finset.univ := (winProbOn_univ P G).symm
      _ ≤ winProbOn P G {i₀} := winProbOn_anti P G (Finset.subset_univ _)
      _ ≤ base := hstep_le
      _ ≤ base ^ E := hbase_le
  · -- Main inductive regime `1 ≤ k`: select up to `k` coordinates inductively.
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hk_le_K : (k : ℝ) ≤ K_real := Nat.floor_le hK_nn
    have hK_lt_succ : K_real < (k : ℝ) + 1 := Nat.lt_floor_add_one K_real
    have hE_le_k : E ≤ (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hEK : E = K_real / 2 := by dsimp only [E, K_real]; ring
      linarith
    have hk_le_quarter : (k : ℝ) ≤ (n : ℝ) / 4 := by
      have hν2_le1 : ν ^ 2 ≤ 1 := by nlinarith only [hν_nn, hν_le1]
      have h64L : (32 : ℝ) ≤ 64 * L := by linarith
      have hK_le : K_real ≤ (n : ℝ) / 32 := by
        dsimp only [K_real]
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 32)]
        nlinarith only [hν2_le1, h64L, hnR_pos]
      linarith
    have hind : ∀ r : ℕ, r ≤ k →
        ∃ C : Finset (Fin n), C.card ≤ r ∧
          (winProbOn P G C ≤ base ^ k ∨ winProbOn P G C ≤ base ^ r) := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨∅, by simp, Or.inr ?_⟩
        rw [winProbOn_empty, pow_zero]
      | succ r ih =>
        intro hrk
        obtain ⟨C, hC_card, hC_bound⟩ := ih (Nat.le_of_succ_le hrk)
        by_cases hdone : winProbOn P G C ≤ base ^ k
        · exact ⟨C, hC_card.trans (Nat.le_succ r), Or.inl hdone⟩
        · have hC_le_r : winProbOn P G C ≤ base ^ r := hC_bound.resolve_left hdone
          have hC_gt_k : base ^ k < winProbOn P G C := not_le.mp hdone
          have hpC : 0 < winProbOn P G C := (pow_pos hbase_pos k).trans hC_gt_k
          have hC_lt_k : C.card < k := lt_of_le_of_lt hC_card (Nat.lt_of_succ_le hrk)
          have hC_le_quarter : (C.card : ℝ) ≤ (n : ℝ) / 4 := by
            have h1 : (C.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hC_lt_k.le
            linarith
          have hC_lt_n : C.card < n := by
            have h1 : (C.card : ℝ) < (n : ℝ) := by linarith
            exact_mod_cast h1
          obtain ⟨i, hi_notMem, hi_bound⟩ :=
            protocol_cond_winProb_exists_coord G pX pY hG P C hC_lt_n hpC
          have hlog_pC : Real.log (1 / winProbOn P G C) ≤ (k : ℝ) * ν := by
            have h1 : 1 / winProbOn P G C ≤ (base ^ k)⁻¹ := by
              rw [one_div]
              exact inv_anti₀ (pow_pos hbase_pos k) hC_gt_k.le
            have h2 : Real.log (1 / winProbOn P G C) ≤ Real.log ((base ^ k)⁻¹) :=
              Real.log_le_log (one_div_pos.mpr hpC) h1
            rw [Real.log_inv, Real.log_pow] at h2
            have h3 : -((k : ℝ) * Real.log base) = (k : ℝ) * (-Real.log base) := by ring
            rw [h3] at h2
            exact h2.trans (mul_le_mul_of_nonneg_left hneg_log_base (Nat.cast_nonneg k))
          have hterm1 : 2 * Real.log (1 / winProbOn P G C) ≤ ν ^ 2 * (n : ℝ) / 16 := by
            have h1 : 2 * ((k : ℝ) * ν) ≤ 2 * (K_real * 1) := by
              have hkv : (k : ℝ) * ν ≤ K_real * 1 :=
                mul_le_mul hk_le_K hν_le1 hν_nn hK_nn
              linarith
            have h2 : 2 * K_real ≤ ν ^ 2 * (n : ℝ) / 16 := by
              dsimp only [K_real]
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
              nlinarith only [mul_nonneg (sq_nonneg ν) hnR_pos.le, hL_gt_half]
            linarith
          have hterm2 : (C.card : ℝ) * L ≤ ν ^ 2 * (n : ℝ) / 64 := by
            have h1 : (C.card : ℝ) * L ≤ K_real * L :=
              mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hC_lt_k.le).trans hk_le_K) hL_pos.le
            have h2 : K_real * L = ν ^ 2 * (n : ℝ) / 64 := by
              dsimp only [K_real]
              field_simp [hL_pos.ne']
            linarith
          have hterm3 : 2 * Real.log 2 * (P.qubits : ℝ) ≤ 2 * Real.log 2 * (c * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hcomm (by positivity)
          have hden_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ ((n - C.card : ℕ) : ℝ) := by
            rw [Nat.cast_sub hC_lt_n.le]
            linarith
          have hden_pos : (0 : ℝ) < ((n - C.card : ℕ) : ℝ) := by linarith
          have harg_le : 2 * (2 * Real.log (1 / winProbOn P G C) + (C.card : ℝ) * L +
              2 * Real.log 2 * (P.qubits : ℝ)) / ((n - C.card : ℕ) : ℝ) ≤
              (ν / 2) ^ 2 + (2 * Real.sqrt c) ^ 2 := by
            have hnum : 2 * (2 * Real.log (1 / winProbOn P G C) + (C.card : ℝ) * L +
                2 * Real.log 2 * (P.qubits : ℝ)) ≤
                ((5 / 32 : ℝ) * ν ^ 2 + 4 * Real.log 2 * c) * (n : ℝ) := by
              linarith
            have hdiv : 2 * (2 * Real.log (1 / winProbOn P G C) + (C.card : ℝ) * L +
                2 * Real.log 2 * (P.qubits : ℝ)) / ((n - C.card : ℕ) : ℝ) ≤
                ((5 / 32 : ℝ) * ν ^ 2 + 4 * Real.log 2 * c) * (n : ℝ) /
                  ((3 / 4 : ℝ) * (n : ℝ)) := by
              have hnum_nn : 0 ≤ ((5 / 32 : ℝ) * ν ^ 2 + 4 * Real.log 2 * c) * (n : ℝ) := by
                have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
                positivity
              exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans
                (div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge)
            have hsimp : ((5 / 32 : ℝ) * ν ^ 2 + 4 * Real.log 2 * c) * (n : ℝ) /
                ((3 / 4 : ℝ) * (n : ℝ)) = (5 / 24 : ℝ) * ν ^ 2 + (16 * Real.log 2 / 3) * c := by
              field_simp [hnR_pos.ne']
              ring
            rw [hsimp] at hdiv
            have hlog_c : (16 * Real.log 2 / 3) * c ≤ 4 * c := by
              have h1 : 16 * Real.log 2 / 3 ≤ 4 := by linarith [log_two_lt_three_quarters]
              exact mul_le_mul_of_nonneg_right h1 hc0
            have hsq_c : (2 * Real.sqrt c) ^ 2 = 4 * c := by
              rw [mul_pow, Real.sq_sqrt hc0]; ring
            have hν_sq : (5 / 24 : ℝ) * ν ^ 2 ≤ (ν / 2) ^ 2 := by
              nlinarith only [sq_nonneg ν]
            linarith only [hdiv, hlog_c, hsq_c, hν_sq]
          have hsqrt_le : Real.sqrt (2 * (2 * Real.log (1 / winProbOn P G C) + (C.card : ℝ) * L +
              2 * Real.log 2 * (P.qubits : ℝ)) / ((n - C.card : ℕ) : ℝ)) ≤
              ν / 2 + 2 * Real.sqrt c := by
            calc Real.sqrt _
                ≤ Real.sqrt ((ν / 2) ^ 2 + (2 * Real.sqrt c) ^ 2) := Real.sqrt_le_sqrt harg_le
              _ ≤ Real.sqrt ((ν / 2) ^ 2) + Real.sqrt ((2 * Real.sqrt c) ^ 2) :=
                  sqrt_add_le_sqrt_add_sqrt (sq_nonneg _) (sq_nonneg _)
              _ = ν / 2 + 2 * Real.sqrt c := by
                  rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by positivity)]
          have hfactor_le : G.quantumValue +
              Real.sqrt (2 * (2 * Real.log (1 / winProbOn P G C) + (C.card : ℝ) * L +
                2 * Real.log 2 * (P.qubits : ℝ)) / ((n - C.card : ℕ) : ℝ)) ≤ base := by
            calc G.quantumValue +
                  Real.sqrt (2 * (2 * Real.log (1 / winProbOn P G C) + (C.card : ℝ) * L +
                    2 * Real.log 2 * (P.qubits : ℝ)) / ((n - C.card : ℕ) : ℝ))
                ≤ G.quantumValue + (ν / 2 + 2 * Real.sqrt c) := add_le_add_right hsqrt_le _
              _ = base := by dsimp only [base, ν]; ring
          refine ⟨insert i C, ?_, Or.inr ?_⟩
          · rw [Finset.card_insert_of_notMem hi_notMem]
            exact Nat.succ_le_succ hC_card
          · calc winProbOn P G (insert i C)
                ≤ winProbOn P G C * base :=
                  hi_bound.trans (mul_le_mul_of_nonneg_left hfactor_le hpC.le)
              _ ≤ base ^ r * base := mul_le_mul_of_nonneg_right hC_le_r hbase_pos.le
              _ = base ^ (r + 1) := (pow_succ base r).symm
    obtain ⟨C, _, hC_or⟩ := hind k le_rfl
    have hC_le : winProbOn P G C ≤ base ^ k := hC_or.elim id id
    have hpow_le : base ^ k ≤ base ^ E := by
      rw [← Real.rpow_natCast base k]
      exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase1.le hE_le_k
    calc P.gameWinProb (G.pow n)
        = winProbOn P G Finset.univ := (winProbOn_univ P G).symm
      _ ≤ winProbOn P G C := winProbOn_anti P G (Finset.subset_univ C)
      _ ≤ base ^ k := hC_le
      _ ≤ base ^ E := hpow_le

/-- **Theorem 5** (`body.tex:98-102`):
there exists a universal constant `α > 0` such that for any product-distribution two-prover game
`G` with `|A| * |B| ≥ 2` and `ν = 1 - G.quantumValue`, any `n : ℕ`, any `c ∈ [0, 1)`, and any
interactive entanglement-assisted quantum protocol `P` for `G.pow n` with at most `c * n` qubits
of communication, the winning probability is at most
`(1 - ν / 2 + 2 * √c) ^ (α * ν ^ 2 * n / log₂(|A| * |B|))`. -/
theorem theorem_direct_product :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B ιA ιB : Type*}
        [Finite X] [Finite Y] [Fintype A] [Fintype B]
        [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
        [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [Nonempty ιA] [Nonempty ιB]
        (G : TwoProverGame X Y A B) (pX : PMF X) (pY : PMF Y),
        G.questions = (pX.bind fun x => pY.map (x, ·)) →
        2 ≤ Fintype.card A * Fintype.card B →
        ∀ (n : ℕ) {c : ℝ}, 0 ≤ c → c < 1 →
        ∀ (P : QuantumProtocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB),
          (P.qubits : ℝ) ≤ c * (n : ℝ) →
          let ν := 1 - G.quantumValue
          P.gameWinProb (G.pow n) ≤
            (1 - ν / 2 + 2 * Real.sqrt c) ^
              (α * ν ^ 2 * (n : ℝ) / Real.logb 2 ((Fintype.card A : ℝ) * Fintype.card B)) := by
  refine ⟨1 / (128 * Real.log 2), by positivity, ?_⟩
  intro X Y A B ιA ιB _ _ _ _ _ _ _ _ _ _ _ _ _ _ G pX pY hG hAB n c hc0 hc1 P hcomm ν
  have hmain := theorem_direct_product_explicit G pX pY hG hAB n hc0 hc1 P hcomm
  dsimp only at hmain
  refine hmain.trans_eq ?_
  congr 1
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  dsimp only [ν]
  rw [Real.logb]
  field_simp [hlog2]

/-! ### Theorem 3 (`thm:chsh`): `0` vs. `Ω(n)` separation between non-signaling and `Q^*` -/

/-- The CHSH question distribution is the uniform product distribution on `Bool × Bool`. -/
private theorem chsh_questions_prod :
    TwoProverGame.chsh.questions =
      (Probability.PMF.uniformOfFintype Bool).bind fun x =>
        (Probability.PMF.uniformOfFintype Bool).map (x, ·) := by
  ext ⟨x, y⟩
  rw [Probability.PMF.bind_map_prodMk_apply]
  have h1 : (TwoProverGame.chsh.questions (x, y)).toReal = 1 / 4 :=
    TwoProverGame.chsh_questions_apply x y
  have h2 : ((Probability.PMF.uniformOfFintype Bool x) *
      (Probability.PMF.uniformOfFintype Bool y)).toReal = 1 / 4 := by
    simp only [Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hne1 : TwoProverGame.chsh.questions (x, y) ≠ ⊤ := PMF.apply_ne_top _ _
  have hne2 : Probability.PMF.uniformOfFintype Bool x *
      Probability.PMF.uniformOfFintype Bool y ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  exact (ENNReal.toReal_eq_toReal_iff' hne1 hne2).mp (h1.trans h2.symm)

/-- Any `QuantumProtocol` has nonempty local workspaces (since `‖P.initState‖ = 1`). -/
private theorem nonempty_workspaces_of_quantumProtocol {X Y A B ιA ιB : Type*}
    [Fintype A] [Fintype B] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) : Nonempty ιA ∧ Nonempty ιB := by
  have hne : Nonempty (ιA × ιB) := by
    by_contra h
    have hem : IsEmpty (ιA × ιB) := not_nonempty_iff.mp h
    have h0 : P.initState = 0 := Subsingleton.elim _ _
    have hnorm := P.norm_initState
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨⟨a, b⟩⟩ := hne
  exact ⟨⟨a⟩, ⟨b⟩⟩

/-- **Theorem 3** (`main.tex:150-152`, `body.tex:217-221`):
for the `n`-fold parallel repetition `CHSH^{\otimes n}` of the CHSH game:
1. `Q^{NS}(CHSH^{\otimes n}) = 0` with zero error for every `n`;
2. `Q^*_ε(CHSH^{\otimes n}) ≤ n` for every `n` and `0 ≤ ε`;
3. `Q^*_ε(CHSH^{\otimes n}) = Ω(n)` for every bounded error `ε < 1`. -/
theorem theorem_chsh {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (∀ n : ℕ, HasZeroNonSignalingComplexity 0 (TwoProverGame.chsh.pow n).accepts) ∧
    (∀ n : ℕ, entangledComplexity ε (TwoProverGame.chsh.pow n).accepts ≤ n) ∧
    (∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n : ℕ in atTop,
      (Nat.floor (c' * n) : ℕ∞) ≤ entangledComplexity ε (TwoProverGame.chsh.pow n).accepts) := by
  refine ⟨hasZeroNonSignalingComplexity_chshPow, fun n => entangledComplexity_chshPow_le n hε0, ?_⟩
  set ν : ℝ := 1 - TwoProverGame.chsh.quantumValue
  have hν_eq : ν = (2 - Real.sqrt 2) / 4 := by
    dsimp only [ν]
    rw [quantumValue_chsh_eq]
    ring
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hν_pos : 0 < ν := by rw [hν_eq]; linarith
  have hν_lt1 : ν < 1 := by
    rw [hν_eq]
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  set c' : ℝ := (ν / 8) ^ 2
  have hc'_pos : 0 < c' := sq_pos_of_pos (by linarith)
  have hc'_lt1 : c' < 1 := by
    dsimp only [c']
    nlinarith
  set base : ℝ := 1 - ν / 2 + 2 * Real.sqrt c'
  have hbase_eq : base = 1 - ν / 4 := by
    dsimp only [base, c']
    rw [Real.sqrt_sq (by linarith)]
    ring
  have hbase_pos : 0 < base := by rw [hbase_eq]; linarith
  have hbase_lt1 : base < 1 := by rw [hbase_eq]; linarith
  set L : ℝ := Real.log ((Fintype.card Bool : ℝ) * Fintype.card Bool)
  have hL_pos : 0 < L := by
    dsimp only [L]
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    exact Real.log_pos (by norm_num)
  set r : ℝ := ν ^ 2 / (128 * L)
  have hr_pos : 0 < r := div_pos (sq_pos_of_pos hν_pos) (by positivity)
  set ρ : ℝ := base ^ r
  have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg hbase_pos.le r
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hbase_pos.le hbase_lt1 hr_pos
  have htend : Tendsto (fun n : ℕ => ρ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1
  have hev : ∀ᶠ n : ℕ in atTop, ρ ^ n < 1 - ε :=
    htend.eventually (gt_mem_nhds (by linarith))
  refine ⟨c', hc'_pos, hev.mono fun n hn => ?_⟩
  rw [le_entangledComplexity_iff]
  intro dA dB P hsol
  by_contra hlt
  push Not at hlt
  have hq_lt : P.qubits < Nat.floor (c' * (n : ℝ)) := by exact_mod_cast hlt
  have hcomm : (P.qubits : ℝ) ≤ c' * (n : ℝ) := by
    have h1 : (P.qubits : ℝ) ≤ (Nat.floor (c' * (n : ℝ)) : ℝ) := by exact_mod_cast hq_lt.le
    exact h1.trans (Nat.floor_le (by positivity))
  obtain ⟨hA_ne, hB_ne⟩ := nonempty_workspaces_of_quantumProtocol P
  have hAB : 2 ≤ Fintype.card Bool * Fintype.card Bool := by decide
  have hdp := theorem_direct_product_explicit TwoProverGame.chsh
    (Probability.PMF.uniformOfFintype Bool) (Probability.PMF.uniformOfFintype Bool)
    chsh_questions_prod hAB n hc'_pos.le hc'_lt1 P hcomm
  dsimp only at hdp
  have hwin_ge : 1 - ε ≤ P.gameWinProb (TwoProverGame.chsh.pow n) :=
    P.one_sub_le_gameWinProb_of_solves hsol
  have hrpow_eq : base ^ (ν ^ 2 * (n : ℝ) / (128 * L)) = ρ ^ n := by
    have hexp : ν ^ 2 * (n : ℝ) / (128 * L) = r * (n : ℝ) := by dsimp only [r]; ring
    rw [hexp, Real.rpow_mul hbase_pos.le, Real.rpow_natCast]
  change P.gameWinProb (TwoProverGame.chsh.pow n) ≤ base ^ (ν ^ 2 * (n : ℝ) / (128 * L)) at hdp
  rw [hrpow_eq] at hdp
  linarith

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate witness for Definition 1 (`NonLocalDeutschJozsa`): on `m = 1` (`2^1 = 2` bits),
`x ≠ y` with Hamming distance `1 = 2^1 / 2` satisfies the promise and admits valid outputs
`a ≠ b`, while identical inputs admit `a = b`. -/
theorem nonvacuity_nonLocalDeutschJozsa :
    ∃ (x y : BitString (2 ^ 1)) (a b : BitString 1),
      x ≠ y ∧ NonLocalDeutschJozsaPromise 1 x y ∧ NonLocalDeutschJozsa 1 x y a b := by
  refine ⟨fun i => i.1 == 0, fun _ => false, fun _ => false, fun _ => true, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  · right
    decide
  · refine ⟨fun h => ?_, fun _ => ?_⟩
    · exfalso
      have := congrFun h ⟨0, by omega⟩
      simp at this
    · intro h
      have := congrFun h ⟨0, by omega⟩
      simp at this

/-- Non-degenerate witness for Definition 2 (`NonLocalHiddenMatching`): on `m = 1` (`2^1 = 2`
vertices), the unique perfect matching `{{0, 1}}` and a non-constant input `x` admit a valid
output `(i, j, l)` paired with `k`. -/
theorem nonvacuity_nonLocalHiddenMatching :
    ∃ (x : BitString 1 → Bool) (M : PerfectMatching 1) (k : BitString 1)
      (bobOut : (BitString 1 × BitString 1) × BitString 1),
      x (fun _ => false) ≠ x (fun _ => true) ∧ NonLocalHiddenMatching 1 x M k bobOut := by
  let v0 : BitString 1 := fun _ => false
  let v1 : BitString 1 := fun _ => true
  let M : PerfectMatching 1 :=
    { edges := {s(v0, v1)}
      loopless := by
        intro e he
        rw [Finset.mem_singleton] at he
        subst he
        intro h
        have hv : v0 = v1 := by simpa using h
        have := congrFun hv ⟨0, by omega⟩
        simp [v0, v1] at this
      covers_unique := by
        intro v
        refine ⟨s(v0, v1), ⟨Finset.mem_singleton_self _, ?_⟩, fun e he => ?_⟩
        · have hv : v = v0 ∨ v = v1 := by
            cases h0 : v ⟨0, by omega⟩
            · left; funext i; fin_cases i; exact h0
            · right; funext i; fin_cases i; exact h0
          rcases hv with rfl | rfl <;> simp
        · exact Finset.mem_singleton.mp he.1 }
  refine ⟨fun u => u ⟨0, by omega⟩, M, v0, ((v0, v1), v1), by simp, ?_⟩
  refine ⟨Finset.mem_singleton_self _, ?_⟩
  decide

/-- Non-degenerate witness for Theorem 2 (`theorem_function_promise`): the non-constant partial
function `F x y := x` on the equality promise `S x y := (x = y)` over `Bool` satisfies the
hypotheses of `theorem_function_promise` (at `ε = 1 / 4 < 1 / 2`) with `Q^*_ε = 0`. -/
theorem nonvacuity_theorem_function_promise :
    ∃ (S : Bool → Bool → Prop) (F : Bool → Bool → Bool),
      (∃ x₁ y₁ x₂ y₂, S x₁ y₁ ∧ S x₂ y₂ ∧ F x₁ y₁ ≠ F x₂ y₂) ∧
      entangledComplexity (1 / 4) (promiseFuncRel S F) = 0 ∧
      quantumComplexity 0 (promiseFuncRel S F) = 0 := by
  let S : Bool → Bool → Prop := fun x y => x = y
  let F : Bool → Bool → Bool := fun x _ => x
  have hQ : entangledComplexity (1 / 4) (promiseFuncRel S F) = 0 := by
    refine le_antisymm ?_ bot_le
    let P : QuantumProtocol Bool Bool Bool Bool (Fin 1) (Fin 1) :=
      QuantumProtocol.ofQuantumStrategy (QuantumStrategy.ofDeterministic id id)
    have hsol : P.Solves (1 / 4) (promiseFuncRel S F) := by
      intro x y
      rw [P.errorProb_eq_zero_of_answers_pure
        (by rw [QuantumProtocol.answers_ofQuantumStrategy,
          QuantumStrategy.answers_ofDeterministic]; rfl)
        (fun hxy => ⟨rfl, hxy.symm⟩)]
      norm_num
    simpa [P, QuantumProtocol.qubits_ofQuantumStrategy] using entangledComplexity_le P hsol
  exact ⟨S, F, ⟨false, false, true, true, rfl, rfl, Bool.false_ne_true⟩, hQ,
    theorem_function_promise S F (by norm_num) hQ⟩

/-- Non-degenerate witness instantiating Theorem 5 (`theorem_direct_product_explicit`) on the
CHSH game (`n = 2`, `c = 1 / 4`) with an interactive protocol. -/
theorem nonvacuity_theorem_direct_product :
    ∃ (P : QuantumProtocol (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2 → Bool)
        (Fin 1) (Fin 1)),
      (P.qubits : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ∧
      P.gameWinProb (TwoProverGame.chsh.pow 2) ≤
        (1 - (1 - TwoProverGame.chsh.quantumValue) / 2 + 2 * Real.sqrt (1 / 4)) ^
          ((1 - TwoProverGame.chsh.quantumValue) ^ 2 * (2 : ℝ) /
            (128 * Real.log ((Fintype.card Bool : ℝ) * Fintype.card Bool))) := by
  let P : QuantumProtocol (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2 → Bool) (Fin 2 → Bool)
      (Fin 1) (Fin 1) :=
    QuantumProtocol.ofQuantumStrategy (QuantumStrategy.ofDeterministic (fun _ _ => false)
      (fun _ _ => false))
  have hcomm : (P.qubits : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) := by
    simp [P, QuantumProtocol.qubits_ofQuantumStrategy]
  exact ⟨P, hcomm, theorem_direct_product_explicit TwoProverGame.chsh
    (Probability.PMF.uniformOfFintype Bool) (Probability.PMF.uniformOfFintype Bool)
    chsh_questions_prod (by decide) 2 (by norm_num) (by norm_num) P hcomm⟩

end Papers.arxiv_2505_16457
