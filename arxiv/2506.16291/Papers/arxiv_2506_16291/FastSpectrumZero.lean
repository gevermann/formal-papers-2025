module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16291.Cylinders
public import Papers.arxiv_2506_16291.Defs

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Fast Lyapunov Spectrum at Zero Exponent (Section 3.1)

Formalization of Section 3.1 of Fang–Moreira–Wang–Zhang (`arXiv:2506.16291v1`):

* Dyadic shell combinatorial Lebesgue measure estimate (Equation (29)).
* Borel–Cantelli proof of Lemma 3.1 (both on the invariant repeller `Λ` and, under
  `IsFullInterval`, Lebesgue almost everywhere on `I^*`).
* Case `α = 0` of Theorems A and B under `IsFullInterval`.

## Main declarations

* `MarkovRenyiMap.volume_codingProd_Ioc_le`: dyadic shell measure estimate (Equation (29)).
* `MarkovRenyiMap.volume_limsup_logCodingSum_div_top_eq_zero`,
  `MarkovRenyiMap.volume_lambdaInfty_eq_zero`,
  `MarkovRenyiMap.volume_repeller_sdiff_fastLyapunovLevelSet_zero`,
  `MarkovRenyiMap.ae_domain_limsup_logCodingSum_div_lt_top`: Lemma 3.1.
* `MarkovRenyiMap.volume_fastLyapunovLevelSet_zero`,
  `MarkovRenyiMap.volume_fastLyapunovLevelSet_zero_eq_one`,
  `MarkovRenyiMap.fastLyapunovSpectrum_zero`: Theorem A(i).
* `MarkovRenyiMap.volume_upperFastLyapunovLevelSet_zero`,
  `MarkovRenyiMap.volume_lowerFastLyapunovLevelSet_zero`,
  `MarkovRenyiMap.upperFastLyapunovSpectrum_zero`,
  `MarkovRenyiMap.lowerFastLyapunovSpectrum_zero`: Theorem B(i).

## Source correspondence

* Section 3.1 (`MR_FMWZ.tex`, L839–914), Equation (29) and Lemma 3.1:
  `MarkovRenyiMap.volume_codingProd_Ioc_le`,
  `MarkovRenyiMap.volume_limsup_logCodingSum_div_top_eq_zero`,
  `MarkovRenyiMap.ae_domain_limsup_logCodingSum_div_lt_top`.
* Theorem A(i) (L278) and Theorem B(i) (L315, L1308):
  `MarkovRenyiMap.volume_fastLyapunovLevelSet_zero`, `MarkovRenyiMap.fastLyapunovSpectrum_zero`,
  `MarkovRenyiMap.volume_upperFastLyapunovLevelSet_zero`,
  `MarkovRenyiMap.volume_lowerFastLyapunovLevelSet_zero`,
  `MarkovRenyiMap.upperFastLyapunovSpectrum_zero`,
  `MarkovRenyiMap.lowerFastLyapunovSpectrum_zero`.

## Formalization notes

Lemma 3.1 and the `α = 0` clauses of Theorems A and B require `IsFullInterval`
(`(0, 1) ⊆ I^*`, equivalently `∑' n, |I_n| = 1`); see `Papers/arxiv_2506_16291/README.md` and
`tenthMap_refutes_case0` in `Examples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Section 3.1: Case `α = 0` — Lemma 3.1 and Theorems A(i), B(i) -/

private def natSumLeFinset (n M : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (M + 1)).filter
    (fun τ : Fin n → ℕ ↦ ∑ j : Fin n, τ j ≤ M)

private lemma card_natSumLeFinset_le (n M : ℕ) :
    (natSumLeFinset n M).card ≤ Nat.choose (M + n) n := by
  classical
  have hmain : ∀ s n M : ℕ, n + M = s → (natSumLeFinset n M).card ≤ Nat.choose (M + n) n := by
    intro s; induction s with
    | zero =>
      intro n M hs; obtain ⟨rfl, rfl⟩ : n = 0 ∧ M = 0 := ⟨by omega, by omega⟩
      exact (Finset.card_le_univ _).trans (by simp)
    | succ s ih =>
      intro n M hs
      cases n with
      | zero => exact (Finset.card_le_univ _).trans (by simp)
      | succ n =>
        cases M with
        | zero =>
          refine (Finset.card_le_card (t := {0}) fun τ hτ ↦ ?_).trans (by simp)
          rw [Finset.mem_singleton]; funext j
          have hsum := Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hτ).2
          exact Nat.eq_zero_of_le_zero
            (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
        | succ M =>
          set S := natSumLeFinset (n + 1) (M + 1)
          set A := S.filter (fun τ ↦ τ (Fin.last n) = 0)
          set B := S.filter (fun τ ↦ τ (Fin.last n) ≠ 0)
          have hA : A.card ≤ (natSumLeFinset n (M + 1)).card :=
            Finset.card_le_card_of_injOn Fin.init (fun τ hτ ↦ by
              have hS := (Finset.mem_filter.mp hτ).1
              have hsum := (Finset.mem_filter.mp hS).2
              rw [Fin.sum_univ_castSucc, (Finset.mem_filter.mp hτ).2, add_zero] at hsum
              exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
                Fintype.mem_piFinset.mp (Finset.mem_filter.mp hS).1 i.castSucc, hsum⟩)
              (fun _ h₁ _ h₂ h ↦ funext fun j ↦ Fin.lastCases
                ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
                (fun i ↦ congrFun h i) j)
          let dec : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) :=
            fun τ ↦ Function.update τ (Fin.last n) (τ (Fin.last n) - 1)
          have hB : B.card ≤ (natSumLeFinset (n + 1) M).card :=
            Finset.card_le_card_of_injOn dec (fun τ hτ ↦ by
              have hne : τ (Fin.last n) ≠ 0 := (Finset.mem_filter.mp hτ).2
              have hsum : ∑ j : Fin (n + 1), dec τ j ≤ M := by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
                rw [Fin.sum_univ_castSucc] at h1 ⊢
                simp only [dec, Function.update_of_ne (Fin.castSucc_ne_last _),
                  Function.update_self]; omega
              exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
                Finset.mem_range.mpr (Nat.lt_succ_of_le
                  ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
                    hsum)), hsum⟩)
              (fun τ₁ h₁ τ₂ h₂ h ↦ funext fun j ↦ Fin.lastCases (by
                have hl := congrFun h (Fin.last n); simp only [dec, Function.update_self] at hl
                have hne₁ := (Finset.mem_filter.mp h₁).2; have hne₂ := (Finset.mem_filter.mp h₂).2
                omega) (fun i ↦ by
                simpa only [dec, Function.update_of_ne (Fin.castSucc_ne_last i)] using
                  congrFun h i.castSucc) j)
          have hAB : S.card ≤ A.card + B.card := (Finset.card_le_card fun τ hτ ↦ by
            by_cases h0 : τ (Fin.last n) = 0
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hτ, h0⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hτ, h0⟩)).trans
            (Finset.card_union_le A B)
          have h1 := hA.trans (ih n (M + 1) (by omega))
          have h2 := hB.trans (ih (n + 1) M (by omega))
          have hch : Nat.choose (M + 1 + n) n + Nat.choose (M + (n + 1)) (n + 1) =
              Nat.choose (M + 1 + (n + 1)) (n + 1) := by
            rw [show M + 1 + n = M + n + 1 by omega, show M + (n + 1) = M + n + 1 by omega,
              show M + 1 + (n + 1) = M + n + 1 + 1 by omega]
            exact (Nat.choose_succ_succ (M + n + 1) n).symm
          omega
  exact hmain (n + M) n M rfl

private lemma card_pnat_prod_le_two_pow (n M : ℕ) :
    ((Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 : ℕ+) ⟨2 ^ M, by positivity⟩).filter
      (fun w : Fin n → ℕ+ ↦ ∏ j : Fin n, (w j : ℕ) ≤ 2 ^ M)).card ≤
      2 ^ M * Nat.choose (M + n) n := by
  classical
  set S := (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 : ℕ+) ⟨2 ^ M, by positivity⟩).filter
    (fun w : Fin n → ℕ+ ↦ ∏ j : Fin n, (w j : ℕ) ≤ 2 ^ M)
  set T := natSumLeFinset n M
  let logMap : (Fin n → ℕ+) → (Fin n → ℕ) := fun w j ↦ Nat.log 2 (w j : ℕ)
  have hmaps : ∀ w ∈ S, logMap w ∈ T := fun w hw ↦ by
    have hpow : 2 ^ (∑ j : Fin n, logMap w j) ≤ 2 ^ M := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact (Finset.prod_le_prod fun j _ ↦ Nat.pow_log_le_self 2 (w j).ne_zero).trans
        (Finset.mem_filter.mp hw).2
    have hsum : ∑ j : Fin n, logMap w j ≤ M :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum)), hsum⟩
  have hfiber : ∀ τ ∈ T, (S.filter (fun w ↦ logMap w = τ)).card ≤ 2 ^ M := fun τ hτ ↦ by
    let f : (Fin n → ℕ+) → (∀ j : Fin n, Fin (2 ^ τ j)) := fun w j ↦
      if h : (w j : ℕ) - 2 ^ τ j < 2 ^ τ j then ⟨(w j : ℕ) - 2 ^ τ j, h⟩ else ⟨0, by positivity⟩
    have hinj : Set.InjOn f (S.filter (fun w ↦ logMap w = τ) : Set (Fin n → ℕ+)) :=
      fun w₁ hw₁ w₂ hw₂ heq ↦ funext fun j ↦ by
        have hlt₁ : (w₁ j : ℕ) < 2 ^ (τ j + 1) :=
          congrFun (Finset.mem_filter.mp hw₁).2 j ▸ Nat.lt_pow_succ_log_self (by norm_num) _
        have hge₁ : 2 ^ τ j ≤ (w₁ j : ℕ) :=
          congrFun (Finset.mem_filter.mp hw₁).2 j ▸ Nat.pow_log_le_self 2 (w₁ j).ne_zero
        have hlt₂ : (w₂ j : ℕ) < 2 ^ (τ j + 1) :=
          congrFun (Finset.mem_filter.mp hw₂).2 j ▸ Nat.lt_pow_succ_log_self (by norm_num) _
        have hge₂ : 2 ^ τ j ≤ (w₂ j : ℕ) :=
          congrFun (Finset.mem_filter.mp hw₂).2 j ▸ Nat.pow_log_le_self 2 (w₂ j).ne_zero
        have hs₁ : (w₁ j : ℕ) - 2 ^ τ j < 2 ^ τ j := by rw [pow_succ] at hlt₁; omega
        have hs₂ : (w₂ j : ℕ) - 2 ^ τ j < 2 ^ τ j := by rw [pow_succ] at hlt₂; omega
        have hj := congrArg Fin.val (congrFun heq j)
        simp only [f, hs₁, hs₂, ↓reduceDIte] at hj; exact PNat.eq (by omega)
    calc (S.filter (fun w ↦ logMap w = τ)).card
      _ ≤ (Finset.univ : Finset (∀ j : Fin n, Fin (2 ^ τ j))).card :=
          Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = 2 ^ (∑ j : Fin n, τ j) := by simp [Fintype.card_pi, Finset.prod_pow_eq_pow_sum]
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (Finset.mem_filter.mp hτ).2
  calc S.card
    _ = ∑ τ ∈ T, (S.filter (fun w ↦ logMap w = τ)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hw ↦ ⟨logMap w, hmaps w hw, hw, rfl⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩
        · intro τ₁ _ τ₂ _ hne
          change Disjoint (S.filter (fun w ↦ logMap w = τ₁)) (S.filter (fun w ↦ logMap w = τ₂))
          rw [Finset.disjoint_left]; intro w h₁ h₂
          exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    _ ≤ T.card * 2 ^ M :=
        (Finset.sum_le_sum hfiber).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    _ ≤ 2 ^ M * Nat.choose (M + n) n :=
        (mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (card_natSumLeFinset_le n M))

private lemma choose_mul_le_exp_pow (k n : ℕ) :
    (Nat.choose ((k + 2) * n) n : ℝ) ≤ (Real.exp 1 * ((k : ℝ) + 2)) ^ n := by
  have h1 : (Nat.choose ((k + 2) * n) n : ℝ) ≤
      ((k : ℝ) + 2) ^ n * ((n : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
    convert Nat.choose_le_pow_div (α := ℝ) n ((k + 2) * n) using 1
    push_cast; rw [mul_pow, mul_div_assoc]
  have h2 : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  exact h1.trans (by
    rw [mul_pow, mul_comm (Real.exp 1 ^ n)]
    exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2) n))

namespace MarkovRenyiMap

variable (M : MarkovRenyiMap)

/-- Combinatorial Lebesgue measure estimate (`MR_FMWZ.tex`, Equation (29)): for all `k : ℕ`
and `n ≥ 1`, the dyadic shell `{x ∈ Λ : 2^{kn} < Π_n(x) ≤ 2^{(k+1)n}}` has Lebesgue measure at
most `(2 e C (k + 2) / 2^{k(γ - 1)})^n`. -/
theorem volume_codingProd_Ioc_le (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    volume {x ∈ M.repeller | (2 : ℕ) ^ (k * n) < M.codingProd x n ∧
        M.codingProd x n ≤ 2 ^ ((k + 1) * n)} ≤
      ENNReal.ofReal ((2 * Real.exp 1 * M.C * ((k : ℝ) + 2) /
        (2 : ℝ) ^ ((k : ℝ) * (M.γ - 1))) ^ n) := by
  classical
  set S := (Fintype.piFinset fun _ : Fin n ↦
    Finset.Icc (1 : ℕ+) ⟨2 ^ ((k + 1) * n), by positivity⟩).filter
    (fun w : Fin n → ℕ+ ↦ ∏ j : Fin n, (w j : ℕ) ≤ 2 ^ ((k + 1) * n))
  set B := S.filter (fun w : Fin n → ℕ+ ↦ 2 ^ (k * n) < ∏ j : Fin n, (w j : ℕ))
  have hsub : {x ∈ M.repeller | (2 : ℕ) ^ (k * n) < M.codingProd x n ∧
      M.codingProd x n ≤ 2 ^ ((k + 1) * n)} ⊆ ⋃ w ∈ B, M.cylinder w := fun x ⟨hx, hlo, hhi⟩ ↦ by
    let w : Fin n → ℕ+ := fun j ↦ M.coding x j.1
    have hprod : ∏ j : Fin n, (w j : ℕ) = M.codingProd x n :=
      Fin.prod_univ_eq_prod_range (fun j ↦ (M.coding x j : ℕ)) n
    refine mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨one_le, ?_⟩, hprod ▸ hhi⟩,
      hprod ▸ hlo⟩, M.mem_cylinder_coding hx n⟩
    change (w j : ℕ) ≤ 2 ^ ((k + 1) * n)
    exact (Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ (w i).pos)
      (Finset.dvd_prod_of_mem (fun i : Fin n ↦ (w i : ℕ)) (Finset.mem_univ j))).trans (hprod ▸ hhi)
  have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
  have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
  have hvol_w : ∀ w ∈ B,
      volume (M.cylinder w) ≤ ENNReal.ofReal ((M.C / (2 : ℝ) ^ ((k : ℝ) * M.γ)) ^ n) := by
    intro w hw
    have hgt_r : (2 : ℝ) ^ (k * n) ≤ ∏ j : Fin n, ((w j : ℕ) : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast (Finset.mem_filter.mp hw).2.le
    rw [M.volume_cylinder_eq hn w]
    refine ENNReal.ofReal_le_ofReal ((M.cylinder_diam_bounds hn w).2.trans ?_)
    calc M.C ^ n / (∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ M.γ
      _ ≤ M.C ^ n / ((2 : ℝ) ^ (k * n)) ^ M.γ :=
          div_le_div_of_nonneg_left (pow_nonneg hC_pos.le n) (by positivity)
            (Real.rpow_le_rpow (by positivity) hgt_r hγ_pos.le)
      _ = (M.C / (2 : ℝ) ^ ((k : ℝ) * M.γ)) ^ n := by
          rw [div_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) * M.γ)), ← Real.rpow_mul (by norm_num)]
          congr 2; push_cast; ring
  have hcard_le : (B.card : ℝ) ≤ (2 * Real.exp 1 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) ^ n := by
    have hS : S.card ≤ 2 ^ ((k + 1) * n) * Nat.choose ((k + 2) * n) n := by
      simpa only [show (k + 1) * n + n = (k + 2) * n by ring] using
        card_pnat_prod_le_two_pow n ((k + 1) * n)
    have hcast : (B.card : ℝ) ≤ (2 : ℝ) ^ ((k + 1) * n) * (Nat.choose ((k + 2) * n) n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hS
    have h2pow : (2 : ℝ) ^ ((k + 1) * n) = (2 * (2 : ℝ) ^ k) ^ n := by
      rw [mul_pow, ← pow_mul, ← pow_add, show n + k * n = (k + 1) * n by ring]
    exact (h2pow ▸ hcast.trans (mul_le_mul_of_nonneg_left (choose_mul_le_exp_pow k n)
      (by positivity))).trans_eq (by rw [← mul_pow]; congr 1; ring)
  have hprod_eq : (2 * Real.exp 1 * ((k : ℝ) + 2) * (2 : ℝ) ^ k) ^ n *
      (M.C / (2 : ℝ) ^ ((k : ℝ) * M.γ)) ^ n =
      (2 * Real.exp 1 * M.C * ((k : ℝ) + 2) / (2 : ℝ) ^ ((k : ℝ) * (M.γ - 1))) ^ n := by
    rw [← mul_pow]; congr 1
    rw [show (2 : ℝ) ^ ((k : ℝ) * M.γ) = (2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) * (M.γ - 1)) by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num)]; congr 1; ring]
    field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0),
      (by positivity : (2 : ℝ) ^ ((k : ℝ) * (M.γ - 1)) ≠ 0)]
  calc volume {x ∈ M.repeller | (2 : ℕ) ^ (k * n) < M.codingProd x n ∧
        M.codingProd x n ≤ 2 ^ ((k + 1) * n)}
    _ ≤ ∑ w ∈ B, volume (M.cylinder w) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le B M.cylinder)
    _ ≤ ENNReal.ofReal ((B.card : ℝ) * (M.C / (2 : ℝ) ^ ((k : ℝ) * M.γ)) ^ n) :=
        (Finset.sum_le_sum hvol_w).trans_eq (by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast])
    _ ≤ ENNReal.ofReal ((2 * Real.exp 1 * M.C * ((k : ℝ) + 2) /
          (2 : ℝ) ^ ((k : ℝ) * (M.γ - 1))) ^ n) := by
        rw [← hprod_eq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_le (by positivity))

private lemma exists_shell_threshold :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      2 * Real.exp 1 * M.C * ((k : ℝ) + 2) / (2 : ℝ) ^ ((k : ℝ) * (M.γ - 1)) ≤
        ((2 : ℝ) ^ (-((M.γ - 1) / 2))) ^ k := by
  set r : ℝ := (2 : ℝ) ^ ((M.γ - 1) / 2)
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith [M.hγ])
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have ht : Tendsto (fun k : ℕ ↦ 2 * Real.exp 1 * M.C * (((k : ℝ) + 2) / r ^ k)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k : ℕ ↦ (k : ℝ) / r ^ k) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hr_gt1
    have ht2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / r ^ k) atTop (𝓝 0) := by
      simpa only [pow_zero, one_div, mul_zero, ← div_eq_mul_inv] using
        (tendsto_pow_const_div_const_pow_of_one_lt 0 hr_gt1).const_mul (2 : ℝ)
    simpa only [mul_zero, add_zero] using
      ((ht1.add ht2).congr fun k ↦ (add_div _ _ _).symm).const_mul (2 * Real.exp 1 * M.C)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨max K 2, le_max_right K 2, fun k hk ↦ ?_⟩
  have hlt1 : (2 * Real.exp 1 * M.C * ((k : ℝ) + 2)) / r ^ k ≤ 1 := by
    rw [mul_div_assoc]; exact (hK k ((le_max_left K 2).trans hk)).le
  have hr2 : (2 : ℝ) ^ ((k : ℝ) * (M.γ - 1)) = r ^ k * r ^ k := by
    rw [show r ^ k = (2 : ℝ) ^ ((k : ℝ) * ((M.γ - 1) / 2)) by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul (by norm_num), mul_comm],
      ← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [hr2, Real.rpow_neg (by norm_num), inv_pow,
    div_le_iff₀ (mul_pos (pow_pos hr_pos k) (pow_pos hr_pos k)),
    inv_mul_cancel_left₀ (pow_pos hr_pos k).ne']
  linarith [(div_le_iff₀ (pow_pos hr_pos k)).mp hlt1]

private lemma volume_limsup_codingProd_gt_eq_zero :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      volume (limsup (fun n : ℕ ↦ {x ∈ M.repeller | (2 : ℕ) ^ (k₀ * n) < M.codingProd x n})
        atTop) = 0 := by
  obtain ⟨k₀, hk₀2, hk₀⟩ := M.exists_shell_threshold
  refine ⟨k₀, hk₀2, ?_⟩
  set q : ℝ := (2 : ℝ) ^ (-((M.γ - 1) / 2))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [M.hγ])
  have hstep : ∀ n : ℕ, 1 ≤ n →
      volume {x ∈ M.repeller | (2 : ℕ) ^ (k₀ * n) < M.codingProd x n} ≤
        ENNReal.ofReal ((1 - q)⁻¹ * (q ^ k₀) ^ n) := fun n hn ↦ by
    have hcov : {x ∈ M.repeller | (2 : ℕ) ^ (k₀ * n) < M.codingProd x n} ⊆
        ⋃ j : ℕ, {x ∈ M.repeller | (2 : ℕ) ^ ((k₀ + j) * n) < M.codingProd x n ∧
          M.codingProd x n ≤ 2 ^ ((k₀ + j + 1) * n)} := fun x ⟨hx, hgt⟩ ↦ by
      have hex : ∃ j : ℕ, M.codingProd x n ≤ 2 ^ ((k₀ + j + 1) * n) :=
        ⟨M.codingProd x n, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num)
          ((mul_one _).symm.trans_le (Nat.mul_le_mul (by omega) hn)))⟩
      classical
      let j := Nat.find hex
      have hj_gt : 2 ^ ((k₀ + j) * n) < M.codingProd x n := by
        cases hj : j with
        | zero => simpa using hgt
        | succ m =>
          have hm : m < Nat.find hex := by dsimp only [j] at hj; omega
          have hmin : ¬ M.codingProd x n ≤ 2 ^ ((k₀ + m + 1) * n) := Nat.find_min hex hm
          rw [show k₀ + (m + 1) = k₀ + m + 1 by omega]; omega
      exact mem_iUnion.mpr ⟨j, hx, hj_gt, Nat.find_spec hex⟩
    have hqn_lt1 : q ^ n < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by omega)
    have hqn_le : q ^ n ≤ q := pow_le_of_le_one hq_pos.le hq_lt1.le (by omega)
    have hsumm_j : Summable fun j : ℕ ↦ (q ^ n) ^ (k₀ + j) := by
      simpa only [pow_add] using (summable_geometric_of_lt_one (by positivity) hqn_lt1).mul_left _
    have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
    calc volume {x ∈ M.repeller | (2 : ℕ) ^ (k₀ * n) < M.codingProd x n}
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((q ^ n) ^ (k₀ + j)) :=
          ((measure_mono hcov).trans (measure_iUnion_le _)).trans (tsum_le_tsum fun j ↦
            (M.volume_codingProd_Ioc_le (k₀ + j) hn).trans (ENNReal.ofReal_le_ofReal (by
              rw [← pow_mul, mul_comm n, pow_mul]
              exact pow_le_pow_left₀ (by positivity) (hk₀ (k₀ + j) (Nat.le_add_right k₀ j)) n)))
      _ = ENNReal.ofReal ((q ^ n) ^ k₀ * (1 - q ^ n)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_j]
          congr 1
          simp_rw [pow_add, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hqn_lt1]
      _ ≤ ENNReal.ofReal ((1 - q)⁻¹ * (q ^ k₀) ^ n) := ENNReal.ofReal_le_ofReal (by
          rw [← pow_mul, mul_comm n k₀, pow_mul, mul_comm ((1 - q)⁻¹)]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) (by positivity))
  apply MeasureTheory.measure_limsup_atTop_eq_zero
  have hle_all : ∀ n : ℕ,
      volume {x ∈ M.repeller | (2 : ℕ) ^ (k₀ * n) < M.codingProd x n} ≤
        ENNReal.ofReal ((1 - q)⁻¹ * (q ^ k₀) ^ n) := fun n ↦ by
    cases n with
    | zero =>
      have hemp : {x ∈ M.repeller | (2 : ℕ) ^ (k₀ * 0) < M.codingProd x 0} = ∅ := by
        ext x; simp [show M.codingProd x 0 = 1 from rfl]
      rw [hemp, measure_empty]; exact zero_le
    | succ m => exact hstep (m + 1) (Nat.succ_pos m)
  have hsumm : Summable fun n : ℕ ↦ (1 - q)⁻¹ * (q ^ k₀) ^ n :=
    (summable_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ hq_pos.le hq_lt1 (by omega))).mul_left _
  exact (lt_of_le_of_lt ((tsum_le_tsum hle_all).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm).symm) ENNReal.ofReal_lt_top).ne

/-- Lemma 3.1 (repeller form): the set of points in `Λ` with
`limsup_{n → ∞} (1 / n) log Π_n(x) = ∞` has Lebesgue measure zero. -/
theorem volume_limsup_logCodingSum_div_top_eq_zero :
    volume {x ∈ M.repeller |
      limsup (fun n : ℕ ↦ ((M.logCodingSum x n / (n : ℝ) : ℝ) : EReal)) atTop = ⊤} = 0 := by
  obtain ⟨k₀, _, hzero⟩ := M.volume_limsup_codingProd_gt_eq_zero
  refine measure_mono_null (fun x ⟨hx, htop⟩ ↦ ?_) hzero
  rw [Filter.mem_limsup_iff_frequently_mem]
  by_contra hnot; rw [Filter.not_frequently] at hnot
  have hle : limsup (fun n : ℕ ↦ ((M.logCodingSum x n / (n : ℝ) : ℝ) : EReal)) atTop ≤
      (((k₀ : ℝ) * Real.log 2 : ℝ) : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hnot, eventually_ge_atTop 1] with n hn h1
    have hle_prod : M.codingProd x n ≤ 2 ^ (k₀ * n) := by_contra fun hgt ↦ hn ⟨hx, not_le.mp hgt⟩
    have hlog : M.logCodingSum x n ≤ (k₀ : ℝ) * (n : ℝ) * Real.log 2 := by
      rw [M.logCodingSum_eq_log_codingProd]
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (M.codingProd_pos x n))
        (by exact_mod_cast hle_prod : (M.codingProd x n : ℝ) ≤ (2 : ℝ) ^ (k₀ * n))
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ (Nat.cast_pos.mpr h1)).mpr (by linarith))
  exact (EReal.coe_lt_top _).not_ge (htop ▸ hle)

/-- The fast-coding set `Λ_∞` has Lebesgue measure zero. -/
theorem volume_lambdaInfty_eq_zero : volume M.lambdaInfty = 0 :=
  M.volume_limsup_logCodingSum_div_top_eq_zero

/-- For every scaling function `ψ`, almost every point of the repeller `Λ` lies in `J_ψ(0)`. -/
theorem volume_repeller_sdiff_fastLyapunovLevelSet_zero {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    volume (M.repeller \ M.fastLyapunovLevelSet ψ 0) = 0 := by
  rw [M.fastLyapunovLevelSet_eq_fastCodingLevelSet hψ 0, ENNReal.zero_div]
  refine measure_mono_null (fun x ⟨hx, hxnot⟩ ↦ ?_) M.volume_limsup_logCodingSum_div_top_eq_zero
  refine ⟨hx, by_contra fun hne_top ↦ ?_⟩
  obtain ⟨B, hB, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hne_top)
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ψ n) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hψ.2).congr fun n ↦ by simp [Function.comp_apply, inv_div]
  have hreal_zero : Tendsto (fun n : ℕ ↦ M.logCodingSum x n / ψ n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hinv.const_mul (max B 0))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_nonneg (M.logCodingSum_nonneg x n) (hψ.1 n hn).le
    · filter_upwards [eventually_lt_of_limsup_lt hB, eventually_ge_atTop 1] with n hn h1
      have hsum_le : M.logCodingSum x n ≤ max B 0 * (n : ℝ) := by
        have := (div_le_iff₀ (Nat.cast_pos.mpr h1)).mp (EReal.coe_lt_coe_iff.mp hn).le
        nlinarith [le_max_left B 0]
      exact (div_le_div_of_nonneg_right hsum_le (hψ.1 n h1).le).trans_eq (mul_div_assoc _ _ _)
  exact hxnot ⟨hx, by
    change Tendsto _ _ (𝓝 ((0 : ℝ) : EReal)); exact EReal.tendsto_coe.mpr hreal_zero⟩

/-- Lemma 3.1 (`MR_FMWZ.tex`): under `IsFullInterval`, for Lebesgue almost every
`x ∈ I^*`, `limsup_{n → ∞} (1 / n) log Π_n(x) < ∞`. -/
theorem ae_domain_limsup_logCodingSum_div_lt_top (hfull : M.IsFullInterval) :
    ∀ᵐ x ∂(volume.restrict M.domain),
      limsup (fun n : ℕ ↦ ((M.logCodingSum x n / (n : ℝ) : ℝ) : EReal)) atTop < ⊤ := by
  have hmeas : MeasurableSet M.domain := by
    rw [M.domain_eq_iUnion_Icc]; exact MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  rw [ae_iff, Measure.restrict_apply' hmeas]
  refine measure_mono_null (fun x ⟨hnot, hxdom⟩ ↦ ?_)
    (measure_union_null (M.countable_boundarySet.measure_zero volume)
      M.volume_limsup_logCodingSum_div_top_eq_zero)
  by_cases hxQ : x ∈ M.boundarySet
  · exact Or.inl hxQ
  · exact Or.inr ⟨(M.repeller_eq_domain_sdiff_boundarySet hfull).symm ▸ ⟨hxdom, hxQ⟩,
      by_contra fun hne ↦ hnot (lt_top_iff_ne_top.mpr hne)⟩

private lemma volume_eq_repeller_of_subset (S : Set ℝ) {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    (h1 : M.fastLyapunovLevelSet ψ 0 ⊆ S) (h2 : S ⊆ M.repeller) :
    volume S = volume M.repeller := by
  classical
  refine le_antisymm (measure_mono h2) ?_
  calc volume M.repeller
    _ ≤ volume (S ∪ (M.repeller \ M.fastLyapunovLevelSet ψ 0)) :=
        measure_mono fun x hx ↦ if h : x ∈ M.fastLyapunovLevelSet ψ 0 then Or.inl (h1 h)
          else Or.inr ⟨hx, h⟩
    _ ≤ volume S + volume (M.repeller \ M.fastLyapunovLevelSet ψ 0) := measure_union_le _ _
    _ = volume S := by rw [M.volume_repeller_sdiff_fastLyapunovLevelSet_zero hψ, add_zero]

/-- Theorem A(i) (measure part): under `IsFullInterval`, `J_ψ(0)` has Lebesgue
measure `∑_{n ∈ ℕ+} |I_n|`. -/
theorem volume_fastLyapunovLevelSet_zero (hfull : M.IsFullInterval)
    {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    volume (M.fastLyapunovLevelSet ψ 0) = ∑' n : ℕ+, ENNReal.ofReal (M.r n - M.l n) := by
  rw [M.volume_eq_repeller_of_subset _ hψ Subset.rfl (fun _ hx ↦ hx.1),
    M.volume_repeller_eq_tsum_of_isFullInterval hfull]

/-- Under `IsFullInterval`, `J_ψ(0)` has full Lebesgue measure `1`. -/
theorem volume_fastLyapunovLevelSet_zero_eq_one (hfull : M.IsFullInterval)
    {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    volume (M.fastLyapunovLevelSet ψ 0) = 1 := by
  rw [M.volume_fastLyapunovLevelSet_zero hfull hψ, M.isFullInterval_iff_tsum_len_eq_one.mp hfull]

/-- Theorem A(i) (dimension part): under `IsFullInterval`, `F_ψ(0) = 1`. -/
theorem fastLyapunovSpectrum_zero (hfull : M.IsFullInterval)
    {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    M.fastLyapunovSpectrum ψ 0 = 1 :=
  Dynamics.dimH_eq_one_of_volume_ne_zero (by
    rw [M.volume_fastLyapunovLevelSet_zero_eq_one hfull hψ]; exact one_ne_zero)

/-- Theorem B(i) (upper measure part): under
`IsFullInterval`, `overline{J}_ψ(0)` has Lebesgue measure `∑_{n ∈ ℕ+} |I_n|`. -/
theorem volume_upperFastLyapunovLevelSet_zero (hfull : M.IsFullInterval)
    {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    volume (M.upperFastLyapunovLevelSet ψ 0) = ∑' n : ℕ+, ENNReal.ofReal (M.r n - M.l n) := by
  rw [M.volume_eq_repeller_of_subset (M.upperFastLyapunovLevelSet ψ 0) hψ
      (fun _ hx ↦ ⟨hx.1, hx.2.limsup_eq⟩) (fun _ hx ↦ hx.1),
    M.volume_repeller_eq_tsum_of_isFullInterval hfull]

/-- Theorem B(i) (lower measure part): under
`IsFullInterval`, `underline{J}_ψ(0)` has Lebesgue measure `∑_{n ∈ ℕ+} |I_n|`. -/
theorem volume_lowerFastLyapunovLevelSet_zero (hfull : M.IsFullInterval)
    {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    volume (M.lowerFastLyapunovLevelSet ψ 0) = ∑' n : ℕ+, ENNReal.ofReal (M.r n - M.l n) := by
  rw [M.volume_eq_repeller_of_subset (M.lowerFastLyapunovLevelSet ψ 0) hψ
      (fun _ hx ↦ ⟨hx.1, hx.2.liminf_eq⟩) (fun _ hx ↦ hx.1),
    M.volume_repeller_eq_tsum_of_isFullInterval hfull]

/-- Theorem B(i) (upper dimension part): under
`IsFullInterval`, `overline{F}_ψ(0) = 1`. -/
theorem upperFastLyapunovSpectrum_zero (hfull : M.IsFullInterval)
    {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    M.upperFastLyapunovSpectrum ψ 0 = 1 :=
  Dynamics.dimH_eq_one_of_volume_ne_zero (by
    rw [M.volume_upperFastLyapunovLevelSet_zero hfull hψ,
      M.isFullInterval_iff_tsum_len_eq_one.mp hfull]; exact one_ne_zero)

/-- Theorem B(i) (lower dimension part): under
`IsFullInterval`, `underline{F}_ψ(0) = 1`. -/
theorem lowerFastLyapunovSpectrum_zero (hfull : M.IsFullInterval)
    {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    M.lowerFastLyapunovSpectrum ψ 0 = 1 :=
  Dynamics.dimH_eq_one_of_volume_ne_zero (by
    rw [M.volume_lowerFastLyapunovLevelSet_zero hfull hψ,
      M.isFullInterval_iff_tsum_len_eq_one.mp hfull]; exact one_ne_zero)

end MarkovRenyiMap

end Papers.arxiv_2506_16291
