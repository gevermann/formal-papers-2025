module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.Defs
public import Papers.arxiv_2505_01990.Prelims
public import Papers.arxiv_2505_01990.Reduction
public import Papers.arxiv_2505_01990.Hardcore
public import Papers.arxiv_2505_01990.Anticoncentration
public import Papers.arxiv_2505_01990.PPTBasics
public import Papers.arxiv_2505_01990.PPTHardcore
public import Papers.arxiv_2505_01990.PPTCliqueSampler
public import Papers.arxiv_2505_01990.PerturbationTheorems
public import Papers.arxiv_2505_01990.MomentMatching

import Papers.arxiv_2505_01990.VertexResampling
import Papers.arxiv_2505_01990.Applications
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clique-Supported Hard Distributions and Non-Vacuity Witnesses

This module proves `thm_main_clique` (`thm:main-clique`, `intro.tex:142-145`,
`applications.tex:89-97`) and provides unconditional non-degenerate joint-hypothesis non-vacuity
witnesses for the abstract framework theorems (`general_1_amplification`, `general_2_hardcore`,
`lemma_planted_clique_hyp`).
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Filter Cslib Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Clique-Supported Hard Distribution (`thm:main-clique`) -/

section MainClique

/-- Rejection-sampling and SGD-failure error terms eventually fall below `1 / 4`. -/
private theorem main_clique_err_small (E_β : ℕ) (hE : 2 ≤ E_β) :
    ∀ᶠ n : ℕ in atTop,
      2 * ((3 / 4 : ℝ) ^ (4 * (n + 10)) + 8 / ((2 ^ (n + 10) : ℕ) : ℝ)) +
        (1 / ((n + 1 : ℝ) ^ E_β)) * (((4 * (n + 10) : ℕ) : ℝ) + 1) ≤ 1 / 4 := by
  have h1 : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ (4 * (n + 10))) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have h2 : Tendsto (fun n : ℕ ↦ 8 / ((2 ^ (n + 10) : ℕ) : ℝ)) atTop (nhds 0) := by
    have h0 := (tendsto_add_one_pow_div_two_pow 0).const_mul (8 : ℝ)
    rw [mul_zero] at h0
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h0
    simp only [pow_zero, div_eq_mul_inv, one_mul]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by norm_num)
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : Tendsto (fun n : ℕ ↦ (1 / ((n + 1 : ℝ) ^ E_β)) * (((4 * (n + 10) : ℕ) : ℝ) + 1))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (41 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (41 : ℝ)
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h0
    have hu1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hK_le : ((4 * (n + 10) : ℕ) : ℝ) + 1 ≤ 41 * ((n : ℝ) + 1) := by push_cast; linarith
    have hpow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ E_β := pow_le_pow_right₀ hu1 hE
    calc (1 / ((n + 1 : ℝ) ^ E_β)) * (((4 * (n + 10) : ℕ) : ℝ) + 1)
        ≤ (1 / ((n + 1 : ℝ) ^ 2)) * (41 * ((n : ℝ) + 1)) :=
          mul_le_mul (one_div_le_one_div_of_le (by positivity) hpow) hK_le (by positivity)
            (by positivity)
      _ = 41 / ((n : ℝ) + 1) := by field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
  have htot : Tendsto (fun n : ℕ ↦
      2 * ((3 / 4 : ℝ) ^ (4 * (n + 10)) + 8 / ((2 ^ (n + 10) : ℕ) : ℝ)) +
        (1 / ((n + 1 : ℝ) ^ E_β)) * (((4 * (n + 10) : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
    simpa using ((h1.add h2).const_mul 2).add h3
  exact (htot.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le

/-- Lower bound `1 / D_δ n ≤ familyAdv (plantedClique n qApprox) (erdosRenyi n) (lowDegreeGraphs n
d)` from `qApprox ≥ n^(-1/2 - α₁) / 2` and `1 / D_δ n ≤ n^(-2α₁) / 16`. -/
private theorem main_clique_inv_le_familyAdv {n d : ℕ} (hn : 16 ≤ n) (hd : 1 ≤ d)
    {α₁ qApprox : ℝ} (hq0 : 0 ≤ qApprox) (hq1 : qApprox ≤ 1)
    (hq_lo : (n : ℝ) ^ (-(1 / 2 : ℝ) - α₁) / 2 ≤ qApprox)
    {D_n : ℕ} (hδε : 1 / (D_n : ℝ) ≤ (n : ℝ) ^ (-(2 * α₁)) / 16) :
    1 / (D_n : ℝ) ≤
      familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo := (familyAdv_plantedClique_lowDegreeGraphs_bounds n d hd hq0 hq1).1
  have hch_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hn16]
  have hq4_ge : ((n : ℝ) ^ (-(2 * α₁))) ^ 2 / (16 * (n : ℝ) ^ 2) ≤ qApprox ^ 4 := by
    have hq4 : ((n : ℝ) ^ (-(1 / 2 : ℝ) - α₁) / 2) ^ 4 ≤ qApprox ^ 4 :=
      pow_le_pow_left₀ (by positivity) hq_lo 4
    have hrew : ((n : ℝ) ^ (-(1 / 2 : ℝ) - α₁) / 2) ^ 4 =
        ((n : ℝ) ^ (-(2 * α₁))) ^ 2 / (16 * (n : ℝ) ^ 2) := by
      have h1 : ((n : ℝ) ^ (-(1 / 2 : ℝ) - α₁)) ^ 4 = (n : ℝ) ^ (-2 - 4 * α₁) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) 4, ← Real.rpow_mul hnR.le]
        congr 1; rw [Nat.cast_ofNat]; ring
      have h2 : ((n : ℝ) ^ (-(2 * α₁))) ^ 2 / (n : ℝ) ^ 2 = (n : ℝ) ^ (-2 - 4 * α₁) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hnR.le,
          ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hnR]
        congr 1; rw [Nat.cast_ofNat]; ring
      rw [div_pow, h1, ← h2]; ring
    linarith only [hq4, hrew]
  have hsq_ge : ((n : ℝ) ^ (-(2 * α₁)) / 16) ^ 2 ≤
      familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ^ 2 := by
    have hmul := mul_le_mul hch_ge hq4_ge (by positivity) (by positivity)
    have hsimp : (n : ℝ) ^ 2 / 4 * (((n : ℝ) ^ (-(2 * α₁))) ^ 2 / (16 * (n : ℝ) ^ 2)) =
        ((n : ℝ) ^ (-(2 * α₁))) ^ 2 / 64 := by field_simp [hnR.ne']; ring
    rw [hsimp] at hmul
    have h16 : ((n : ℝ) ^ (-(2 * α₁)) / 16) ^ 2 ≤ ((n : ℝ) ^ (-(2 * α₁))) ^ 2 / 64 := by
      have hnn : 0 ≤ ((n : ℝ) ^ (-(2 * α₁))) ^ 2 := sq_nonneg _
      have heq : ((n : ℝ) ^ (-(2 * α₁)) / 16) ^ 2 = ((n : ℝ) ^ (-(2 * α₁))) ^ 2 / 256 := by ring
      linarith only [hnn, heq]
    exact h16.trans (hmul.trans hlo)
  have hfam_nn : 0 ≤ familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
      (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) := by
    have h0 : testAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n) 0 = 0 := by
      simp [testAdv_eq_div]
    exact h0 ▸ le_csSup
      (bddAbove_testAdv_of_support_subset (fun _ _ ↦ by simp [erdosRenyi_eq_uniform]) _)
      ⟨0, (lowDegreeGraphs n d).zero_mem, rfl⟩
  exact hδε.trans (le_of_sq_le_sq hsq_ge hfam_nn)

/-- Per-`n` clique-sampler semantic guarantee combining `eval_pptHardcoreSampler_props` and
`eval_pptHardcoreCliqueSampler_props` for `thm_main_clique`. -/
private theorem main_clique_good_step
    {α α₁ α₂ : ℝ} (hα₁0 : 0 < α₁) (hα₁₂ : α₁ < α₂) (hα₂1 : α₂ < 1 / 2)
    {d E_D E_β E_T E_S E_M : ℕ} (hd1 : 1 ≤ d)
    (qNum pNum : ℕ → ℕ → ℕ) (kMin : ℕ → ℕ) (hkMin_le : ∀ n, kMin n ≤ n)
    {n : ℕ} (hn : 16 ≤ n)
    (hq_half : (n : ℝ) ^ (-(1 / 2 : ℝ) - α₁) < 1 / 2)
    (hp_half : (n : ℝ) ^ (α₁ - α₂) < 1 / 2)
    (h2w3 : ((n : ℝ) + 1) ^ 3 / (2 : ℝ) ^ n < 1 / 4)
    (hq_close : |((min (2 ^ (2 * n + 10)) (qNum n (2 * n + 10)) : ℕ) : ℝ) /
        ((2 ^ (2 * n + 10) : ℕ) : ℝ) - (n : ℝ) ^ (-(1 / 2 : ℝ) - α₁)| ≤
      1 / ((2 ^ (2 * n + 10) : ℕ) : ℝ))
    (hp_close : |((min (2 ^ (n + 10)) (pNum n (n + 10)) : ℕ) : ℝ) /
        ((2 ^ (n + 10) : ℕ) : ℝ) - (n : ℝ) ^ (α₁ - α₂)| ≤
      1 / ((2 ^ (n + 10) : ℕ) : ℝ))
    (hkb : Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ≤ kMin n ∧
      (kMin n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 8)
    (hδε : 1 / (((n + 1) ^ E_D : ℕ) : ℝ) ≤ (n : ℝ) ^ (-(2 * α₁)) / 16)
    (h4s : (8 + 4 * ∑ v ∈ Icc 3 (2 * (4 * d)), ((2 ^ (v.choose 2) : ℕ) : ℝ)) *
        (n : ℝ) ^ (-(2 * α₁)) ≤ (1 / (8 * (9 : ℝ) ^ d)) ^ 2)
    (h4a : 4 * (n : ℝ) ^ (-(2 * α₁)) ≤ 1)
    (hε₁s : 14 * (9 : ℝ) ^ d * Real.sqrt
        ((8 + 4 * ∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ)) *
          (n : ℝ) ^ (-(2 * α₁))) ≤ 1 / 4)
    (herrs : 2 * ((3 / 4 : ℝ) ^ (4 * (n + 10)) + 8 / ((2 ^ (n + 10) : ℕ) : ℝ)) +
        (1 / ((n + 1 : ℝ) ^ E_β)) * (((4 * (n + 10) : ℕ) : ℝ) + 1) ≤ 1 / 4)
    (hbud :
      let q_tr : ℝ := ((n ^ 2 + 1 : ℕ) : ℝ) ^ d
      let δ_eff : ℝ := 1 / (((n + 1) ^ E_D : ℕ) : ℝ)
      let B : ℝ := 4 * (9 : ℝ) ^ d + 1
      let K_g : ℝ := q_tr ^ 3
      let R : ℝ := q_tr ^ 3 / δ_eff
      let δ' : ℝ := δ_eff ^ 2 / (18 * R)
      let η : ℝ := 1 / (((n + 1) ^ E_M : ℕ) : ℝ)
      let εq : ℝ := q_tr / (((n + 1) ^ E_S : ℕ) : ℝ)
      (B ^ 2 + (((n + 1) ^ E_T : ℕ) : ℝ) * (η * K_g + εq) ^ 2 +
        2 * (((n + 1) ^ E_T : ℕ) : ℝ) * εq *
          (B + (((n + 1) ^ E_T : ℕ) : ℝ) * (η * K_g + εq))) /
        (2 * η * (((n + 1) ^ E_T : ℕ) : ℝ) * δ') ≤ 1 / ((n + 1 : ℝ) ^ E_β)) :
    let D_δ : ℕ → ℕ := fun m ↦ (m + 1) ^ E_D
    let wP : ℕ → ℕ := fun m ↦ 2 * m + 10
    let wCoin : ℕ → ℕ := fun m ↦ m + 10
    let K_rej : ℕ → ℕ := fun m ↦ 4 * (m + 10)
    let wRes : ℕ → ℕ := fun m ↦ m + 10
    let T : ℕ → ℕ := fun m ↦ (m + 1) ^ E_T
    let M_η : ℕ → ℕ := fun m ↦ (m + 1) ^ E_M
    let S : ℕ → ℕ := fun m ↦ (m + 1) ^ E_S
    ∃ (P_alg_sup : PMF ((Fin n → Bool) × GraphBits n)) (μ_clique : PMF (GraphBits n)),
      ProbComp.eval (pptHardcoreCliqueSampler d qNum pNum wP D_δ T S M_η wCoin K_rej wRes
          kMin n) = μ_clique.map (encodeGraphBits n) ∧
      (∀ G ∈ μ_clique.support, hasCliqueOfSize n G (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 - α)))) ∧
      relDensityLInf (P_alg_sup.map Prod.snd) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α₁))) ≤
        4 ∧
      familyAdv (P_alg_sup.map Prod.snd) (erdosRenyi n)
          (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
        1 / (D_δ n : ℝ) +
        2 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) *
          ((3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)) +
        (1 / ((n + 1 : ℝ) ^ E_β)) * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) ∧
      dist μ_clique
        (markovPushforward (permutedNoiseChain α₁ α₂ n) (P_alg_sup.map Prod.snd)) ≤
        ((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wRes n : ℕ) : ℝ) +
          4 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 32)) := by
  intro D_δ wP wCoin K_rej wRes T M_η S
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let c : ℝ := (9 : ℝ) ^ d
  have hc1 : 1 ≤ c := one_le_pow₀ (by norm_num)
  set q : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ) - α₁)
  set p : ℝ := (n : ℝ) ^ (α₁ - α₂)
  set qApprox : ℝ := ((min (2 ^ wP n) (qNum n (wP n)) : ℕ) : ℝ) / ((2 ^ wP n : ℕ) : ℝ)
  set pApprox : ℝ := ((min (2 ^ wRes n) (pNum n (wRes n)) : ℕ) : ℝ) / ((2 ^ wRes n : ℕ) : ℝ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hnR _
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hnR _
  have hq0 : 0 ≤ qApprox := by positivity
  have hq1 : qApprox ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ wP n : ℕ) : ℝ))]
    exact_mod_cast min_le_left _ _
  have hp0 : 0 ≤ pApprox := by positivity
  have hp1 : pApprox ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < ((2 ^ wRes n : ℕ) : ℝ))]
    exact_mod_cast min_le_left _ _
  have h2n_ge : 4 * ((n : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ n := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp h2w3
    linarith only [this]
  have hq_ge_inv : 1 / (n : ℝ) ≤ q := by
    have := Real.rpow_le_rpow_of_exponent_le hn1
      (by linarith only [hα₁₂, hα₂1] : (-1 : ℝ) ≤ -(1 / 2 : ℝ) - α₁)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hp_ge_inv : 1 / (n : ℝ) ≤ p := by
    have := Real.rpow_le_rpow_of_exponent_le hn1
      (by linarith only [hα₁0, hα₁₂, hα₂1] : (-1 : ℝ) ≤ α₁ - α₂)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have h1wP : 1 / ((2 ^ wP n : ℕ) : ℝ) ≤ 1 / (4 * ((n : ℝ) + 1) ^ 3) :=
    one_div_le_one_div_of_le (by positivity)
      (h2n_ge.trans (by
        push_cast; exact pow_le_pow_right₀ (by norm_num) (by dsimp only [wP]; omega)))
  have h1wR : 1 / ((2 ^ wRes n : ℕ) : ℝ) ≤ 1 / (4 * ((n : ℝ) + 1) ^ 3) :=
    one_div_le_one_div_of_le (by positivity)
      (h2n_ge.trans (by
        push_cast; exact pow_le_pow_right₀ (by norm_num) (by dsimp only [wRes]; omega)))
  have hcube : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
    calc (n : ℝ) ≤ ((n : ℝ) + 1) ^ 1 := by rw [pow_one]; linarith only [hnR]
      _ ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith only [hnR]) (by omega)
  have hdiv_cube : 1 / (4 * ((n : ℝ) + 1) ^ 3) ≤ 1 / (2 * (n : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hcube, hnR])
  have hhalf_inv : 1 / (2 * (n : ℝ)) = (1 / (n : ℝ)) / 2 := by ring
  have hq_lo : q / 2 ≤ qApprox := by
    have h1 := (abs_le.mp hq_close).1
    linarith only [h1, h1wP, hdiv_cube, hhalf_inv, hq_ge_inv]
  have hq_hi : qApprox ≤ 2 * q := by
    have h2 := (abs_le.mp hq_close).2
    linarith only [h2, h1wP, hdiv_cube, hhalf_inv, hq_ge_inv, hq_pos]
  have hqA_lt1 : qApprox < 1 := by
    have h2 := (abs_le.mp hq_close).2
    linarith only [h2, h1wP, hdiv_cube, hhalf_inv, hq_ge_inv, hq_half]
  have hp_lo : p / 2 ≤ pApprox := by
    have h1 := (abs_le.mp hp_close).1
    linarith only [h1, h1wR, hdiv_cube, hhalf_inv, hp_ge_inv]
  have hadv4 : familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
      (pointwisePow (lowDegreeGraphs n d) 4 : Set (GraphBits n → ℝ)) ≤ 1 / (8 * c) := by
    refine (familyAdv_mono_submodule (fun _ _ ↦ by simp [erdosRenyi_eq_uniform])
      (pointwisePow_lowDegreeGraphs_le n d)).trans ?_
    exact le_of_sq_le_sq
      ((familyAdv_plantedClique_sq_le_of_q_le (by omega) (by omega : 1 ≤ 4 * d)
        hq0 hq1 hq_hi h4a).trans h4s) (by positivity)
  have hcoin_small : 1 / ((2 ^ wCoin n : ℕ) : ℝ) ≤ 1 / 8 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (8 : ℕ) ≤ 2 ^ wCoin n :=
      (show 8 = 2 ^ 3 by norm_num) ▸
        Nat.pow_le_pow_right (by decide) (by dsimp only [wCoin]; omega)
    exact_mod_cast this
  obtain ⟨P_alg_sup, hP_eval, _, hP_pt, hmain⟩ :=
    eval_pptHardcoreSampler_props d qNum wP D_δ T S M_η wCoin K_rej n
      (pow_pos (Nat.succ_pos n) E_D) (pow_pos (Nat.succ_pos n) E_T)
      (pow_pos (Nat.succ_pos n) E_S) (pow_pos (Nat.succ_pos n) E_M)
      hc1 (bonami_l8_l4_lowDegreeGraphs n d) rfl hq0 hq1 hadv4
      (β := 1 / ((n + 1 : ℝ) ^ E_β)) (by positivity) hcoin_small hbud
  have hδ_le_ε₁ : 1 / (D_δ n : ℝ) ≤
      familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) :=
    main_clique_inv_le_familyAdv hn hd1 hq0 hq1 hq_lo hδε
  obtain ⟨hdens_sup, hdens_snd, hadv_snd⟩ := hmain hδ_le_ε₁
  have hε₁_le : familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
      (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
      Real.sqrt ((8 + 4 * ∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ)) *
        (n : ℝ) ^ (-(2 * α₁))) :=
    Real.le_sqrt_of_sq_le (familyAdv_plantedClique_sq_le_of_q_le (by omega) hd1 hq0 hq1 hq_hi h4a)
  have hC_sup_le2 : (1 + 14 * c * familyAdv (plantedClique n qApprox hq0 hq1) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ))) +
      2 * ((3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)) +
      (1 / ((n + 1 : ℝ) ^ E_β)) * ((K_rej n : ℝ) + 1) ≤ 2 := by
    have h14 := mul_le_mul_of_nonneg_left hε₁_le (by positivity : 0 ≤ 14 * c)
    linarith only [h14, hε₁s, herrs]
  have hP_dens4 (pair : (Fin n → Bool) × GraphBits n) :
      (P_alg_sup pair).toReal ≤ 4 * (plantedCliqueWithSupport n qApprox hq0 hq1 pair).toReal := by
    have hsup2 : relDensityLInf P_alg_sup (plantedCliqueWithSupport n qApprox hq0 hq1) ≤ 2 :=
      hdens_sup.trans hC_sup_le2
    by_cases hQ0 : plantedCliqueWithSupport n qApprox hq0 hq1 pair = 0
    · have h0 := hP_pt pair
      rw [hQ0, ENNReal.toReal_zero, mul_zero] at h0
      have : (P_alg_sup pair).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
      simp [this, hQ0]
    · have hQpos : 0 < (plantedCliqueWithSupport n qApprox hq0 hq1 pair).toReal :=
        ENNReal.toReal_pos hQ0 (PMF.apply_ne_top _ _)
      have hrat := (abs_le_lInfNorm (relDensity P_alg_sup _) pair).trans hsup2
      rw [relDensity_eq_div, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hQpos.le)] at hrat
      have := (div_le_iff₀ hQpos).mp hrat
      linarith only [this, hQpos]
  have hnpq : (n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 4 ≤ (n : ℝ) * pApprox * qApprox := by
    have hprod : (n : ℝ) * p * q = (n : ℝ) ^ ((1 : ℝ) / 2 - α₂) := by
      dsimp only [p, q]
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [mul_assoc, ← Real.rpow_add hnR, ← Real.rpow_add hnR]
      congr 1; ring
    calc (n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 4 = (n : ℝ) * (p / 2) * (q / 2) := by rw [← hprod]; ring
      _ ≤ (n : ℝ) * pApprox * qApprox :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp_lo hnR.le) hq_lo (by positivity) (by positivity)
  have hk_le_mean : (kMin n : ℝ) ≤ (n : ℝ) * pApprox * qApprox / 2 := by
    linarith only [hkb.2, hnpq]
  obtain ⟨μ_clique, hclique_eval, hsupp_kMin, hdist_clique⟩ :=
    eval_pptHardcoreCliqueSampler_props d qNum pNum wP D_δ T S M_η wCoin K_rej wRes kMin n
      hq0 hq1 hp_pos.le (by linarith only [hp_half]) rfl hp0 hp1 hp_close
      (by norm_num : (0 : ℝ) ≤ 4) (hkMin_le n) hk_le_mean P_alg_sup hP_eval hP_dens4
  have hsupp_ceil : ∀ G ∈ μ_clique.support,
      hasCliqueOfSize n G (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) := fun G hG ↦ by
    obtain ⟨S_c, hScard, hSclq⟩ := hsupp_kMin G hG
    exact ⟨S_c, hkb.1.trans hScard, hSclq⟩
  have hP_exact_eq : plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α₁)) =
      plantedClique n q hq_pos.le (by linarith only [hq_half]) := by
    have hk_le : (n : ℝ) ^ ((1 : ℝ) / 2 - α₁) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hα₁0])).trans_eq (Real.rpow_one _)
    rw [plantedCliqueK_eq (by omega) (by positivity) hk_le]
    have hdiv : (n : ℝ) ^ ((1 : ℝ) / 2 - α₁) / (n : ℝ) = q := by
      dsimp only [q]; rw [← Real.rpow_sub_one hnR.ne']; congr 1; ring
    simp_rw [hdiv]
  have hdens_total4 : relDensityLInf (P_alg_sup.map Prod.snd)
      (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α₁))) ≤ 4 := by
    have hnq_small : (n : ℝ) * ((1 / ((2 ^ wP n : ℕ) : ℝ)) / q) ≤ 1 / 2 := by
      have h1 : (1 / ((2 ^ wP n : ℕ) : ℝ)) / q ≤
          (1 / (4 * ((n : ℝ) + 1) ^ 3)) / (1 / (n : ℝ)) :=
        div_le_div₀ (by positivity) h1wP (by positivity) hq_ge_inv
      have h2 : (n : ℝ) * ((1 / (4 * ((n : ℝ) + 1) ^ 3)) / (1 / (n : ℝ))) ≤ 1 / 2 := by
        have hrew : (n : ℝ) * ((1 / (4 * ((n : ℝ) + 1) ^ 3)) / (1 / (n : ℝ))) =
            (n : ℝ) ^ 2 / (4 * ((n : ℝ) + 1) ^ 3) := by field_simp [hnR.ne']
        have hsq_le : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
          calc (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hnR.le (by linarith) 2
            _ ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by omega)
        rw [hrew, div_le_iff₀ (by positivity)]
        linarith only [hsq_le, sq_nonneg (n : ℝ)]
      exact (mul_le_mul_of_nonneg_left h1 hnR.le).trans h2
    have hdens_q : relDensityLInf (plantedClique n qApprox hq0 hq1)
        (plantedClique n q hq_pos.le (by linarith only [hq_half])) ≤ 2 := by
      have hmin : min q (1 - q) = q := min_eq_left (by linarith only [hq_half])
      have h1 := relDensityLInf_plantedClique_approx_le n hq_pos
        (by linarith only [hq_half] : q < 1) hq0 hq1 hq_close (by rwa [hmin])
      rw [hmin] at h1; linarith only [h1, hnq_small]
    rw [hP_exact_eq]
    refine (relDensityLInf_trans_le _ (plantedClique n qApprox hq0 hq1) _
      (fun G _ ↦ (PMF.mem_support_iff _ G).mpr (plantedClique_apply_ne_zero hq0 hqA_lt1 G))
      (fun G _ ↦ (PMF.mem_support_iff _ G).mpr (plantedClique_apply_ne_zero hq_pos.le
        (by linarith only [hq_half]) G))).trans ?_
    have h1 : relDensityLInf (P_alg_sup.map Prod.snd) (plantedClique n qApprox hq0 hq1) ≤ 2 :=
      hdens_snd.trans hC_sup_le2
    have hnn1 : 0 ≤ relDensityLInf (P_alg_sup.map Prod.snd) (plantedClique n qApprox hq0 hq1) :=
      lInfNorm_nonneg _
    have hnn2 : 0 ≤ relDensityLInf (plantedClique n qApprox hq0 hq1)
        (plantedClique n q hq_pos.le (by linarith only [hq_half])) := lInfNorm_nonneg _
    nlinarith only [h1, hdens_q, hnn1, hnn2]
  have hchain_eq : permutedVertexResample n p hp_pos.le (by linarith only [hp_half]) =
      permutedNoiseChain α₁ α₂ n := by
    rw [permutedNoiseChain_eq]
    have hcl : clampedRetention α₁ α₂ n = p := clampedRetention_eq hα₁₂ (by omega)
    simp_rw [hcl]
  have hdist_final : dist μ_clique
        (markovPushforward (permutedNoiseChain α₁ α₂ n) (P_alg_sup.map Prod.snd)) ≤
      ((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wRes n : ℕ) : ℝ) +
        4 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 32)) := by
    rw [← hchain_eq]
    refine hdist_clique.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hnpq])) (by norm_num)))
  exact ⟨P_alg_sup, μ_clique, hclique_eval, hsupp_ceil, hdens_total4, hadv_snd, hdist_final⟩

private theorem main_clique_lowdeg_term (d D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 / (((n + 1) ^ (D + 2) : ℕ) : ℝ) +
        2 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) *
          ((3 / 4 : ℝ) ^ (4 * (n + 10)) + 8 / ((2 ^ (n + 10) : ℕ) : ℝ)) +
        (1 / ((n + 1 : ℝ) ^ (2 * d + (D + 2) + 4))) * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) ≤
      (ε / 4) * (n : ℝ) ^ (-(D : ℝ)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    simpa [one_div_pow] using this
  have h2 : Tendsto (fun n : ℕ ↦
      2 * ((n : ℝ) + 1) ^ (2 * d + D) * (3 / 4 : ℝ) ^ (4 * (n + 10))) atTop (nhds 0) := by
    have h0 := (tendsto_add_one_pow_div_two_pow (2 * d + D)).const_mul (2 : ℝ)
    rw [mul_zero] at h0
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h0
    have h34 : (3 / 4 : ℝ) ^ (4 * (n + 10)) ≤ 1 / (2 : ℝ) ^ n := by
      have h4 : (3 / 4 : ℝ) ^ 4 ≤ 1 / 2 := by norm_num
      calc (3 / 4 : ℝ) ^ (4 * (n + 10)) = ((3 / 4 : ℝ) ^ 4) ^ (n + 10) := by rw [← pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ (n + 10) := pow_le_pow_left₀ (by positivity) h4 _
        _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ = 1 / (2 : ℝ) ^ n := by rw [one_div_pow]
    have := mul_le_mul_of_nonneg_left h34 (by positivity : 0 ≤ 2 * ((n : ℝ) + 1) ^ (2 * d + D))
    linarith [show 2 * ((n : ℝ) + 1) ^ (2 * d + D) * (1 / (2 : ℝ) ^ n) =
      2 * (((n : ℝ) + 1) ^ (2 * d + D) / (2 : ℝ) ^ n) by ring]
  have h3 : Tendsto (fun n : ℕ ↦
      16 * ((n : ℝ) + 1) ^ (2 * d + D) / ((2 ^ (n + 10) : ℕ) : ℝ)) atTop (nhds 0) := by
    have h0 := (tendsto_add_one_pow_div_two_pow (2 * d + D)).const_mul (16 : ℝ)
    rw [mul_zero] at h0
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h0
    have h2w : (2 : ℝ) ^ n ≤ ((2 ^ (n + 10) : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega : n ≤ n + 10)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h2w) (by norm_num)
  filter_upwards [eventually_ge_atTop 2,
    h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 16)),
    h2.eventually (gt_mem_nhds (by positivity : 0 < ε / 16)),
    h3.eventually (gt_mem_nhds (by positivity : 0 < ε / 16))] with n hn hb1 hb2 hb3
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := (n : ℝ) + 1
  have hq_le : ((n ^ 2 + 1 : ℕ) : ℝ) ^ d ≤ u ^ (2 * d) := by
    have : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ u ^ 2 := by push_cast; dsimp only [u]; nlinarith
    calc ((n ^ 2 + 1 : ℕ) : ℝ) ^ d ≤ (u ^ 2) ^ d := pow_le_pow_left₀ (by positivity) this d
      _ = u ^ (2 * d) := by rw [← pow_mul]
  have hD_inv : (n : ℝ) ^ (-(D : ℝ)) = 1 / (n : ℝ) ^ D := by
    rw [Real.rpow_neg hnR.le, Real.rpow_natCast, one_div]
  rw [hD_inv, mul_one_div, le_div_iff₀ (by positivity)]
  have hn_le_u : (n : ℝ) ^ D ≤ u ^ D := pow_le_pow_left₀ hnR.le (by linarith) D
  have ha : (1 / (((n + 1) ^ (D + 2) : ℕ) : ℝ)) * (n : ℝ) ^ D ≤ ε / 16 := by
    have h1' : (1 / (((n + 1) ^ (D + 2) : ℕ) : ℝ)) * (n : ℝ) ^ D ≤ (1 / u ^ (D + 2)) * u ^ D :=
      mul_le_mul (by push_cast [u]; exact le_rfl) hn_le_u (by positivity) (by positivity)
    have h2' : (1 / u ^ (D + 2)) * u ^ D = 1 / u ^ 2 := by
      rw [pow_add]; field_simp [(by positivity : u ≠ 0)]
    linarith
  have hb : 2 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) * (3 / 4 : ℝ) ^ (4 * (n + 10)) * (n : ℝ) ^ D ≤
      ε / 16 := by
    have h1' := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 2)) hn_le_u
        (by positivity) (by positivity))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (4 * (n + 10)))
    rw [mul_assoc (2 : ℝ) (u ^ (2 * d)), ← pow_add] at h1'
    have hcomm : 2 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) * (3 / 4 : ℝ) ^ (4 * (n + 10)) * (n : ℝ) ^ D =
        2 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) * (n : ℝ) ^ D * (3 / 4 : ℝ) ^ (4 * (n + 10)) := by ring
    linarith
  have hc : 16 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) / ((2 ^ (n + 10) : ℕ) : ℝ) * (n : ℝ) ^ D ≤
      ε / 16 := by
    have h1' := div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 16)) hn_le_u
        (by positivity) (by positivity))
      (by positivity : (0 : ℝ) ≤ ((2 ^ (n + 10) : ℕ) : ℝ))
    rw [mul_assoc (16 : ℝ) (u ^ (2 * d)), ← pow_add] at h1'
    linarith [show 16 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) / ((2 ^ (n + 10) : ℕ) : ℝ) * (n : ℝ) ^ D =
      16 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) * (n : ℝ) ^ D / ((2 ^ (n + 10) : ℕ) : ℝ) by ring]
  have hd' : (1 / (u ^ (2 * d + (D + 2) + 4))) * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) * (n : ℝ) ^ D ≤
      ε / 16 := by
    have h1' : (1 / (u ^ (2 * d + (D + 2) + 4))) * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) * (n : ℝ) ^ D ≤
        (1 / (u ^ (2 * d + (D + 2) + 4))) * u ^ (2 * d) * u ^ D :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by positivity)) hn_le_u (by positivity)
        (by positivity)
    have h2' : (1 / (u ^ (2 * d + (D + 2) + 4))) * u ^ (2 * d) * u ^ D ≤ 1 / u ^ 2 := by
      have : u ^ 2 * u ^ (2 * d) * u ^ D ≤ u ^ (2 * d + (D + 2) + 4) := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      rw [mul_assoc, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hrew : (1 / (((n + 1) ^ (D + 2) : ℕ) : ℝ) +
        2 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) *
          ((3 / 4 : ℝ) ^ (4 * (n + 10)) + 8 / ((2 ^ (n + 10) : ℕ) : ℝ)) +
        (1 / (u ^ (2 * d + (D + 2) + 4))) * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d)) * (n : ℝ) ^ D =
      (1 / (((n + 1) ^ (D + 2) : ℕ) : ℝ)) * (n : ℝ) ^ D +
      2 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) * (3 / 4 : ℝ) ^ (4 * (n + 10)) * (n : ℝ) ^ D +
      16 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) / ((2 ^ (n + 10) : ℕ) : ℝ) * (n : ℝ) ^ D +
      (1 / (u ^ (2 * d + (D + 2) + 4))) * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) * (n : ℝ) ^ D := by ring
  linarith

private theorem main_clique_tv_term (D : ℕ) {α₂ ε : ℝ} (hα₂1 : α₂ < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      2 * (((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ (n + 10) : ℕ) : ℝ) +
        4 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 32))) ≤
      (ε / 2) * (n : ℝ) ^ (-(D : ℝ)) := by
  have h1 : Tendsto (fun n : ℕ ↦
      4 * (((n : ℝ) + 1) ^ (D + 2) / (2 : ℝ) ^ n)) atTop (nhds 0) := by
    simpa using (tendsto_add_one_pow_div_two_pow (D + 2)).const_mul (4 : ℝ)
  let M_exp : ℕ := Nat.ceil (((D : ℝ) + 1) / ((1 : ℝ) / 2 - α₂)) + 1
  have h2 : Tendsto (fun n : ℕ ↦
      8 * (M_exp.factorial : ℝ) * 32 ^ M_exp *
        (n : ℝ) ^ ((D : ℝ) - (M_exp : ℝ) * ((1 : ℝ) / 2 - α₂))) atTop (nhds 0) := by
    have hexp : 0 < (M_exp : ℝ) * ((1 : ℝ) / 2 - α₂) - (D : ℝ) := by
      have h1' : ((D : ℝ) + 1) / ((1 : ℝ) / 2 - α₂) < (M_exp : ℝ) := by
        have := Nat.le_ceil (((D : ℝ) + 1) / ((1 : ℝ) / 2 - α₂))
        push_cast [M_exp]; linarith
      have := (div_lt_iff₀ (by linarith : 0 < (1 : ℝ) / 2 - α₂)).mp h1'
      linarith
    have h0 := ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul
      (8 * (M_exp.factorial : ℝ) * 32 ^ M_exp)
    rw [mul_zero] at h0
    convert h0 using 1; funext n; congr 2; ring
  filter_upwards [eventually_ge_atTop 2,
    h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
    h2.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with n hn hb1 hb2
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_inv : (n : ℝ) ^ (-(D : ℝ)) = 1 / (n : ℝ) ^ D := by
    rw [Real.rpow_neg hnR.le, Real.rpow_natCast, one_div]
  rw [hD_inv, mul_one_div, le_div_iff₀ (by positivity)]
  have ha : 2 * (((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ (n + 10) : ℕ) : ℝ)) * (n : ℝ) ^ D ≤ ε / 4 := by
    have h2w : (2 : ℝ) ^ n ≤ ((2 ^ (n + 10) : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega : n ≤ n + 10)
    have hnum : ((n : ℝ) + (n : ℝ) ^ 2) * (n : ℝ) ^ D ≤ 2 * ((n : ℝ) + 1) ^ (D + 2) := by
      have h1' : (n : ℝ) + (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      have h2' : (n : ℝ) ^ D ≤ ((n : ℝ) + 1) ^ D := pow_le_pow_left₀ hnR.le (by linarith) D
      have := mul_le_mul h1' h2' (by positivity) (by positivity)
      rw [show 2 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ D = 2 * ((n : ℝ) + 1) ^ (D + 2) by
        rw [mul_assoc, ← pow_add, add_comm 2 D]] at this
      exact this
    calc 2 * (((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ (n + 10) : ℕ) : ℝ)) * (n : ℝ) ^ D
        = 2 * ((((n : ℝ) + (n : ℝ) ^ 2) * (n : ℝ) ^ D) / ((2 ^ (n + 10) : ℕ) : ℝ)) := by ring
      _ ≤ 2 * ((2 * ((n : ℝ) + 1) ^ (D + 2)) / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity) h2w)
            (by norm_num)
      _ = 4 * (((n : ℝ) + 1) ^ (D + 2) / (2 : ℝ) ^ n) := by ring
      _ ≤ ε / 4 := hb1.le
  have hb : 8 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 32)) * (n : ℝ) ^ D ≤ ε / 4 := by
    set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 32
    have hx : 0 < x := by positivity
    have hexp_le : Real.exp (-x) ≤ (M_exp.factorial : ℝ) / x ^ M_exp := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity),
        one_mul, mul_comm]
      exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos M_exp))).mp
        (Real.pow_div_factorial_le_exp x hx.le M_exp)
    have hrew : (M_exp.factorial : ℝ) / x ^ M_exp * (n : ℝ) ^ D =
        (M_exp.factorial : ℝ) * 32 ^ M_exp *
          (n : ℝ) ^ ((D : ℝ) - (M_exp : ℝ) * ((1 : ℝ) / 2 - α₂)) := by
      dsimp only [x]
      rw [div_pow, div_div_eq_mul_div, ← Real.rpow_natCast ((n : ℝ) ^ _) M_exp,
        ← Real.rpow_mul hnR.le, mul_comm ((1 : ℝ) / 2 - α₂), ← Real.rpow_natCast (n : ℝ) D,
        div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hnR]
    have h1' : 8 * Real.exp (-x) * (n : ℝ) ^ D ≤
        8 * (M_exp.factorial : ℝ) * 32 ^ M_exp *
          (n : ℝ) ^ ((D : ℝ) - (M_exp : ℝ) * ((1 : ℝ) / 2 - α₂)) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 8))
        (pow_nonneg hnR.le D)
      rw [mul_assoc (8 : ℝ) ((M_exp.factorial : ℝ) / x ^ M_exp), hrew] at hmul
      linarith
    linarith
  linarith

/-- **Clique-Supported Indistinguishable Distribution** (`thm:main-clique`, `intro.tex:142-145`,
`applications.tex:89-97`): assuming `PlantedCliqueConjecture`, for every real $\alpha \in (0, 1/2)$
and every $D \in \mathbb{N}$, there is an explicit uniform strict PPT sampler (`IsPPTOn encUnary
encBits samp`) producing a distribution $\mathcal{P}_{\mathrm{clique}, n}$ over $n$-vertex graphs
such that:
1. For **every** $n \in \mathbb{N}$, every graph in the support of $\mathcal{P}_{\mathrm{clique},
n}$
   contains a clique of size at least $\lceil n^{1/2 - \alpha} \rceil$.
2. For every uniform strict PPT distinguisher $A$,
   $\mathrm{Adv}^{(\mathcal{P}_{\mathrm{clique}, n}, G(n, 1/2))}(A) = o(n^{-D})$. -/
theorem thm_main_clique (hPC : PlantedCliqueConjecture)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (D : ℕ) :
    ∃ (samp : ℕ → ProbComp (List Bool)) (P_clique : (n : ℕ) → PMF (GraphBits n)),
      IsPPTOn encUnary encBits samp ∧
      (∀ n, ProbComp.eval (samp n) = (P_clique n).map (encodeGraphBits n)) ∧
      (∀ n : ℕ, ∀ G ∈ (P_clique n).support,
        hasCliqueOfSize n G (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 - α)))) ∧
      (∀ (A : Cslib.Crypto.Distinguisher), IsPPT encBool A →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          algAdv (P_clique n) (erdosRenyi n) (runDistinguisher A n) ≤
            ε * (n : ℝ) ^ (-(D : ℝ))) := by
  -- Choose three rationals `0 < α₁ < α₂ < α_k < α < 1/2`.
  obtain ⟨a₁, b₁, ha₁, hb₁, hα₁_lo, hα₁_hi⟩ := exists_rat_div_between le_rfl hα0
  let α₁ : ℝ := (a₁ : ℝ) / (b₁ : ℝ)
  obtain ⟨a₂, b₂, ha₂, hb₂, hα₂_lo, hα₂_hi⟩ := exists_rat_div_between hα₁_lo.le hα₁_hi
  let α₂ : ℝ := (a₂ : ℝ) / (b₂ : ℝ)
  obtain ⟨a_k, b_k, ha_k, hb_k, hαk_lo, hαk_hi⟩ :=
    exists_rat_div_between (hα₁_lo.trans hα₂_lo).le hα₂_hi
  let α_k : ℝ := (a_k : ℝ) / (b_k : ℝ)
  have hα₁0 : 0 < α₁ := hα₁_lo
  have hα₁₂ : α₁ < α₂ := hα₂_lo
  have hα₂k : α₂ < α_k := hαk_lo
  have hαkα : α_k < α := hαk_hi
  have hα₂1 : α₂ < 1 / 2 := (hα₂k.trans hαkα).trans hα1
  have hαk1 : α_k < 1 / 2 := hαkα.trans hα1
  have hab₁ : 2 * a₁ < b₁ := by
    have : (a₁ : ℝ) / (b₁ : ℝ) < 1 / 2 := (hα₁₂.trans hα₂1)
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hb₁) (by norm_num)] at this
    have hnat : a₁ * 2 < 1 * b₁ := by exact_mod_cast this
    omega
  have hab_k : 2 * a_k < b_k := by
    have : (a_k : ℝ) / (b_k : ℝ) < 1 / 2 := hαk1
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hb_k) (by norm_num)] at this
    have hnat : a_k * 2 < 1 * b_k := by exact_mod_cast this
    omega
  -- Rational retention exponent `α₂ - α₁ = (a₂ * b₁ - a₁ * b₂) / (b₁ * b₂)`.
  have hcross : a₁ * b₂ < a₂ * b₁ := by
    have hlt : (a₁ : ℝ) / (b₁ : ℝ) < (a₂ : ℝ) / (b₂ : ℝ) := hα₁₂
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hb₁) (Nat.cast_pos.mpr hb₂)] at hlt
    exact_mod_cast hlt
  let a_p : ℕ := a₂ * b₁ - a₁ * b₂
  let b_p : ℕ := b₁ * b₂
  have ha_p : 0 < a_p := Nat.sub_pos_of_lt hcross
  have hb_p : 0 < b_p := Nat.mul_pos hb₁ hb₂
  have hp_exp_eq : -((a_p : ℝ) / (b_p : ℝ)) = α₁ - α₂ := by
    dsimp only [a_p, b_p, α₁, α₂]
    rw [Nat.cast_sub hcross.le]
    push_cast
    field_simp [(Nat.cast_pos.mpr hb₁).ne', (Nat.cast_pos.mpr hb₂).ne']
    ring
  -- Choose degree `d ≥ 1` so `(α₂ - α₁) * √d > D + 1`.
  let d : ℕ := Nat.ceil ((((D : ℝ) + 2) / (α₂ - α₁)) ^ 2) + 1
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hsqrt_d : (D : ℝ) + 2 < (α₂ - α₁) * Real.sqrt (d : ℝ) := by
    have h1 : (((D : ℝ) + 2) / (α₂ - α₁)) ^ 2 < (d : ℝ) := by
      have hc := Nat.le_ceil ((((D : ℝ) + 2) / (α₂ - α₁)) ^ 2)
      push_cast [d]; linarith
    have h2 : ((D : ℝ) + 2) / (α₂ - α₁) < Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ((D : ℝ) + 2) / (α₂ - α₁))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have h3 := (div_lt_iff₀ (sub_pos.mpr hα₁₂)).mp h2
    linarith only [h3]
  -- Polytime dyadic approximators for `q(n) = n^(-1/2 - α₁)` and `p(n) = n^(α₁ - α₂)`.
  obtain ⟨qNum, hqNum_pt, hqNum_err⟩ :=
    polyTimeApproximable_rpow_neg_div (b₁ + 2 * a₁) (2 * b₁) (by omega)
  obtain ⟨pNum, hpNum_pt, hpNum_err⟩ :=
    polyTimeApproximable_rpow_neg_div a_p b_p hb_p
  have hq_rpow (n : ℕ) : (n : ℝ) ^ (-((b₁ + 2 * a₁ : ℕ) : ℝ) / ((2 * b₁ : ℕ) : ℝ)) =
      (n : ℝ) ^ (-(1 / 2 : ℝ) - α₁) := by
    congr 1; dsimp only [α₁]; push_cast; field_simp [(Nat.cast_pos.mpr hb₁).ne']; ring
  have hp_rpow (n : ℕ) : (n : ℝ) ^ (-(a_p : ℝ) / (b_p : ℝ)) = (n : ℝ) ^ (α₁ - α₂) := by
    congr 1; rw [neg_div, hp_exp_eq]
  -- Explicit polynomial schedules for `pptHardcoreCliqueSampler`.
  let E_D : ℕ := D + 2
  let D_δ : ℕ → ℕ := fun n ↦ (n + 1) ^ E_D
  let wP : ℕ → ℕ := fun n ↦ 2 * n + 10
  let wCoin : ℕ → ℕ := fun n ↦ n + 10
  let K_rej : ℕ → ℕ := fun n ↦ 4 * (n + 10)
  let wRes : ℕ → ℕ := fun n ↦ n + 10
  let E_β : ℕ := 2 * d + E_D + 4
  let E_q := 2 * d
  let E_δ' := 3 * E_q + 3 * E_D + 2
  let E_M := 6 * E_q + E_β + E_δ' + 2
  let E_T := E_M + E_β + E_δ' + 4
  let E_S := E_q + E_T + E_M + E_β + E_δ' + 4
  let T : ℕ → ℕ := fun n ↦ (n + 1) ^ E_T
  let M_η : ℕ → ℕ := fun n ↦ (n + 1) ^ E_M
  let S : ℕ → ℕ := fun n ↦ (n + 1) ^ E_S
  -- Clique threshold `kMin n = min n (iroot (2 * b_k) (n ^ (b_k - 2 * a_k)))`.
  let kMin : ℕ → ℕ := fun n ↦ min n (iroot (2 * b_k) (n ^ (b_k - 2 * a_k)))
  have hkMin_le_n (n : ℕ) : kMin n ≤ n := min_le_left _ _
  have hkMin_pt : ComputableInPolyTime kMin encUnary encUnary := by
    have hpow : ComputableInPolyTime (fun n : ℕ ↦ n ^ (b_k - 2 * a_k)) encUnary encNat :=
      ComputableInPolyTime.binary_pow' ComputableInPolyTime.unary_to_binary
        (ComputableInPolyTime.const (b_k - 2 * a_k))
    have hroot : ComputableInPolyTime (fun n : ℕ ↦ iroot (2 * b_k) (n ^ (b_k - 2 * a_k)))
        encUnary encNat := (iroot_polyTime_binary (2 * b_k)).comp hpow
    have hmin_bin : ComputableInPolyTime kMin encUnary encNat := by
      have hcond : ComputableInPolyTime
          (fun n : ℕ ↦ decide (n ≤ iroot (2 * b_k) (n ^ (b_k - 2 * a_k)))) encUnary encBool :=
        ComputableInPolyTime.binary_le' ComputableInPolyTime.unary_to_binary hroot
      have hite := hcond.ite' ComputableInPolyTime.unary_to_binary hroot
      convert hite using 1
      funext n; dsimp only [kMin]
      by_cases h : n ≤ iroot (2 * b_k) (n ^ (b_k - 2 * a_k))
      · simp [h]
      · simp [h, le_of_not_ge h]
    exact ComputableInPolyTime.binary_to_unary_bounded hmin_bin ComputableInPolyTime.id' hkMin_le_n
  -- Prove that eventually all quantitative conditions of `eval_pptHardcoreSampler_props` and
  -- `eval_pptHardcoreCliqueSampler_props` hold simultaneously, giving threshold `N₀`.
  let c : ℝ := (9 : ℝ) ^ d
  have hc1 : 1 ≤ c := one_le_pow₀ (by norm_num)
  have hD_pos (n : ℕ) : 1 ≤ D_δ n := Nat.one_le_pow E_D (n + 1) (Nat.succ_pos n)
  have hbudget := sgd_budget_eventually_le d E_D E_β hD_pos (Eventually.of_forall fun _ ↦ le_rfl)
  have hpow2α₁ : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * α₁))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * α₁)).comp tendsto_natCast_atTop_atTop
  have hgood_ev : ∀ᶠ n : ℕ in atTop,
      ∃ (P_alg_sup : PMF ((Fin n → Bool) × GraphBits n)) (μ_clique : PMF (GraphBits n)),
        ProbComp.eval (pptHardcoreCliqueSampler d qNum pNum wP D_δ T S M_η wCoin K_rej wRes
            kMin n) = μ_clique.map (encodeGraphBits n) ∧
        (∀ G ∈ μ_clique.support, hasCliqueOfSize n G (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 - α)))) ∧
        relDensityLInf (P_alg_sup.map Prod.snd) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α₁))) ≤
          4 ∧
        familyAdv (P_alg_sup.map Prod.snd) (erdosRenyi n)
            (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
          1 / (D_δ n : ℝ) +
          2 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) *
            ((3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)) +
          (1 / ((n + 1 : ℝ) ^ E_β)) * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) ∧
        dist μ_clique
          (markovPushforward (permutedNoiseChain α₁ α₂ n) (P_alg_sup.map Prod.snd)) ≤
          ((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wRes n : ℕ) : ℝ) +
            4 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 32)) := by
    let C4 : ℝ := 8 + 4 * ∑ v ∈ Icc 3 (2 * (4 * d)), ((2 ^ (v.choose 2) : ℕ) : ℝ)
    have h4_small : ∀ᶠ n : ℕ in atTop, C4 * (n : ℝ) ^ (-(2 * α₁)) ≤ (1 / (8 * c)) ^ 2 := by
      have h0 : Tendsto (fun n : ℕ ↦ C4 * (n : ℝ) ^ (-(2 * α₁))) atTop (nhds 0) := by
        simpa using hpow2α₁.const_mul C4
      exact (h0.eventually (gt_mem_nhds (by positivity : 0 < (1 / (8 * c)) ^ 2))).mono
        fun _ h ↦ h.le
    have h4a_le1 : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ (-(2 * α₁)) ≤ 1 := by
      have h0 : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(2 * α₁))) atTop (nhds 0) := by
        simpa using hpow2α₁.const_mul (4 : ℝ)
      exact (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
    -- `kMin n ≥ ⌈n^(1/2 - α)⌉` and `kMin n ≤ n^(1/2 - α₂) / 8`.
    have hk_bounds : ∀ᶠ n : ℕ in atTop,
        Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ≤ kMin n ∧
        (kMin n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 8 := by
      have hgap1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - α_k)) atTop atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hαkα)).comp tendsto_natCast_atTop_atTop
      have hgap2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α_k - α₂)) atTop atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hα₂k)).comp tendsto_natCast_atTop_atTop
      have hgap3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2 - α)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < (1 : ℝ) / 2 - α)).comp tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 4, hgap1.eventually (eventually_ge_atTop 4),
        hgap2.eventually (eventually_ge_atTop 8), hgap3.eventually (eventually_ge_atTop 2)]
        with n hn h1 h2 h3
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      obtain ⟨rlo, rhi⟩ := iroot_spec (show 0 < 2 * b_k by omega) (n ^ (b_k - 2 * a_k))
      have hexp_k : ((b_k - 2 * a_k : ℕ) : ℝ) / ((2 * b_k : ℕ) : ℝ) = (1 : ℝ) / 2 - α_k := by
        rw [Nat.cast_sub hab_k.le]; dsimp only [α_k]; push_cast
        field_simp [(Nat.cast_pos.mpr hb_k).ne']
      have hr_upper : (iroot (2 * b_k) (n ^ (b_k - 2 * a_k)) : ℝ) ≤
          (n : ℝ) ^ ((1 : ℝ) / 2 - α_k) := by
        refine le_of_pow_le_pow_left₀ (by omega : 2 * b_k ≠ 0) (by positivity) ?_
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le, ← hexp_k,
          div_mul_cancel₀ _ (by positivity : ((2 * b_k : ℕ) : ℝ) ≠ 0), Real.rpow_natCast]
        exact_mod_cast rlo
      have hr_lower : (n : ℝ) ^ ((1 : ℝ) / 2 - α_k) - 1 ≤
          (iroot (2 * b_k) (n ^ (b_k - 2 * a_k)) : ℝ) := by
        have hlt : (n : ℝ) ^ ((1 : ℝ) / 2 - α_k) <
            (iroot (2 * b_k) (n ^ (b_k - 2 * a_k)) : ℝ) + 1 := by
          by_contra hge
          push Not at hge
          have hpow := pow_le_pow_left₀ (by positivity) hge (2 * b_k)
          rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le, ← hexp_k,
            div_mul_cancel₀ _ (by positivity : ((2 * b_k : ℕ) : ℝ) ≠ 0), Real.rpow_natCast] at hpow
          have hcast : ((n ^ (b_k - 2 * a_k) : ℕ) : ℝ) <
              (((iroot (2 * b_k) (n ^ (b_k - 2 * a_k)) + 1) ^ (2 * b_k) : ℕ) : ℝ) := by
            exact_mod_cast rhi
          push_cast at hcast
          linarith
        linarith
      have hroot_le_n : iroot (2 * b_k) (n ^ (b_k - 2 * a_k)) ≤ n := by
        have hleR : (iroot (2 * b_k) (n ^ (b_k - 2 * a_k)) : ℝ) ≤ (n : ℝ) :=
          hr_upper.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq
            (Real.rpow_one _))
        exact_mod_cast hleR
      have hkMin_eq : kMin n = iroot (2 * b_k) (n ^ (b_k - 2 * a_k)) := min_eq_right hroot_le_n
      constructor
      · rw [hkMin_eq, Nat.ceil_le]
        have hprod : (n : ℝ) ^ ((1 : ℝ) / 2 - α_k) =
            (n : ℝ) ^ ((1 : ℝ) / 2 - α) * (n : ℝ) ^ (α - α_k) := by
          rw [← Real.rpow_add hnR]; congr 1; ring
        have hge2 : 4 * (n : ℝ) ^ ((1 : ℝ) / 2 - α) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - α_k) := by
          rw [hprod]
          have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hnR.le ((1 : ℝ) / 2 - α))
          linarith
        linarith
      · rw [hkMin_eq]
        have hprod : (n : ℝ) ^ ((1 : ℝ) / 2 - α₂) =
            (n : ℝ) ^ ((1 : ℝ) / 2 - α_k) * (n : ℝ) ^ (α_k - α₂) := by
          rw [← Real.rpow_add hnR]; congr 1; ring
        have hge8 : 8 * (n : ℝ) ^ ((1 : ℝ) / 2 - α_k) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - α₂) := by
          rw [hprod]
          have := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hnR.le ((1 : ℝ) / 2 - α_k))
          linarith
        linarith
    -- Asymptotic bounds on `qApprox`, `pApprox`, `δ_eff ≤ ε₁`, and `14 c ε₁ + ... ≤ 1`.
    have hδ_le_ε : ∀ᶠ n : ℕ in atTop,
        1 / ((D_δ n : ℝ)) ≤ (n : ℝ) ^ (-(2 * α₁)) / 16 := by
      have hexp : 0 < 2 - 2 * α₁ := by linarith [hα₁₂.trans hα₂1]
      have h0 : Tendsto (fun n : ℕ ↦ 16 * (n : ℝ) ^ (-(2 - 2 * α₁))) atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul
          (16 : ℝ)
      filter_upwards [eventually_ge_atTop 2,
        h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
        with n hn hlt
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : 1 / (D_δ n : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : n ^ 2 ≤ (n + 1) ^ E_D :=
          (Nat.pow_le_pow_left (Nat.le_succ n) 2).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
        exact_mod_cast this
      have h2 : 1 / (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (-(2 * α₁)) / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg hnR.le (-(2 * α₁)))
        have h3 : 16 * (n : ℝ) ^ (-(2 - 2 * α₁)) = 16 / (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * α₁) := by
          rw [show -(2 - 2 * α₁) = -2 + 2 * α₁ by ring, Real.rpow_add hnR,
            show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnR.le,
            Real.rpow_natCast]; ring
        have h4 : (16 / (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * α₁)) * (n : ℝ) ^ (-(2 * α₁)) =
            16 / (n : ℝ) ^ 2 := by
          rw [mul_assoc, ← Real.rpow_add hnR, add_neg_cancel, Real.rpow_zero, mul_one]
        rw [h3, h4] at hmul
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mp hmul
        linarith
      exact h1.trans h2
    have hq_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ) - α₁)) atTop (nhds 0) := by
      convert ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 + α₁)).comp
        tendsto_natCast_atTop_atTop) using 1
      funext n; congr 1; ring
    have hp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α₁ - α₂)) atTop (nhds 0) := by
      convert ((tendsto_rpow_neg_atTop (sub_pos.mpr hα₁₂)).comp
        tendsto_natCast_atTop_atTop) using 1
      funext n; congr 1; ring
    let C₁ : ℝ := 8 + 4 * ∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ)
    have hε₁_small : ∀ᶠ n : ℕ in atTop,
        14 * c * Real.sqrt (C₁ * (n : ℝ) ^ (-(2 * α₁))) ≤ 1 / 4 := by
      have h0 : Tendsto (fun n : ℕ ↦ C₁ * (n : ℝ) ^ (-(2 * α₁))) atTop (nhds 0) := by
        simpa using hpow2α₁.const_mul C₁
      have hsq := ((Real.continuous_sqrt.tendsto 0).comp h0).const_mul (14 * c)
      rw [Real.sqrt_zero, mul_zero] at hsq
      exact (hsq.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
    have herr_small : ∀ᶠ n : ℕ in atTop,
        2 * ((3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)) +
          (1 / ((n + 1 : ℝ) ^ E_β)) * ((K_rej n : ℝ) + 1) ≤ 1 / 4 :=
      main_clique_err_small E_β (by dsimp only [E_β]; omega)
    filter_upwards [eventually_ge_atTop 16, hbudget, h4_small, h4a_le1, hk_bounds, hδ_le_ε,
      hq_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hp_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (tendsto_add_one_pow_div_two_pow 3).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hε₁_small, herr_small]
      with n hn hbud h4s h4a hkb hδε hq_half hp_half h2w3 hε₁s herrs
    have hq_close : |((min (2 ^ wP n) (qNum n (wP n)) : ℕ) : ℝ) / ((2 ^ wP n : ℕ) : ℝ) -
        (n : ℝ) ^ (-(1 / 2 : ℝ) - α₁)| ≤ 1 / ((2 ^ wP n : ℕ) : ℝ) := by
      have herr := hqNum_err n (wP n)
      dsimp only at herr
      rw [hq_rpow] at herr
      have h2w_cast : ((2 ^ wP n : ℕ) : ℝ) = (2 : ℝ) ^ wP n := by push_cast; rfl
      rw [h2w_cast]
      by_cases hle : qNum n (wP n) ≤ 2 ^ wP n
      · rw [Nat.min_eq_right hle]; exact herr
      · rw [Nat.min_eq_left (le_of_not_ge hle), h2w_cast,
          div_self (by positivity : (2 : ℝ) ^ wP n ≠ 0),
          abs_of_pos (by linarith only [hq_half])]
        have hgt : (1 : ℝ) < (qNum n (wP n) : ℝ) / (2 : ℝ) ^ wP n := by
          rw [one_lt_div (by positivity)]; exact_mod_cast lt_of_not_ge hle
        have hhi := (abs_le.mp herr).2
        linarith only [hgt, hhi]
    have hp_close : |((min (2 ^ wRes n) (pNum n (wRes n)) : ℕ) : ℝ) / ((2 ^ wRes n : ℕ) : ℝ) -
        (n : ℝ) ^ (α₁ - α₂)| ≤ 1 / ((2 ^ wRes n : ℕ) : ℝ) := by
      have herr := hpNum_err n (wRes n)
      dsimp only at herr
      rw [hp_rpow] at herr
      have h2w_cast : ((2 ^ wRes n : ℕ) : ℝ) = (2 : ℝ) ^ wRes n := by push_cast; rfl
      rw [h2w_cast]
      by_cases hle : pNum n (wRes n) ≤ 2 ^ wRes n
      · rw [Nat.min_eq_right hle]; exact herr
      · rw [Nat.min_eq_left (le_of_not_ge hle), h2w_cast,
          div_self (by positivity : (2 : ℝ) ^ wRes n ≠ 0),
          abs_of_pos (by linarith only [hp_half])]
        have hgt : (1 : ℝ) < (pNum n (wRes n) : ℝ) / (2 : ℝ) ^ wRes n := by
          rw [one_lt_div (by positivity)]; exact_mod_cast lt_of_not_ge hle
        have hhi := (abs_le.mp herr).2
        linarith only [hgt, hhi]
    exact main_clique_good_step hα₁0 hα₁₂ hα₂1 hd1 qNum pNum kMin hkMin_le_n hn hq_half hp_half
      h2w3 hq_close hp_close hkb hδε h4s h4a hε₁s herrs hbud
  -- Extract concrete threshold `N₀` from `hgood_ev`.
  rw [Filter.eventually_atTop] at hgood_ev
  obtain ⟨N₀, hN₀⟩ := hgood_ev
  -- Define final uniform strict PPT sampler `samp`: deterministic `K_n` for `n < N₀`,
  -- `pptHardcoreCliqueSampler` for `n ≥ N₀`.
  let baseSamp := pptHardcoreCliqueSampler d qNum pNum wP D_δ T S M_η wCoin K_rej wRes kMin
  let samp : ℕ → ProbComp (List Bool) := fun n ↦
    if n < N₀ then pure (detCliqueBits n n) else baseSamp n
  have hwP_pt : ComputableInPolyTime wP encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id')
      (ComputableInPolyTime.const 10)
  have hwCoin_pt : ComputableInPolyTime wCoin encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 10)
  have hK_pt : ComputableInPolyTime K_rej encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hwCoin_pt
  have hbase_ppt : IsPPTOn encUnary encBits baseSamp :=
    isPPTOn_pptHardcoreCliqueSampler d hqNum_pt hpNum_pt hwP_pt (unary_pow_succ_polyTime E_D)
      (unary_pow_succ_polyTime E_T) (binary_pow_succ_polyTime E_S)
      (binary_pow_succ_polyTime E_M) hwCoin_pt hK_pt hwCoin_pt hkMin_pt
      fun n ↦ Nat.one_le_pow E_M (n + 1) (Nat.succ_pos n)
  have hsamp_ppt : IsPPTOn encUnary encBits samp := by
    have hcond : ComputableInPolyTime (fun n : ℕ ↦ decide (n < N₀)) encUnary encBool :=
      ComputableInPolyTime.unary_lt.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const N₀))
    have hdet : IsPPTOn encUnary encBits (fun n : ℕ ↦ pure (detCliqueBits n n)) :=
      (detCliqueBits_polyTime.comp
        (ComputableInPolyTime.id'.prod ComputableInPolyTime.id')).isPPTOn
    exact IsPPTOn.ite hcond hdet hbase_ppt
  -- Package `P_clique n` and `P_alg n` for all `n : ℕ`.
  have hex_pair (n : ℕ) : ∃ (μ : PMF (GraphBits n)) (P_alg : PMF (GraphBits n)),
      ProbComp.eval (samp n) = μ.map (encodeGraphBits n) ∧
      (∀ G ∈ μ.support, hasCliqueOfSize n G (Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 - α)))) ∧
      (N₀ ≤ n →
        relDensityLInf P_alg (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α₁))) ≤ 4 ∧
        familyAdv P_alg (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
          1 / (D_δ n : ℝ) +
          2 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) *
            ((3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)) +
          (1 / ((n + 1 : ℝ) ^ E_β)) * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) ∧
        dist μ (markovPushforward (permutedNoiseChain α₁ α₂ n) P_alg) ≤
          ((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wRes n : ℕ) : ℝ) +
            4 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 32))) := by
    by_cases hlt : n < N₀
    · refine ⟨PMF.pure (detCliqueGraph n n), erdosRenyi n, ?_, ?_,
      fun hge ↦ absurd hlt (not_lt.mpr hge)⟩
      · simp [samp, hlt, ProbComp.eval_pure, PMF.pure_map, detCliqueBits_encodeGraphBits]
      · intro G hG
        rw [PMF.mem_support_pure_iff] at hG
        subst hG
        have hceil_le : Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 2 - α)) ≤ n := by
          rw [Nat.ceil_le]
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · rw [Nat.cast_zero, Real.zero_rpow (by linarith : (1 : ℝ) / 2 - α ≠ 0)]
          · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
            exact (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans_eq (Real.rpow_one _)
        obtain ⟨S_c, hSc, hSclq⟩ := hasCliqueOfSize_detCliqueGraph (le_rfl : n ≤ n)
        exact ⟨S_c, hceil_le.trans hSc, hSclq⟩
    · have hge : N₀ ≤ n := not_lt.mp hlt
      obtain ⟨P_alg_sup, μ_clique, heval, hsupp, hdens, hadv, hdist⟩ := hN₀ n hge
      refine ⟨μ_clique, P_alg_sup.map Prod.snd, ?_, hsupp, fun _ ↦ ⟨hdens, hadv, hdist⟩⟩
      simpa [samp, hlt, baseSamp] using heval
  choose P_clique P_alg hP_eval hP_supp hP_large using hex_pair
  refine ⟨samp, P_clique, hsamp_ppt, hP_eval, hP_supp, ?_⟩
  -- Indistinguishability `algAdv (P_clique n) (erdosRenyi n) A = o(n^{-D})`.
  intro A hA ε hε
  obtain ⟨C_p, hC_p0, hPert⟩ := thm_perturbation hPC hα₁0 hα₁₂ hα₂1 d P_alg A hA
  have hterm_pert : ∀ᶠ n : ℕ in atTop,
      4 * C_p * (n : ℝ) ^ (-((α₂ - α₁) * Real.sqrt (d : ℝ))) ≤
        (ε / 4) * (n : ℝ) ^ (-(D : ℝ)) := by
    have hexp : 0 < (α₂ - α₁) * Real.sqrt (d : ℝ) - (D : ℝ) := by linarith
    have h0 : Tendsto (fun n : ℕ ↦ 4 * C_p * (n : ℝ) ^ (-((α₂ - α₁) * Real.sqrt (d : ℝ) - (D : ℝ))))
        atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul
        (4 * C_p)
    filter_upwards [eventually_ge_atTop 2, h0.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))]
      with n hn hlt
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsplit : (n : ℝ) ^ (-((α₂ - α₁) * Real.sqrt (d : ℝ))) =
        (n : ℝ) ^ (-((α₂ - α₁) * Real.sqrt (d : ℝ) - (D : ℝ))) * (n : ℝ) ^ (-(D : ℝ)) := by
      rw [← Real.rpow_add hnR]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg hnR.le _)
  have hterm_lowdeg : ∀ᶠ n : ℕ in atTop,
      1 / (D_δ n : ℝ) +
        2 * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) *
          ((3 / 4 : ℝ) ^ K_rej n + 8 / ((2 ^ wCoin n : ℕ) : ℝ)) +
        (1 / ((n + 1 : ℝ) ^ E_β)) * (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) ≤
      (ε / 4) * (n : ℝ) ^ (-(D : ℝ)) :=
    main_clique_lowdeg_term d D hε
  have hterm_tv : ∀ᶠ n : ℕ in atTop,
      2 * (((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wRes n : ℕ) : ℝ) +
        4 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 2 - α₂) / 32))) ≤
      (ε / 2) * (n : ℝ) ^ (-(D : ℝ)) :=
    main_clique_tv_term D hα₂1 hε
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 2, hPert, hterm_pert, hterm_lowdeg,
    hterm_tv] with n hnN hn2 hpert hp_s hld_s htv_s
  obtain ⟨hdens4, hadv_alg, hdist_c⟩ := hP_large n hnN
  -- Triangle inequality from `P_clique n` to `markovPushforward M (P_alg n)`.
  have hadv_tv : algAdv (P_clique n) (erdosRenyi n) (runDistinguisher A n) ≤
      algAdv (markovPushforward (permutedNoiseChain α₁ α₂ n) (P_alg n)) (erdosRenyi n)
        (runDistinguisher A n) +
      2 * dist (P_clique n) (markovPushforward (permutedNoiseChain α₁ α₂ n) (P_alg n)) := by
    have hdiff : |expectPMF (P_clique n) (testExpectation (runDistinguisher A n)) -
          expectPMF (markovPushforward (permutedNoiseChain α₁ α₂ n) (P_alg n))
            (testExpectation (runDistinguisher A n))| ≤
        2 * dist (P_clique n) (markovPushforward (permutedNoiseChain α₁ α₂ n) (P_alg n)) := by
      simpa using abs_expectPMF_sub_le_dist (P_clique n)
        (markovPushforward (permutedNoiseChain α₁ α₂ n) (P_alg n))
        (testExpectation (runDistinguisher A n)) (B := 1)
        (abs_testExpectation_le_one (runDistinguisher A n))
    have htri := abs_sub_le
      (expectPMF (P_clique n) (testExpectation (runDistinguisher A n)))
      (expectPMF (markovPushforward (permutedNoiseChain α₁ α₂ n) (P_alg n))
        (testExpectation (runDistinguisher A n)))
      (expectPMF (erdosRenyi n) (testExpectation (runDistinguisher A n)))
    simp only [algAdv_eq_abs] at htri ⊢
    linarith
  -- Data processing for `familyAdv` under `permutedNoiseChain α₁ α₂ n`.
  have hdp : familyAdv (markovPushforward (permutedNoiseChain α₁ α₂ n) (P_alg n)) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
      familyAdv (P_alg n) (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) :=
    familyAdv_markovPushforward_permutedVertexResample_le n d _ _ (P_alg n)
  have hpert_term : C_p * (n : ℝ) ^ (-((α₂ - α₁) * Real.sqrt (d : ℝ))) *
        relDensityLInf (P_alg n) (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α₁))) ≤
      4 * C_p * (n : ℝ) ^ (-((α₂ - α₁) * Real.sqrt (d : ℝ))) := by
    have := mul_le_mul_of_nonneg_left hdens4
      (by positivity : 0 ≤ C_p * (n : ℝ) ^ (-((α₂ - α₁) * Real.sqrt (d : ℝ))))
    linarith
  linarith

end MainClique

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuity

/-- Helper summing a real function over the 4 elements of `Fin 2 → Bool`. -/
private theorem sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, f x =
      f (fun _ ↦ true) + f (fun _ ↦ false) + f (fun i ↦ decide (i = 0)) +
        f (fun i ↦ decide (i = 1)) := by
  have hcard : (univ : Finset (Fin 2 → Bool)) =
      {fun _ ↦ true, fun _ ↦ false, fun i ↦ decide (i = 0), fun i ↦ decide (i = 1)} := by
    ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    cases h0 : x 0 <;> cases h1 : x 1
    · right; left; funext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; funext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
    · left; funext i; fin_cases i <;> simp [h0, h1]
  rw [hcard, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

/-- Lazy independent resampling chain on `Fin 2 → Bool` with retention `1 / 2`. -/
private noncomputable def nonvac1LazyChain : MarkovChain (Fin 2 → Bool) :=
  ⟨fun x ↦
    let stepFun (y : Fin 2 → Bool) : ℝ := (if y = x then (1 / 2 : ℝ) else 0) + 1 / 8
    ⟨fun y ↦ ENNReal.ofReal (stepFun y), by
      have hnn (y : Fin 2 → Bool) : 0 ≤ stepFun y := by
        dsimp only [stepFun]; split_ifs <;> norm_num
      have hsum : ∑ y : Fin 2 → Bool, stepFun y = 1 := by
        simp only [stepFun, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, sum_const,
          card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        norm_num
      have h1 := hasSum_fintype (fun y : Fin 2 → Bool ↦ ENNReal.ofReal (stepFun y))
      rwa [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hnn y), hsum, ENNReal.ofReal_one] at h1⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `general_1_amplification`:
on the 4-element hypercube `Fin 2 → Bool` with uniform `N`, lazy single-bit flip chain `M`
(eigenvalues `1, 1/2, 1/2, 0`), non-trivial 3-dimensional subspace `V = lowDegree ℝ (Fin 2) 1`,
and `P ≠ N`, `P' ≠ P`, all hypotheses of `general_1_amplification` are jointly satisfied. -/
theorem nonvacuity_general_1_amplification :
    ∃ (P N P' : PMF (Fin 2 → Bool)) (M : MarkovChain (Fin 2 → Bool))
      (V : Submodule ℝ ((Fin 2 → Bool) → ℝ)) (q ε γ : ℝ)
      (_hV : TractableBasis N V q),
      M.IsReversible N ∧
      (∀ x, N x ≠ 0) ∧
      1 ≤ q ∧ 0 < ε ∧ 0 < γ ∧ γ ≤ 1 ∧
      eigenspaceAbsGt M ε ≤ V ∧
      (∀ g : (Fin 2 → Bool) → ℝ,
        ε * l2NormPMF (markovPushforward M P) g ≤ l2NormPMF P (noiseOp M g) →
        IsAnticoncentrated P (noiseOp M g) γ (1 / 10)) ∧
      P'.support ⊆ P.support ∧
      P ≠ N ∧ P' ≠ P ∧ Module.finrank ℝ V = 3 := by
  let N : PMF (Fin 2 → Bool) := PMF.uniformOfFintype (Fin 2 → Bool)
  -- Non-uniform `P` with full support (`P (false, false) = 1/8`, `P (true, true) = 3/8`,
  -- `P (false, true) = P (true, false) = 1/4`).
  let wP : (Fin 2 → Bool) → ℝ := fun x ↦
    if x 0 = true ∧ x 1 = true then 3 / 8
    else if x 0 = false ∧ x 1 = false then 1 / 8
    else 1 / 4
  have hwP_pos (x : Fin 2 → Bool) : 0 < wP x := by
    dsimp only [wP]; split_ifs <;> norm_num
  have hwP_sum : ∑ x : Fin 2 → Bool, wP x = 1 := by
    rw [sum_fin2_bool]; dsimp only [wP]; norm_num
  let P : PMF (Fin 2 → Bool) := ⟨fun x ↦ ENNReal.ofReal (wP x), by
    have h1 := hasSum_fintype (fun x : Fin 2 → Bool ↦ ENNReal.ofReal (wP x))
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (hwP_pos x).le), hwP_sum,
      ENNReal.ofReal_one] at h1⟩
  have hP_toReal (x : Fin 2 → Bool) : (P x).toReal = wP x := ENNReal.toReal_ofReal (hwP_pos x).le
  have hN_toReal (x : Fin 2 → Bool) : (N x).toReal = 1 / 4 := by
    simp [N, PMF.uniformOfFintype_apply]
  let P' : PMF (Fin 2 → Bool) := N
  let M : MarkovChain (Fin 2 → Bool) := nonvac1LazyChain
  -- Orthonormal degree-`≤ 1` basis `b : Fin 3 → (Fin 2 → Bool) → ℝ`.
  let b : Fin 3 → (Fin 2 → Bool) → ℝ
    | ⟨0, _⟩ => fun _ ↦ 1
    | ⟨1, _⟩ => fun x ↦ signOfBool (x 0)
    | ⟨2, _⟩ => fun x ↦ signOfBool (x 1)
  let V : Submodule ℝ ((Fin 2 → Bool) → ℝ) := Submodule.span ℝ (Set.range b)
  have horth : IsOrthonormalPMF N b := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;>
        simp [innerPMF_eq_expectPMF, expectPMF_eq_sum, N, PMF.uniformOfFintype_apply, sum_fin2_bool,
          b, signOfBool_eq_ite] <;>
        norm_num
    · fin_cases i <;> fin_cases j <;> simp_all [innerPMF_eq_expectPMF, expectPMF_eq_sum, N,
        PMF.uniformOfFintype_apply, sum_fin2_bool, b, signOfBool_eq_ite]
  have hV : TractableBasis N V 4 :=
    { dim := 2
      dim_le := by norm_num
      basis := b
      basis_zero := rfl
      orthonormal := horth
      span_eq := rfl
      smooth := fun f _ ↦ by
        refine (lInfNorm_le_iff (mul_nonneg (by norm_num) (l2NormPMF_nonneg N f))).mpr fun x ↦ ?_
        have h1 : (N x).toReal * f x ^ 2 ≤ expectPMF N (fun y ↦ f y ^ 2) :=
          single_le_sum (f := fun y ↦ (N y).toReal * f y ^ 2)
            (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (mem_univ x)
        rw [hN_toReal x, ← l2NormPMF_sq] at h1
        refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (l2NormPMF_nonneg N f))
        rw [sq_abs, mul_pow]
        nlinarith [sq_nonneg (l2NormPMF N f)] }
  have hM_rev : M.IsReversible N := by
    intro x y
    have hNx : N x = N y := by simp [N, PMF.uniformOfFintype_apply]
    have hMs : M.step x y = M.step y x := by
      change ENNReal.ofReal ((if y = x then (1 / 2 : ℝ) else 0) + 1 / 8) =
        ENNReal.ofReal ((if x = y then (1 / 2 : ℝ) else 0) + 1 / 8)
      by_cases h : y = x
      · subst h; rfl
      · simp [h, Ne.symm h]
    rw [hNx, hMs]
  have hM_op (f : (Fin 2 → Bool) → ℝ) (x : Fin 2 → Bool) :
      noiseOp M f x = (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * expectPMF N f := by
    rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum, expectPMF_eq_sum,
      expectPMF_eq_sum]
    have hstep (y : Fin 2 → Bool) :
        (M.step x y).toReal = (if y = x then (1 / 2 : ℝ) else 0) + 1 / 8 :=
      ENNReal.toReal_ofReal (by dsimp only; split_ifs <;> norm_num)
    simp only [hstep, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ↓reduceIte, hN_toReal]
    rw [mul_sum]
    congr 1
    exact sum_congr rfl fun y _ ↦ by ring
  refine ⟨P, N, P', M, V, 4, 3 / 4, 1 / 8, hV, hM_rev, fun x ↦ by simp [N], by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `eigenspaceAbsGt M (3 / 4) ≤ V`: only eigenvalue with `|μ| > 3/4` is `1` (constants).
    rw [eigenspaceAbsGt_eq_span, Submodule.span_le]
    rintro f ⟨μ, hμ, hf⟩
    have hval (x : Fin 2 → Bool) : (μ - 1 / 2) * f x = (1 / 2 : ℝ) * expectPMF N f := by
      have hx := congrFun hf x
      rw [hM_op] at hx
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      linarith
    have hne : μ - 1 / 2 ≠ 0 := by
      intro h0
      have : μ = 1 / 2 := by linarith
      rw [this, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hμ
      linarith
    have hconst : f = ((1 / 2 * expectPMF N f) / (μ - 1 / 2)) • b 0 := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, b, mul_one]
      rw [eq_div_iff hne, mul_comm]; exact hval x
    rw [hconst]
    exact Submodule.smul_mem V _ (Submodule.subset_span ⟨0, rfl⟩)
  · -- Every function on a 4-point space with `P x ≥ 1/8` is `(1/8, 1/10)`-anticoncentrated!
    intro g _
    rw [isAnticoncentrated_iff]
    set h := noiseOp M g
    have hex : ∃ x₀ : Fin 2 → Bool, l2NormPMF P h ≤ |h x₀| := by
      by_contra hall
      push Not at hall
      have hsq : expectPMF P (fun x ↦ h x ^ 2) < l2NormPMF P h ^ 2 := by
        rw [expectPMF_eq_sum]
        have hlt (x : Fin 2 →
          Bool) : (P x).toReal * h x ^ 2 < (P x).toReal * l2NormPMF P h ^ 2 := by
          refine mul_lt_mul_of_pos_left ?_ (ENNReal.toReal_pos
            (ENNReal.ofReal_pos.mpr (hwP_pos x)).ne' (P.apply_ne_top x))
          rw [← sq_abs (h x)]
          exact pow_lt_pow_left₀ (hall x) (abs_nonneg _) (by decide)
        calc ∑ x, (P x).toReal * h x ^ 2
            < ∑ x, (P x).toReal * l2NormPMF P h ^ 2 :=
              sum_lt_sum_of_nonempty univ_nonempty fun x _ ↦ hlt x
          _ = l2NormPMF P h ^ 2 := by rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      rw [l2NormPMF_sq] at hsq
      exact lt_irrefl _ hsq
    obtain ⟨x₀, hx₀⟩ := hex
    have hsub : ({x₀} : Set (Fin 2 → Bool)) ⊆ {x | (1 / 10 : ℝ) * l2NormPMF P h ≤ |h x|} := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, Set.mem_ofPred_eq]
      exact (mul_le_of_le_one_left (l2NormPMF_nonneg P h) (by norm_num)).trans hx₀
    have hsingle : (1 / 8 : ℝ) ≤ (P.toOuterMeasure ({x₀} : Set (Fin 2 → Bool))).toReal := by
      rw [PMF.toOuterMeasure_apply_singleton]
      change (1 / 8 : ℝ) ≤ (ENNReal.ofReal (wP x₀)).toReal
      rw [ENNReal.toReal_ofReal (hwP_pos x₀).le]
      dsimp only [wP]; split_ifs <;> norm_num
    exact hsingle.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono P hsub)
  · intro x _; exact (PMF.mem_support_iff P x).mpr (ENNReal.ofReal_pos.mpr (hwP_pos x)).ne'
  · intro heq
    have h1 := congrArg (fun ν : PMF (Fin 2 → Bool) ↦ (ν (fun _ ↦ true)).toReal) heq
    rw [hP_toReal, hN_toReal] at h1
    dsimp only [wP] at h1
    norm_num at h1
  · intro heq
    have h1 := congrArg (fun ν : PMF (Fin 2 → Bool) ↦ (ν (fun _ ↦ true)).toReal) heq
    change (N (fun _ ↦ true)).toReal = (P (fun _ ↦ true)).toReal at h1
    rw [hP_toReal, hN_toReal] at h1
    dsimp only [wP] at h1
    norm_num at h1
  · have hlin : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : innerPMF N (∑ j : Fin 3, g j • b j) (b i) = 0 := by
        rw [hg]; simp [innerPMF_eq_expectPMF]
      have hexp : innerPMF N (∑ j : Fin 3, g j • b j) (b i) = g i := by
        rw [Fin.sum_univ_three]
        have ha : innerPMF N (g 0 • b 0 + g 1 • b 1 + g 2 • b 2) (b i) =
            g 0 * innerPMF N (b 0) (b i) + g 1 * innerPMF N (b 1) (b i) +
            g 2 * innerPMF N (b 2) (b i) := by
          change innerPMF N (fun x ↦ g 0 * b 0 x + g 1 * b 1 x + g 2 * b 2 x) (b i) = _
          simp only [innerPMF_add_left, innerPMF_const_mul_left]
        rw [ha]
        fin_cases i
        · simp [horth.1 0, horth.2 1 0 (by decide), horth.2 2 0 (by decide)]
        · simp [horth.1 1, horth.2 0 1 (by decide), horth.2 2 1 (by decide)]
        · simp [horth.1 2, horth.2 0 2 (by decide), horth.2 1 2 (by decide)]
      linarith
    have hb_fin : Module.finrank ℝ V = Fintype.card (Fin 3) := finrank_span_eq_card hlin
    simpa using hb_fin

/-- Unconditional non-degenerate joint-hypothesis witness for `general_2_hardcore` and
`general_2_exact_zero_moment_match`: on `Fin 2 → Bool` (`4` elements) with `V = lowDegree ℝ (Fin 2)
1` (`finrank = 3`), uniform `N`, and a genuinely non-uniform `P ≠ N`, all hypotheses (including
Bonami's `(4, 8)`-hypercontractivity with `c = 9` and `familyAdv P N (V^⊙4) ≤ 1 / (8 * c)`) hold. -/
theorem nonvacuity_general_2_hardcore :
    ∃ (P N : PMF (Fin 2 → Bool)) (V : Submodule ℝ ((Fin 2 → Bool) → ℝ)) (q c : ℝ)
      (_hV : TractableBasis N V q),
      P.support ⊆ N.support ∧
      1 ≤ q ∧ 1 ≤ c ∧
      (∀ f ∈ V, l8NormPMF N f ≤ c ^ ((1 : ℝ) / 4) * l4NormPMF N f) ∧
      familyAdv P N (pointwisePow V 4 : Set ((Fin 2 → Bool) → ℝ)) ≤ 1 / (8 * c) ∧
      P ≠ N := by
  classical
  let N : PMF (Fin 2 → Bool) := PMF.uniformOfFintype (Fin 2 → Bool)
  let δ : ℝ := 1 / 1000
  let wP : (Fin 2 → Bool) → ℝ := fun x ↦
    if x 0 = true ∧ x 1 = true then 1 / 4 + δ
    else if x 0 = false ∧ x 1 = false then 1 / 4 - δ
    else 1 / 4
  have hwP_pos (x : Fin 2 → Bool) : 0 < wP x := by dsimp only [wP, δ]; split_ifs <;> norm_num
  have hwP_sum : ∑ x : Fin 2 → Bool, wP x = 1 := by
    rw [sum_fin2_bool]; dsimp only [wP, δ]; norm_num
  let P : PMF (Fin 2 → Bool) := ⟨fun x ↦ ENNReal.ofReal (wP x), by
    rw [← ENNReal.ofReal_one, ← hwP_sum,
      ENNReal.ofReal_sum_of_nonneg fun x _ ↦ (hwP_pos x).le]
    exact hasSum_fintype _⟩
  have hP_toReal (x : Fin 2 → Bool) : (P x).toReal = wP x := ENNReal.toReal_ofReal (hwP_pos x).le
  have hN_toReal (x : Fin 2 → Bool) : (N x).toReal = 1 / 4 := by
    simp [N, PMF.uniformOfFintype_apply]
  let b : Fin 3 → (Fin 2 → Bool) → ℝ
    | ⟨0, _⟩ => fun _ ↦ 1
    | ⟨1, _⟩ => fun x ↦ signOfBool (x 0)
    | ⟨2, _⟩ => fun x ↦ signOfBool (x 1)
  let V : Submodule ℝ ((Fin 2 → Bool) → ℝ) := Cslib.BitString.lowDegree ℝ (Fin 2) 1
  have hb_mem (i : Fin 3) : b i ∈ V := by
    fin_cases i
    · exact Cslib.BitString.one_mem_lowDegree 1
    · have h : b 1 = ((2 : ℝ) • fun x ↦ Cslib.BitString.bitVal ℝ (x 0)) - 1 := by
        funext x
        change signOfBool (x 0) = 2 * Cslib.BitString.bitVal ℝ (x 0) - 1
        cases x 0 <;> norm_num [signOfBool_eq_ite, Cslib.BitString.bitVal]
      rw [h]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ 2 (Cslib.BitString.bitVal_mem_lowDegree (0 : Fin 2)))
        (Cslib.BitString.one_mem_lowDegree 1)
    · have h : b 2 = ((2 : ℝ) • fun x ↦ Cslib.BitString.bitVal ℝ (x 1)) - 1 := by
        funext x
        change signOfBool (x 1) = 2 * Cslib.BitString.bitVal ℝ (x 1) - 1
        cases x 1 <;> norm_num [signOfBool_eq_ite, Cslib.BitString.bitVal]
      rw [h]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ 2 (Cslib.BitString.bitVal_mem_lowDegree (1 : Fin 2)))
        (Cslib.BitString.one_mem_lowDegree 1)
  have horth : IsOrthonormalPMF N b := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;>
        simp [innerPMF_eq_expectPMF, expectPMF_eq_sum, N, PMF.uniformOfFintype_apply, sum_fin2_bool,
          b, signOfBool_eq_ite] <;>
        norm_num
    · fin_cases i <;> fin_cases j <;> simp_all [innerPMF_eq_expectPMF, expectPMF_eq_sum, N,
        PMF.uniformOfFintype_apply, sum_fin2_bool, b, signOfBool_eq_ite]
  have hspan : Submodule.span ℝ (Set.range b) = V := by
    refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hb_mem i)) ?_
    intro f hf
    -- Any function in `lowDegree ℝ (Fin 2) 1` is orthogonal to `x ↦ signOfBool (x 0) * signOfBool
    -- (x 1)`.
    have hchi11 : innerPMF N f (fun x ↦ signOfBool (x 0) * signOfBool (x 1)) = 0 := by
      have hgen (S : Finset (Fin 2)) (hS : S.card ≤ 1) :
          innerPMF N (Cslib.BitString.monomial ℝ S)
            (fun x ↦ signOfBool (x 0) * signOfBool (x 1)) = 0 := by
        have hcases : S = ∅ ∨ S = {0} ∨ S = {1} := by
          by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
          · exfalso
            have huniv : S = univ := by ext i; fin_cases i <;> simp [h0, h1]
            rw [huniv, card_univ, Fintype.card_fin] at hS; omega
          · right; left; ext i; fin_cases i <;> simp [h0, h1]
          · right; right; ext i; fin_cases i <;> simp [h0, h1]
          · left; ext i; fin_cases i <;> simp [h0, h1]
        rcases hcases with rfl | rfl | rfl <;>
          simp [innerPMF_eq_expectPMF, expectPMF_eq_sum, N, PMF.uniformOfFintype_apply,
            sum_fin2_bool,
            Cslib.BitString.monomial, Cslib.BitString.bitVal, signOfBool_eq_ite]
      dsimp only [V] at hf
      induction hf using Submodule.span_induction with
      | mem g hg => obtain ⟨S, hS, rfl⟩ := hg; exact hgen S hS
      | zero => simp [innerPMF_eq_expectPMF]
      | add x y _ _ hx hy =>
        change innerPMF N (fun t ↦ x t + y t) _ = 0
        rw [innerPMF_add_left, hx, hy, add_zero]
      | smul a x _ hx =>
        change innerPMF N (fun t ↦ a * x t) _ = 0
        rw [innerPMF_const_mul_left, hx, mul_zero]
    have hexp : f = innerPMF N f (b 0) • b 0 + innerPMF N f (b 1) • b 1 +
        innerPMF N f (b 2) • b 2 := by
      funext x
      have h1 : innerPMF N f (fun y ↦ signOfBool (y 0) * signOfBool (y 1)) = 0 := hchi11
      simp only [innerPMF_eq_expectPMF, expectPMF_eq_sum, N, PMF.uniformOfFintype_apply,
        sum_fin2_bool, b, signOfBool_eq_ite,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at h1 ⊢
      cases h0 : x 0 <;> cases h1' : x 1
      · have hx : x = fun _ ↦ false := funext fun i ↦ by fin_cases i <;> simp [h0, h1']
        rw [hx]; norm_num at h1 ⊢; linarith
      · have hx : x = fun i ↦ decide (i = 1) := funext fun i ↦ by fin_cases i <;> simp [h0, h1']
        rw [hx]; norm_num at h1 ⊢; linarith
      · have hx : x = fun i ↦ decide (i = 0) := funext fun i ↦ by fin_cases i <;> simp [h0, h1']
        rw [hx]; norm_num at h1 ⊢; linarith
      · have hx : x = fun _ ↦ true := funext fun i ↦ by fin_cases i <;> simp [h0, h1']
        rw [hx]; norm_num at h1 ⊢; linarith
    rw [hexp]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hV : TractableBasis N V 4 :=
    { dim := 2
      dim_le := by norm_num
      basis := b
      basis_zero := rfl
      orthonormal := horth
      span_eq := hspan
      smooth := fun f _ ↦ by
        refine (lInfNorm_le_iff (mul_nonneg (by norm_num) (l2NormPMF_nonneg N f))).mpr fun x ↦ ?_
        have h1 : (N x).toReal * f x ^ 2 ≤ expectPMF N (fun y ↦ f y ^ 2) :=
          single_le_sum (f := fun y ↦ (N y).toReal * f y ^ 2)
            (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (mem_univ x)
        rw [hN_toReal x, ← l2NormPMF_sq] at h1
        refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (l2NormPMF_nonneg N f))
        rw [sq_abs, mul_pow]; nlinarith [sq_nonneg (l2NormPMF N f)] }
  refine ⟨P, N, V, 4, 9, hV, fun x _ ↦ by simp [N], by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro f hf
    have h9 : (9 : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt 3 := by
      refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp ?_
      rw [← Real.rpow_natCast ((9 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        show (1 : ℝ) / 4 * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
        show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [h9]
    simpa [pow_one] using bonami_lemma_l8_l4 hf
  · -- Any `f` has `testAdv P N f ≤ ‖dP/dN - 1‖_{2,N} = √(4 * 2 * δ^2) < 1 / 72`!
    refine csSup_le ⟨testAdv P N 0, 0, (pointwisePow V 4).zero_mem, rfl⟩ ?_
    rintro _ ⟨f, _, rfl⟩
    rw [testAdv_eq_div]
    have hdiff : expectPMF P f - expectPMF N f =
        innerPMF N (fun x ↦ (P x).toReal / (N x).toReal - 1) f := by
      rw [innerPMF_eq_expectPMF, expectPMF_eq_sum, expectPMF_eq_sum, expectPMF_eq_sum,
        ← sum_sub_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      have hNne : (N x).toReal ≠ 0 := by rw [hN_toReal]; norm_num
      field_simp [hNne]
    by_cases h0 : l2NormPMF N f = 0
    · rw [h0, div_zero]; norm_num
    · have hpos : 0 < l2NormPMF N f := lt_of_le_of_ne (l2NormPMF_nonneg N f) (Ne.symm h0)
      have hcs : expectPMF P f - expectPMF N f ≤
          l2NormPMF N (fun x ↦ (P x).toReal / (N x).toReal - 1) * l2NormPMF N f := by
        rw [hdiff]; exact (le_abs_self _).trans (abs_innerPMF_le N _ f)
      have hnorm : l2NormPMF N (fun x ↦ (P x).toReal / (N x).toReal - 1) ≤ 1 / (8 * 9) := by
        refine le_of_sq_le_sq ?_ (by norm_num)
        rw [l2NormPMF_sq, expectPMF_eq_sum, sum_fin2_bool]
        simp_rw [hP_toReal, hN_toReal]
        dsimp only [wP, δ]
        norm_num
      exact (div_le_iff₀ hpos).mpr (hcs.trans (mul_le_mul_of_nonneg_right hnorm hpos.le))
  · intro heq
    have h1 := congrArg (fun ν : PMF (Fin 2 → Bool) ↦ (ν (fun _ ↦ true)).toReal) heq
    rw [hP_toReal, hN_toReal] at h1
    dsimp only [wP, δ] at h1
    norm_num at h1

/-- Unconditional non-degenerate joint-hypothesis witness for `lemma_planted_clique_hyp`:
for `n = 20`, `D = 1`, `q = 1 / 2`, `p = antiConst / 100`, and a genuinely non-constant
`S_20`-symmetric graph function `f`, all hypotheses of `lemma_planted_clique_hyp` hold jointly. -/
theorem nonvacuity_lemma_planted_clique_hyp :
    ∃ (n D : ℕ) (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
      (f : GraphBits n → ℝ),
      2 ≤ n ∧ 1 ≤ D ∧
      ((8 * D : ℕ) : ℝ) ≤ (n : ℝ) * min q (1 - q) ∧
      100 * p ^ (2 * D) ≤ antiConst ^ (D ^ 2) ∧
      p ^ D * l2NormPMF (plantedClique n (p * q) (mul_pos hp0 hq0).le
          ((mul_le_of_le_one_left hq0.le hp1.le).trans hq1.le)) f ≤
        l2NormPMF (plantedClique n q hq0.le hq1.le)
          (noiseOp (permutedVertexResample n p hp0.le hp1.le) f) ∧
      (∃ G₁ G₂ : GraphBits n, f G₁ ≠ f G₂) := by
  let p : ℝ := antiConst / 100
  have hp0 : 0 < p := by dsimp only [p]; linarith [antiConst_pos]
  have hp1 : p < 1 := by dsimp only [p]; linarith [antiConst_le_half, antiConst_pos]
  let e₀ : Edge 20 := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by decide⟩
  let f : GraphBits 20 → ℝ := fun G ↦ 1 + (1 / 100 : ℝ) * signOfBool (G e₀)
  refine ⟨20, 1, p, 1 / 2, hp0, hp1, by norm_num, by norm_num, f, by omega, by omega,
    by norm_num, ?_, ?_, ?_⟩
  · have ha : 0 < antiConst := antiConst_pos
    have ha1 : antiConst ≤ 1 / 2 := antiConst_le_half
    dsimp only [p]
    nlinarith
  · have hf_lo (G : GraphBits 20) : (99 / 100 : ℝ) ≤ f G := by
      dsimp only [f]; cases G e₀ <;> norm_num [signOfBool_eq_ite]
    have hf_hi (G : GraphBits 20) : f G ≤ 101 / 100 := by
      dsimp only [f]; cases G e₀ <;> norm_num [signOfBool_eq_ite]
    have hnorm_rhs : (99 / 100 : ℝ) ≤
        l2NormPMF (plantedClique 20 (1 / 2) (by norm_num) (by norm_num))
          (noiseOp (permutedVertexResample 20 p hp0.le hp1.le) f) := by
      refine le_of_sq_le_sq ?_ (l2NormPMF_nonneg _ _)
      rw [l2NormPMF_sq]
      calc (99 / 100 : ℝ) ^ 2
          = expectPMF (plantedClique 20 (1 / 2) (by norm_num) (by norm_num))
              (fun _ ↦ (99 / 100 : ℝ) ^ 2) := (expectPMF_const _ _).symm
        _ ≤ expectPMF (plantedClique 20 (1 / 2) (by norm_num) (by norm_num))
              (fun G ↦ noiseOp (permutedVertexResample 20 p hp0.le hp1.le) f G ^ 2) := by
            refine expectPMF_mono _ fun G ↦ ?_
            have hT_ge : (99 / 100 : ℝ) ≤
                noiseOp (permutedVertexResample 20 p hp0.le hp1.le) f G := by
              rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
              exact (expectPMF_const _ (99 / 100)).symm.trans_le (expectPMF_mono _ hf_lo)
            exact pow_le_pow_left₀ (by norm_num) hT_ge 2
    have hnorm_lhs : l2NormPMF (plantedClique 20 (p * (1 / 2)) (mul_pos hp0 (by norm_num)).le
        ((mul_le_of_le_one_left (by norm_num) hp1.le).trans (by norm_num))) f ≤
        101 / 100 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [l2NormPMF_sq]
      exact (expectPMF_mono _ fun G ↦ pow_le_pow_left₀ (by linarith [hf_lo G]) (hf_hi G) 2).trans_eq
        (expectPMF_const _ _)
    have hp_half : p ≤ 1 / 2 := by dsimp only [p]; linarith [antiConst_le_half, antiConst_pos]
    rw [pow_one]
    nlinarith [l2NormPMF_nonneg (plantedClique 20 (p * (1 / 2)) (mul_pos hp0 (by norm_num)).le
      ((mul_le_of_le_one_left (by norm_num) hp1.le).trans (by norm_num))) f]
  · refine ⟨fun _ ↦ true, fun _ ↦ false, ?_⟩
    simp [f, signOfBool_eq_ite]; norm_num

end NonVacuity

end Papers.arxiv_2505_01990
