module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23343.LocalLemma
public import Papers.arxiv_2511_23343.Parameters

import PaperLib.Analysis.Complex.WarschawskiApprox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.EquivFin
import Papers.arxiv_2511_23343.ApproxMethod
import Papers.arxiv_2511_23343.SmoothPowWeight
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Repaired Proposition 4.5 (`arXiv:2511.23343v1`, `\label{prop:gk}`)

Formalizes Proposition 4.5 (`\label{prop:gk}`) of Adi Glücksam and Leticia Pardo-Simón,
*"Simply Connected Wandering Domains of Small Order Entire Functions"* (`arXiv:2511.23343v1`),
under standard Lean axioms, handling the `φ_k 0 ≠ 0` normalization shift and providing both the
`log^3 / (2 * τ_k)` and tightened `log^3 / (4 * τ_k)` and `log^2 / (4 * τ_k)` derivative-error
variants for the inductive step.

## Main declarations

* `exists_prop_gk`: repaired Proposition 4.5 with `(ii_k)(b)` derivative error
  `< Real.log (τ k) ^ 3 / (2 * τ k)`.
* `exists_prop_gk_tight`: sharpened Proposition 4.5 with `(ii_k)(b)` derivative error
  `< Real.log (τ k) ^ 3 / (4 * τ k)`.
* `exists_prop_gk_log_sq`: quadratic-logarithm variant of Proposition 4.5 yielding
  `Real.log (τ k) ^ 2 / (4 * τ k)` under `8640 * 3 ^ k * log (log (τ (k + 1))) < log (τ k)`.
* `doubleExpScaleSeq_fast_log_tau`: verification of the fast-growth condition for
  `doubleExpScaleSeq k₁` whenever `k₁ ≥ 18`.

## Source correspondence

Formalizes Proposition 4.5 (`\label{prop:gk}`) and its quantitative derivative error estimates in
Section 4.3 Part 1 of `arXiv:2511.23343v1`.

## Formalization notes

* `\label{prop:gk}` (`\label{item:growth_k}`, `L994`): the growth bound in `(iii_k)` is
  `exp (log (τ (k + 1)) ^ 7) / r_k` (not `τ_k`; see `SmoothPowWeight`).
* `\label{prop:gk}` (`L1035–1071`): the normalization `φ_k(0) = 0` requires shifting by `c₀`, and
  the `(ii_k)(b)` target uses the conjugated derivative ratio `(deriv φ_k 0)⁻¹ * ‖deriv φ_k 0‖`.
-/

namespace Papers.arxiv_2511_23343

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Real Topology

public section

private lemma exp_two_gt_seven : (7 : ℝ) < Real.exp 2 := by
  have h1 := Real.exp_one_gt_d9; rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith

private lemma three_pow_le_log_tau {α : ℝ} {τ : ℕ → ℝ}
    (hτ : IsAdmissibleScaleSeq α τ) (he12 : Real.exp (Real.exp 12) < τ 1)
    {k : ℕ} (hk : 1 ≤ k) : 30000 * (3 : ℝ) ^ k ≤ Real.log (τ k) := by
  have hll1 := lt_log_log_of_exp_exp he12
  have hpow2 : ∀ m : ℕ, (2 : ℝ) ^ m * Real.log (Real.log (τ 1)) ≤
      Real.log (Real.log (τ (m + 1))) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hpos := lt_trans zero_lt_one (one_lt_log_log_tau hτ (by omega : 1 ≤ m + 2))
      have hc2 := ((isAdmissibleScaleSeq_iff α τ).1 hτ).2.2.2 (m + 1) (by omega)
      rw [div_le_iff₀ hpos] at hc2; rw [pow_succ']; linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n ↦ by
    induction n with | zero => norm_num | succ n _ => rw [pow_succ']; omega
  have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hnat m
  have hllk : 12 * ((m + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (τ (m + 1))) :=
    (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m] :
      12 * ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * Real.log (Real.log (τ 1))).trans (hpow2 m)
  have hexp_k : (Real.exp 12) ^ (m + 1) ≤ Real.log (τ (m + 1)) := by
    rw [← Real.exp_nat_mul, mul_comm ((m + 1 : ℕ) : ℝ) 12]
    exact (Real.exp_le_exp.mpr hllk).trans_eq (Real.exp_log (Real.log_pos (one_lt_tau hτ hk)))
  have he12_ge : (117649 : ℝ) ≤ Real.exp 12 := by
    rw [show (12 : ℝ) = ((6 : ℕ) : ℝ) * 2 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (117649 : ℝ) = 7 ^ 6).trans_le
      (pow_le_pow_left₀ (by norm_num) exp_two_gt_seven.le 6)
  have h1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 117649 / 3) (n := m)
  have h3_le : 30000 * (3 : ℝ) ^ (m + 1) ≤ (117649 : ℝ) ^ (m + 1) :=
    (by nlinarith only [pow_pos (by norm_num : (0 : ℝ) < 3) (m + 1), h1] :
      30000 * (3 : ℝ) ^ (m + 1) ≤ ((117649 / 3 : ℝ) * (117649 / 3 : ℝ) ^ m) *
        (3 : ℝ) ^ (m + 1)).trans_eq (by rw [← pow_succ', ← mul_pow]; norm_num)
  exact h3_le.trans ((pow_le_pow_left₀ (by norm_num) he12_ge (m + 1)).trans hexp_k)

private lemma prop_gk_err_bound {γ r τk1 : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4) (hr_gt1 : 1 < r) (hτk1_gt1 : 1 < τk1)
    (hγ_log : 2 * Real.log (Real.log τk1) ≤ 1 / γ)
    (hγ_up : 1 / γ ≤ 5 * Real.log (Real.log τk1))
    (hL_ge : 4800 + 960 * Real.log (324000 * localConstD + 1) ≤ Real.log τk1) :
    36 * localErrE1 (1 / 6) γ (τk1 / r) / γ *
        (localErrE2 (1 / 6) γ) ^ ((1 : ℝ) / 40) ≤ 1 / (4 * τk1 ^ 2) := by
  set L : ℝ := Real.log τk1; have hD_pos := lt_trans zero_lt_one one_lt_localConstD
  have hL_pos := Real.log_pos hτk1_gt1; have hτk1_pos : 0 < τk1 := by linarith
  have hL_ge4800 : 4800 ≤ L := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 324000 * localConstD + 1)]
  have hγ_pow : (1 / γ) ^ ((5 : ℝ) / 2) ≤ 125 * L ^ 3 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le ((one_le_div hγ_pos).mpr (by linarith : γ ≤ 1))
      (by norm_num : (5 : ℝ) / 2 ≤ (3 : ℕ)); rw [Real.rpow_natCast] at h1
    have hlogL := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith : L - 1 ≤ L)
    exact h1.trans ((pow_le_pow_left₀ (by positivity)
      (hγ_up.trans (by linarith only [hlogL] : 5 * Real.log L ≤ 5 * L)) 3).trans_eq (by ring))
  have hL3_le : L ^ 3 ≤ 6 * τk1 := by
    have hsum := (Finset.single_le_sum (f := fun i : ℕ ↦ L ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (show 3 < 4 by decide))).trans
      (Real.sum_le_exp_of_nonneg hL_pos.le 4)
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial], Real.exp_log hτk1_pos] at hsum
    linarith
  have hE1_le : 36 * localErrE1 (1 / 6) γ (τk1 / r) / γ ≤ 81000 * localConstD * τk1 ^ 2 := by
    rw [localErrE1_apply]
    have hden : γ ^ ((3 : ℝ) / 2) * γ = γ ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hγ_pos.ne']; norm_num
    have hsqrt6 : (1 / 3 : ℝ) ≤ Real.sqrt (1 / 6) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hfrac : 36 * localConstD * τk1 / (r * Real.sqrt (1 / 6)) ≤ 108 * localConstD * τk1 :=
      (div_le_iff₀ (by positivity)).mpr (by
        have hr_s : (1 / 3 : ℝ) ≤ r * Real.sqrt (1 / 6) := by nlinarith only [hr_gt1, hsqrt6]
        nlinarith only [hr_s, show 0 ≤ localConstD * τk1 by positivity])
    have hrew : 36 * (localConstD * (τk1 / r) / (γ ^ ((3 : ℝ) / 2) * Real.sqrt (1 / 6))) / γ =
        36 * localConstD * τk1 / (r * Real.sqrt (1 / 6)) * (1 / γ) ^ ((5 : ℝ) / 2) := by
      rw [one_div γ, Real.inv_rpow hγ_pos.le, ← hden]
      have hs : Real.sqrt (1 / 6) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hγ_pos.ne', hr_gt1.ne', (Real.rpow_pos_of_pos hγ_pos _).ne', hs]
    rw [hrew]; exact (mul_le_mul hfrac hγ_pow (by positivity) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL3_le (by positivity))
        (by positivity)).trans_eq (by ring))
  have hE2_le : (localErrE2 (1 / 6) γ) ^ ((1 : ℝ) / 40) ≤ Real.exp (-(L ^ 2 / 960)) := by
    rw [localErrE2_apply, ← Real.exp_mul]; apply Real.exp_le_exp.mpr
    have h1 : Real.exp (2 * Real.log L) = L ^ 2 := by
      rw [show (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num, Real.exp_nat_mul,
        Real.exp_log hL_pos]
    have hexp_inv : L ^ 2 / 2 ≤ Real.exp (1 / γ - 1 / 12) := by
      rw [show (1 / γ - 1 / 12 : ℝ) = -(1 / 12 : ℝ) + 1 / γ by ring, Real.exp_add, ← h1,
        div_eq_mul_inv, mul_comm (Real.exp (2 * Real.log L)) _]
      exact mul_le_mul (by linarith only [Real.add_one_le_exp (-(1 / 12 : ℝ))])
        (Real.exp_le_exp.mpr hγ_log) (Real.exp_pos _).le (Real.exp_pos _).le
    nlinarith only [hexp_inv]
  have hprod : 324000 * localConstD * τk1 ^ 4 ≤ Real.exp (L ^ 2 / 960) := by
    have h2 := mul_le_mul_of_nonneg_left (by linarith :
      5 + Real.log (324000 * localConstD + 1) ≤ L / 960) hL_pos.le
    have h3 := le_mul_of_one_le_left
      (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 324000 * localConstD + 1)) (by linarith : 1 ≤ L)
    have h4 : (324000 * localConstD + 1) * τk1 ^ 4 =
        Real.exp (Real.log (324000 * localConstD + 1) + 4 * L) := by
      rw [Real.exp_add, Real.exp_log (by linarith), show (4 : ℝ) * L = ((4 : ℕ) : ℝ) * L by
        norm_num, Real.exp_nat_mul, Real.exp_log hτk1_pos]
    exact (by gcongr; linarith : 324000 * localConstD * τk1 ^ 4 ≤
      (324000 * localConstD + 1) * τk1 ^ 4).trans (h4 ▸ Real.exp_le_exp.mpr (by
        linarith [h2, h3, show L * (L / 960) = L ^ 2 / 960 by ring]))
  refine (mul_le_mul hE1_le hE2_le (by rw [localErrE2_apply]; positivity)
    (by positivity)).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith [show 81000 * localConstD * τk1 ^ 2 * (4 * τk1 ^ 2) = 324000 * localConstD * τk1 ^ 4
    by ring]

private lemma prop_gk_growth_bound {r τk τk1 γ : ℝ}
    (hr_gt1 : 1 < r) (hr_lt2 : r < 2) (hτk_gt1 : 1 < τk) (hτk_le : τk ≤ τk1)
    (hγ_up : 1 / γ ≤ 5 * Real.log (Real.log τk1))
    (hL_ge : max 10 ((40 * localConstD) ^ 2) ≤ Real.log τk1) :
    r * (τk1 / r + τk ^ (localConstD / γ * Real.exp (1 / γ))) < Real.exp (Real.log τk1 ^ 7) := by
  set L : ℝ := Real.log τk1; have hD_pos := lt_trans zero_lt_one one_lt_localConstD
  have hL10 := le_trans (le_max_left 10 _) hL_ge; have hL_pos : 0 < L := by linarith
  have hexp_le : Real.exp (1 / γ) ≤ L ^ 5 := by
    have h1 := Real.exp_le_exp.mpr hγ_up
    rwa [show (5 : ℝ) * Real.log L = ((5 : ℕ) : ℝ) * Real.log L by norm_num,
      Real.exp_nat_mul, Real.exp_log hL_pos] at h1
  have hlogL_sqrt : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 := (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)).trans (sub_one_lt _).le
    have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
      (conv_lhs => rw [← Real.sq_sqrt hL_pos.le]); rw [Real.log_pow]; push_cast; ring
    linarith
  have h40D := (Real.le_sqrt (by positivity) hL_pos.le).mpr (le_trans (le_max_right _ _) hL_ge)
  have hD_div : localConstD / γ ≤ L / 4 := by
    have h2 : 10 * localConstD * Real.sqrt L ≤ (Real.sqrt L / 4) * Real.sqrt L := by
      gcongr; linarith
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt hL_pos.le] at h2
    have h5D := (by nlinarith only [hD_pos, hlogL_sqrt] : 5 * localConstD * Real.log L ≤
      10 * localConstD * Real.sqrt L).trans h2
    nlinarith only [hD_pos, hγ_up, h5D, show localConstD / γ = localConstD * (1 / γ) by ring]
  have hpow_rpow :
      τk ^ (localConstD / γ * Real.exp (1 / γ)) ≤ Real.exp ((1 / 4 : ℝ) * L ^ 7) := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm (Real.log τk) _]
    exact Real.exp_le_exp.mpr <| (mul_le_mul (mul_le_mul hD_div hexp_le (Real.exp_pos _).le
      (by positivity)) (Real.log_le_log (by linarith) hτk_le) (Real.log_pos hτk_gt1).le
      (by positivity)).trans_eq (by ring : (L / 4 * L ^ 5) * L = (1 / 4 : ℝ) * L ^ 7)
  have hterm1 : τk1 < (1 / 2 : ℝ) * Real.exp (L ^ 7) := by
    have hp : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 2 ≤ 7)
    have h1 : 2 * τk1 < Real.exp (L + 1) := by
      rw [Real.exp_add, show τk1 = Real.exp L from (Real.exp_log (by linarith)).symm]
      exact (mul_lt_mul_of_pos_left (by linarith [Real.exp_one_gt_d9])
        (Real.exp_pos L)).trans_eq' (mul_comm _ _)
    linarith [Real.exp_lt_exp.mpr (by nlinarith only [hL10, hp] : L + 1 < L ^ 7)]
  have hterm2 :
      r * τk ^ (localConstD / γ * Real.exp (1 / γ)) < (1 / 2 : ℝ) * Real.exp (L ^ 7) := by
    have hL7 : (1 / 4 : ℝ) * L ^ 7 + 2 < L ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hL10 7; linarith
    have h1 := mul_le_mul hr_lt2.le hpow_rpow (by positivity) (by positivity)
    have h2 := mul_lt_mul_of_pos_right (by linarith [exp_two_gt_seven] : (4 : ℝ) < Real.exp 2)
      (Real.exp_pos ((1 / 4 : ℝ) * L ^ 7))
    rw [← Real.exp_add, add_comm 2 _] at h2; linarith [Real.exp_lt_exp.mpr hL7]
  rw [mul_add, mul_div_cancel₀ _ (by linarith : r ≠ 0)]; linarith

private lemma isSimplyConnected_unitBall_local : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
  have hcs : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  exact @SimplyConnectedSpace.ofContractible _ _ hcs

private lemma prop_gk_map_and_net {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) {k : ℕ} (hk : 1 ≤ k)
    {f_prev : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ (f_prev^[k]) (collarDomain U τ k))
    (hf_approx : ∀ z ∈ closure (collarDomain U τ k),
      ‖f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k)
    (hρ_lt : collarRadius τ 0 < riemannExtRadius U)
    (h3cube : (3 : ℝ) ^ k / τ k * Real.log (τ k) ^ 3 < collarRadius τ k)
    (hinj_fk : InjOn (f_prev^[k]) (midCollarDomain U τ k))
    (hgap_lo : collarRadius τ k / 5 ≤ scaleGap τ k)
    (hgap_hi : scaleGap τ k ≤ collarRadius τ k / 2)
    (hnet_sub : (boundaryNet U τ k : Set ℂ) ⊆ frontier (collarDomain U τ k))
    (hnet_sep : ∀ a₁ ∈ boundaryNet U τ k, ∀ a₂ ∈ boundaryNet U τ k, a₁ ≠ a₂ →
      (domainLipConst U) ^ 2 * midRadius τ k * collarRadius τ k ≤
        ‖riemannMapInv U a₁ - riemannMapInv U a₂‖)
    (hlogτk_gt20 : 20 < Real.log (τ k)) :
    let r_k := midRadius τ k; let γ_k := scaleGap τ k
    let c₀ := (f_prev^[k] 0 - (τ k : ℂ)) / (r_k : ℂ)
    let φ_k : ℂ → ℂ := fun z ↦
      (f_prev^[k] (riemannMapExt U ((r_k : ℂ) * z)) - (τ k : ℂ)) / (r_k : ℂ)
    let φt : ℂ → ℂ := fun z ↦ φ_k z - c₀; let Wt : Set ℂ := φt '' Metric.ball (0 : ℂ) 1
    let ε₀ : ℝ := (3 : ℝ) ^ k / (r_k * τ k); let ε : ℝ := 3 * ε₀
    let e := (boundaryNet U τ k).equivFin
    let a_loc : Fin (boundaryNet U τ k).card → ℂ :=
      fun n ↦ (f_prev^[k] (e.symm n).1 - (τ k : ℂ)) / (r_k : ℂ) - c₀
    DifferentiableOn ℂ φ_k (Metric.ball (0 : ℂ) ((1 + collarRadius τ k) / r_k)) ∧
    DifferentiableOn ℂ φt (Metric.ball (0 : ℂ) 1) ∧
    Set.BijOn φt (Metric.ball (0 : ℂ) 1) Wt ∧ IsOpen Wt ∧ IsSimplyConnected Wt ∧ φt 0 = 0 ∧
    ‖c₀‖ < ε₀ ∧ (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖φ_k z - z‖ < ε₀) ∧
    ε ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)) ∧ ε < 1 / 2 ∧
    frontier Wt ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) ∧
    3 * ε * Real.log (1 / ε) < (1 / 6) * γ_k ∧
    (∀ n, a_loc n ∈ Complex.openAnnulusAt 0 (1 + γ_k - ε) (1 + γ_k + ε)) ∧
    Pairwise fun m n ↦
      Disjoint (Metric.ball (a_loc m) (γ_k / 5)) (Metric.ball (a_loc n) (γ_k / 5)) := by
  intro r_k γ_k c₀ φ_k φt Wt ε₀ ε e a_loc
  have hτk_pos := lt_trans zero_lt_one (one_lt_tau hτ hk); have hρk_pos := collarRadius_pos hτ k
  have hrk_gt1 := one_lt_midRadius hτ k; have hrk_pos : 0 < r_k := by linarith
  have hrkC : (r_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrk_pos.ne'
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hdiv_ε₀ : ∀ x : ℝ, x < (3 : ℝ) ^ k / τ k → x / r_k < ε₀ := fun x hx ↦
    (div_lt_iff₀ hrk_pos).mpr (hx.trans_eq (by dsimp [ε₀]; field_simp [hrk_pos.ne', hτk_pos.ne']))
  have hmul_lt : ∀ R : ℝ, ∀ z : ℂ, ‖z‖ < R / r_k → ‖(r_k : ℂ) * z‖ < R := fun R z hz ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
    exact (lt_div_iff₀' hrk_pos).mp hz
  have hcb_sub_ext : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (r_k : ℂ) * z ∈ Metric.ball (0 : ℂ) (1 + collarRadius τ k) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
    nlinarith only [mem_closedBall_zero_iff.mp hz, (midRadius_bounds hτ k).2, hrk_pos]
  have hrad_sub_ext : Metric.ball (0 : ℂ) (1 + collarRadius τ k) ⊆
      Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) := Metric.ball_subset_ball
    (by linarith [collarRadius_anti hτ (Nat.zero_le k), riemannExtRadius_pos hU])
  have hφ_ext_diff :
      DifferentiableOn ℂ φ_k (Metric.ball (0 : ℂ) ((1 + collarRadius τ k) / r_k)) :=
    ((hf_diff.comp ((differentiableOn_riemannMapExt hU).comp ((differentiableOn_const _).mul
      differentiableOn_id) fun z hz ↦ hrad_sub_ext (mem_ball_zero_iff.mpr (hmul_lt _ z
      (mem_ball_zero_iff.mp hz)))) fun z hz ↦ collarDomain_apply U τ k ▸ ⟨_, mem_ball_zero_iff.mpr
      (hmul_lt _ z (mem_ball_zero_iff.mp hz)), rfl⟩).sub (differentiableOn_const _)).div_const _
  have hcb_sub_dom : Metric.closedBall (0 : ℂ) 1 ⊆
      Metric.ball (0 : ℂ) ((1 + collarRadius τ k) / r_k) := fun z hz ↦ mem_ball_zero_iff.mpr
    ((lt_div_iff₀ hrk_pos).mpr (by nlinarith only [mem_closedBall_zero_iff.mp hz,
      (midRadius_bounds hτ k).2, hrk_pos]))
  have hφt_diff : DifferentiableOn ℂ φt (Metric.ball (0 : ℂ) 1) :=
    (hφ_ext_diff.sub (differentiableOn_const c₀)).mono (ball_subset_closedBall.trans hcb_sub_dom)
  have hφt_inj : InjOn φt (Metric.ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hrew : ∀ z, f_prev^[k] (riemannMapExt U ((r_k : ℂ) * z)) =
        (r_k : ℂ) * (φt z + c₀) + (τ k : ℂ) := fun z ↦ by dsimp [φt, φ_k]; field_simp [hrkC]; ring
    have hball_rk : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        riemannMapExt U ((r_k : ℂ) * z) ∈ midCollarDomain U τ k := fun z hz ↦
      midCollarDomain_apply U τ k ▸ ⟨(r_k : ℂ) * z, by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
        nlinarith only [mem_ball_zero_iff.mp hz, hrk_pos], rfl⟩
    exact mul_left_cancel₀ hrkC (injOn_riemannMapExt hU
      (hrad_sub_ext (hcb_sub_ext z₁ (ball_subset_closedBall hz₁)))
      (hrad_sub_ext (hcb_sub_ext z₂ (ball_subset_closedBall hz₂)))
      (hinj_fk (hball_rk z₁ hz₁) (hball_rk z₂ hz₂) (by rw [hrew z₁, hrew z₂, heq])))
  have hWt_open := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hφt_diff hφt_inj
  have hc₀_lt : ‖c₀‖ < ε₀ := by
    have hfa := hf_approx 0 (subset_closure (subset_collarDomain hU hτ k
      ((isNormalizedAnalyticDomain_iff U).1 hU).2.2.2.2))
    rw [riemannMapInv_zero hU, zero_add] at hfa
    dsimp [c₀]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
    exact hdiv_ε₀ _ hfa
  have hφ_close_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖φ_k z - z‖ < ε₀ := fun z hz ↦ by
    have hrz := hcb_sub_ext z hz
    have hfa := hf_approx (riemannMapExt U ((r_k : ℂ) * z))
      (subset_closure (collarDomain_apply U τ k ▸ ⟨(r_k : ℂ) * z, hrz, rfl⟩))
    rw [riemannMapInv_leftInv hU (hrad_sub_ext hrz)] at hfa
    rw [show φ_k z - z = (f_prev^[k] (riemannMapExt U ((r_k : ℂ) * z)) -
        ((r_k : ℂ) * z + (τ k : ℂ))) / (r_k : ℂ) by dsimp [φ_k]; field_simp [hrkC]; ring,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]; exact hdiv_ε₀ _ hfa
  have hε_lt_exp : ε < Real.exp (-2) := by
    have h4 := (mul_lt_mul_of_pos_left ((by norm_num : (8000 : ℝ) = 20 ^ 3) ▸ pow_lt_pow_left₀
      hlogτk_gt20 (by norm_num) (by decide)) (by positivity : 0 < (3 : ℝ) ^ k / τ k)).trans h3cube
    have hdiv : ε₀ < (3 : ℝ) ^ k / τ k := by
      dsimp [ε₀]; rw [div_lt_div_iff₀ (mul_pos hrk_pos hτk_pos) hτk_pos]
      nlinarith only [mul_pos (by positivity : 0 < (3 : ℝ) ^ k) hτk_pos, hrk_gt1]
    have hexp_neg2 : (1 / 9 : ℝ) < Real.exp (-2) := by
      rw [Real.exp_neg, one_div]; refine inv_strictAnti₀ (Real.exp_pos 2) ?_
      have h3 := lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [Real.exp_pos 1, h3]
    dsimp [ε] at *; linarith [collarRadius_lt_one hτ k]
  have hε_lt_half : ε < 1 / 2 := hε_lt_exp.trans (by
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) exp_two_gt_seven.le).trans_lt (by norm_num))
  have hfr_Wt : frontier Wt ⊆ Complex.openAnnulusAt 0 (1 / (1 + ε)) (1 + ε) := fun w hw ↦ by
    have hcl := closure_minimal (image_mono (f := φt) ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        ((hφ_ext_diff.sub (differentiableOn_const c₀)).continuousOn.mono hcb_sub_dom)).isClosed
    obtain ⟨z, hz_cb, rfl⟩ := hcl hw.1
    have hzn : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz_cb) (not_lt.mp fun hzb ↦
      (hWt_open.interior_eq ▸ hw.2) (mem_image_of_mem φt (mem_ball_zero_iff.mpr hzb)))
    have hdiff_lt : ‖φt z - z‖ < 2 * ε₀ := (show φt z - z = (φ_k z - z) - c₀ by
      dsimp [φt]; ring) ▸ (norm_sub_le _ _).trans_lt (by linarith [hφ_close_cb z hz_cb, hc₀_lt])
    obtain ⟨hlo, hhi⟩ := norm_annulus_of_sub hdiff_lt hzn; rw [Complex.mem_openAnnulusAt, sub_zero]
    have hmul : 1 < (1 + ε) * (1 - 2 * ε₀) := by dsimp [ε]; nlinarith only [hε_lt_half, hε₀_pos]
    exact ⟨((div_lt_iff₀' (by linarith)).mpr hmul).trans hlo, by dsimp [ε] at hhi ⊢; linarith⟩
  have hε_small : 3 * ε * Real.log (1 / ε) < (1 / 6) * γ_k := by
    have hinv_le : 1 / ε ≤ τ k := by
      rw [show 1 / ε = r_k * τ k / (3 * (3 : ℝ) ^ k) by dsimp [ε, ε₀]; field_simp,
        div_le_iff₀ (by positivity)]
      have h3_ge : (2 : ℝ) ≤ 3 ^ k :=
        (by norm_num : (2 : ℝ) ≤ 3 ^ 1).trans (pow_le_pow_right₀ (by norm_num) hk)
      nlinarith only [hτk_pos, h3_ge, midRadius_lt_two hτ k]
    have hε_le : ε ≤ 3 * ((3 : ℝ) ^ k / τ k) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) hτk_pos (le_mul_of_one_le_left hτk_pos.le
        hrk_gt1.le)) (by norm_num)
    have h9 := mul_le_mul hε_le (Real.log_le_log (one_div_pos.mpr hε_pos) hinv_le)
      (Real.log_nonneg ((one_le_div hε_pos).mpr (by linarith))) (by positivity)
    have h270 : (270 : ℝ) * Real.log (τ k) < Real.log (τ k) ^ 3 := by
      nlinarith only [hlogτk_gt20, show 400 ≤ Real.log (τ k) ^ 2 by nlinarith only [hlogτk_gt20]]
    linarith [h9,
      (mul_lt_mul_of_pos_left h270 (by positivity : 0 < (3 : ℝ) ^ k / τ k)).trans h3cube]
  refine ⟨hφ_ext_diff, hφt_diff, hφt_inj.bijOn_image, hWt_open,
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball
      isSimplyConnected_unitBall_local hφt_diff hφt_inj,
    by simp [φt, φ_k, c₀, riemannMapExt_zero hU], hc₀_lt, hφ_close_cb, ⟨hε_pos, hε_lt_exp⟩,
    hε_lt_half, hfr_Wt, hε_small, fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · obtain ⟨ζ, hζ_sph, hζ_eq⟩ := frontier_collarDomain hU hτ hρ_lt k ▸ hnet_sub (e.symm n).2
    have hζ_norm : ‖ζ‖ = 1 + collarRadius τ k := mem_sphere_zero_iff_norm.mp hζ_sph
    have hinv_eq : riemannMapInv U (e.symm n).1 = ζ := by
      rw [← hζ_eq, riemannMapInv_leftInv hU (mem_ball_zero_iff.mpr (by
        rw [hζ_norm]; linarith [collarRadius_anti hτ (Nat.zero_le k)]))]
    have hfa := hf_approx _ (frontier_subset_closure (hnet_sub (e.symm n).2)); rw [hinv_eq] at hfa
    have hdiv : ‖(f_prev^[k] (e.symm n).1 - (ζ + (τ k : ℂ))) / (r_k : ℂ)‖ < ε₀ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]; exact hdiv_ε₀ _ hfa
    have hdiff_lt : ‖a_loc n - ζ / (r_k : ℂ)‖ < 2 * ε₀ := (show a_loc n - ζ / (r_k : ℂ) =
      (f_prev^[k] (e.symm n).1 - (ζ + (τ k : ℂ))) / (r_k : ℂ) - c₀ by
      dsimp [a_loc]; field_simp [hrkC]; ring) ▸ (norm_sub_le _ _).trans_lt (by linarith)
    have hζ_div : ‖ζ / (r_k : ℂ)‖ = 1 + γ_k := by
      rw [norm_div, hζ_norm, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
      dsimp [γ_k, r_k]; rw [scaleGap_apply, midRadius_apply]
      set ρ₀ := collarRadius τ k; set ρ₁ := collarRadius τ (k + 1)
      have hd2 : 2 + ρ₁ + ρ₀ ≠ 0 := by linarith only [collarRadius_pos hτ (k + 1), hρk_pos]
      rw [show 1 + (ρ₁ + ρ₀) / 2 = (2 + ρ₁ + ρ₀) / 2 by ring]; field_simp [hd2]; ring
    obtain ⟨hlo, hhi⟩ := norm_annulus_of_sub hdiff_lt hζ_div
    rw [Complex.mem_openAnnulusAt, sub_zero]; dsimp [ε]; exact ⟨by linarith, by linarith⟩
  · apply Metric.ball_disjoint_ball; let a₁ : ℂ := (e.symm m).1; let a₂ : ℂ := (e.symm n).1
    have hne : a₁ ≠ a₂ := fun heq ↦ hmn (e.symm.injective (Subtype.ext heq))
    have hC2 : (4 : ℝ) ≤ (domainLipConst U) ^ 2 := by nlinarith only [two_le_domainLipConst hU]
    have h4ρ := (by nlinarith only [mul_pos hrk_pos hρk_pos, hC2] : 4 * r_k * collarRadius τ k ≤
      (domainLipConst U) ^ 2 * r_k * collarRadius τ k).trans
      (hnet_sep a₁ (e.symm m).2 a₂ (e.symm n).2 hne)
    have hfa1 := hf_approx a₁ (frontier_subset_closure (hnet_sub (e.symm m).2))
    have hfa2 := hf_approx a₂ (frontier_subset_closure (hnet_sub (e.symm n).2))
    have htri : ‖riemannMapInv U a₁ - riemannMapInv U a₂‖ - 2 * ((3 : ℝ) ^ k / τ k) ≤
        ‖f_prev^[k] a₁ - f_prev^[k] a₂‖ := by
      have h1 := norm_add_le ((riemannMapInv U a₁ + (τ k : ℂ) - f_prev^[k] a₁) +
        (f_prev^[k] a₁ - f_prev^[k] a₂)) (f_prev^[k] a₂ - (riemannMapInv U a₂ + (τ k : ℂ)))
      have h2 := norm_add_le (riemannMapInv U a₁ + (τ k : ℂ) - f_prev^[k] a₁)
        (f_prev^[k] a₁ - f_prev^[k] a₂)
      rw [show (riemannMapInv U a₁ + (τ k : ℂ) - f_prev^[k] a₁) + (f_prev^[k] a₁ - f_prev^[k] a₂)
        + (f_prev^[k] a₂ - (riemannMapInv U a₂ + (τ k : ℂ))) = riemannMapInv U a₁ -
        riemannMapInv U a₂ by ring] at h1
      rw [norm_sub_rev (riemannMapInv U a₁ + (τ k : ℂ))] at h2; linarith
    have h2ε₀_le : 2 * ε₀ ≤ collarRadius τ k := by
      have hlt := (mul_lt_mul_of_pos_left ((by norm_num : (8 : ℝ) < 20 ^ 3).trans
        (pow_lt_pow_left₀ hlogτk_gt20 (by norm_num) (by decide)))
        (by positivity : 0 < (3 : ℝ) ^ k / τ k)).trans h3cube
      have h1 : ε₀ ≤ (3 : ℝ) ^ k / τ k := by
        dsimp [ε₀]
        exact div_le_div_of_nonneg_left (by positivity) hτk_pos
          (le_mul_of_one_le_left hτk_pos.le hrk_gt1.le)
      linarith
    have h_eq : (4 * collarRadius τ k - 2 * ε₀) * r_k =
        4 * r_k * collarRadius τ k - 2 * ((3 : ℝ) ^ k / τ k) := by
      dsimp [ε₀]; field_simp [hrk_pos.ne']
    have hdiv : 4 * collarRadius τ k - 2 * ε₀ ≤ ‖f_prev^[k] a₁ - f_prev^[k] a₂‖ / r_k :=
      (le_div_iff₀ hrk_pos).mpr (by linarith [h_eq])
    rw [dist_eq_norm, show a_loc m - a_loc n = (f_prev^[k] a₁ - f_prev^[k] a₂) / (r_k : ℂ) by
      dsimp [a_loc, a₁, a₂]; ring, norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
    linarith [hgap_hi]

private lemma prop_gk_iib_cauchy {φ_k : ℂ → ℂ} {r_k ρ_k ε₀ : ℝ}
    (hrk_pos : 0 < r_k) (hrk_lt : r_k < 1 + ρ_k) (hε₀_lt : 6 * ε₀ < 1)
    (hφ_ext_diff : DifferentiableOn ℂ φ_k (Metric.ball (0 : ℂ) ((1 + ρ_k) / r_k)))
    (hφ_close_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖φ_k z - z‖ < ε₀) :
    ‖(deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ) - 1‖ ≤ 4 * ε₀ := by
  have hcauchy_φ : ‖deriv φ_k 0 - 1‖ ≤ (4 / 3 : ℝ) * ε₀ := by
    have hc := Complex.norm_deriv_sub_one_le_of_norm_sub_affine_le (r := 0) (R := 3 / 4) (c := 0)
      le_rfl (by norm_num) (hφ_ext_diff.mono (Metric.ball_subset_ball (by
        rw [le_div_iff₀ hrk_pos]; linarith))) (fun ζ hζ ↦ by rw [add_zero]; exact (hφ_close_cb ζ
          (ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hζ))).le)
      (mem_closedBall_self le_rfl)
    linarith [show ε₀ / (3 / 4 - 0) = (4 / 3 : ℝ) * ε₀ by ring]
  have hdφ0_ne : deriv φ_k 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_sub, norm_neg, norm_one] at hcauchy_φ; linarith
  have hdφ0_ge : (3 / 4 : ℝ) ≤ ‖deriv φ_k 0‖ := by
    have h := norm_sub_norm_le 1 (deriv φ_k 0); rw [norm_one, norm_sub_rev] at h; linarith
  rw [show (deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ) - 1 = (deriv φ_k 0)⁻¹ *
      (((‖deriv φ_k 0‖ : ℂ) - 1) + (1 - deriv φ_k 0)) by field_simp [hdφ0_ne]; ring,
    norm_mul, norm_inv]
  have ha : ‖(‖deriv φ_k 0‖ : ℂ) - 1‖ ≤ ‖deriv φ_k 0 - 1‖ := by
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      norm_one] using abs_norm_sub_norm_le (deriv φ_k 0) 1
  have h1 : ‖(‖deriv φ_k 0‖ : ℂ) - 1 + (1 - deriv φ_k 0)‖ ≤ 2 * ((4 / 3 : ℝ) * ε₀) :=
    (norm_add_le _ _).trans (by rw [norm_sub_rev (1 : ℂ)]; linarith)
  have hinv_le : ‖deriv φ_k 0‖⁻¹ ≤ (4 / 3 : ℝ) :=
    (inv_anti₀ (by norm_num) hdφ0_ge).trans_eq (by norm_num)
  exact (mul_le_mul hinv_le h1 (norm_nonneg _) (by norm_num)).trans
    (by linarith [norm_nonneg (deriv φ_k 0 - 1), hcauchy_φ])

private lemma prop_gk_iib_term2 {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (he12 : Real.exp (Real.exp 12) < τ 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hlogτk_gt20 : 20 < Real.log (τ k))
    {γ r ε : ℝ} (hγ_pos : 0 < γ) (hgap_lo : collarRadius τ k / 5 ≤ γ)
    (hr_gt1 : 1 < r) (hr_lt2 : r < 2) (hε_def : ε = 3 * ((3 : ℝ) ^ k / (r * τ k)))
    (hε_half : ε < 1 / 2) (useLogSq : Bool)
    (hfast : useLogSq = true →
      8640 * (3 : ℝ) ^ k * Real.log (Real.log (τ (k + 1))) < Real.log (τ k)) :
    12 / ((1 / 6 : ℝ) * γ) * ε * Real.log (1 / ε) <
      Real.log (τ k) ^ (if useLogSq then 2 else 3) / (8 * τ k) := by
  have hτk_pos := lt_trans zero_lt_one (one_lt_tau hτ hk1); have hρk_pos := collarRadius_pos hτ k
  have hτk1_gt1 := one_lt_tau hτ (by omega : 1 ≤ k + 1)
  have hinv_ρ : 1 / collarRadius τ k = Real.log (Real.log (τ (k + 1))) := by
    rw [collarRadius_apply, one_div_one_div]
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hε_inv_le : 1 / ε ≤ τ k := by
    rw [hε_def, show 1 / (3 * ((3 : ℝ) ^ k / (r * τ k))) = r * τ k / (3 * (3 : ℝ) ^ k) by
      field_simp, div_le_iff₀ (by positivity)]
    have h3_ge : (2 : ℝ) ≤ 3 ^ k :=
      (by norm_num : (2 : ℝ) ≤ 3 ^ 1).trans (pow_le_pow_right₀ (by norm_num) hk1)
    nlinarith only [hτk_pos, h3_ge, hr_lt2]
  have hγ5 : 1 / γ ≤ 5 / collarRadius τ k := by
    rw [div_le_div_iff₀ hγ_pos hρk_pos]; linarith only [hgap_lo]
  have hε_le : ε ≤ 3 * ((3 : ℝ) ^ k / τ k) := by
    rw [hε_def]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      hτk_pos (le_mul_of_one_le_left hτk_pos.le hr_gt1.le)) (by norm_num)
  have h72 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hγ5 (by norm_num : (0 : ℝ) ≤ 72))
    hε_le hε_pos.le (by positivity)) (Real.log_le_log (one_div_pos.mpr hε_pos) hε_inv_le)
    (Real.log_nonneg ((one_le_div hε_pos).mpr (by linarith only [hε_half]))) (by positivity)
  have hrew1 : 12 / ((1 / 6 : ℝ) * γ) * ε * Real.log (1 / ε) =
      72 * (1 / γ) * ε * Real.log (1 / ε) := by ring
  have hrew2 : 72 * (5 / collarRadius τ k) * (3 * ((3 : ℝ) ^ k / τ k)) * Real.log (τ k) =
      1080 * (1 / collarRadius τ k) * ((3 : ℝ) ^ k / τ k) * Real.log (τ k) := by ring
  cases useLogSq
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hll_le : 1 / collarRadius τ k ≤ Real.log (τ k) := by
      have hk1_pos := Real.log_pos hτk1_gt1
      have hle := Real.log_le_log hk1_pos (show Real.log (τ (k + 1)) ≤ τ k ^ (α / 7) by
        linarith only [log_c1_le_rpow hτ hk1, hk1_pos])
      rw [← hinv_ρ, Real.log_rpow hτk_pos] at hle
      nlinarith only [hα.2, Real.log_pos (one_lt_tau hτ hk1), hle]
    have h1080 : 1080 * (1 / collarRadius τ k) * ((3 : ℝ) ^ k / τ k) * Real.log (τ k) ≤
        1080 * ((3 : ℝ) ^ k / τ k) * Real.log (τ k) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (τ k) := (Real.log_pos (one_lt_tau hτ hk1)).le
      have h3k_nn : 0 ≤ (3 : ℝ) ^ k / τ k := by positivity
      calc 1080 * (1 / collarRadius τ k) * ((3 : ℝ) ^ k / τ k) * Real.log (τ k)
          ≤ 1080 * Real.log (τ k) * ((3 : ℝ) ^ k / τ k) * Real.log (τ k) := by gcongr
        _ = 1080 * ((3 : ℝ) ^ k / τ k) * Real.log (τ k) ^ 2 := by ring
    have hlt_log : (1080 : ℝ) * (3 : ℝ) ^ k < Real.log (τ k) / 8 := by
      linarith only [three_pow_le_log_tau hτ he12 hk1, pow_pos (by norm_num : (0 : ℝ) < 3) k]
    have hmul : 1080 * ((3 : ℝ) ^ k / τ k) * Real.log (τ k) ^ 2 < Real.log (τ k) ^ 3 / (8 * τ k) :=
      ((mul_lt_mul_of_pos_right hlt_log (div_pos (sq_pos_of_pos
        (by linarith only [hlogτk_gt20] : 0 < Real.log (τ k))) hτk_pos)).trans_eq'
        (by ring)).trans_eq (by ring)
    linarith only [h72, h1080, hmul, hrew1, hrew2]
  · simp only [↓reduceIte]
    have hlt_log : (1080 : ℝ) * (3 : ℝ) ^ k * Real.log (Real.log (τ (k + 1))) <
        Real.log (τ k) / 8 := by linarith only [hfast rfl]
    have hmul : 1080 * (1 / collarRadius τ k) * ((3 : ℝ) ^ k / τ k) * Real.log (τ k) <
        Real.log (τ k) ^ 2 / (8 * τ k) := by
      rw [hinv_ρ]
      exact ((mul_lt_mul_of_pos_right hlt_log (div_pos (by linarith only [hlogτk_gt20])
        hτk_pos)).trans_eq' (by ring)).trans_eq (by ring)
    linarith only [h72, hmul, hrew1, hrew2]

private lemma prop_gk_core {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (useLogSq : Bool) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      (useLogSq = true → ∀ k : ℕ, 1 ≤ k →
        8640 * (3 : ℝ) ^ k * Real.log (Real.log (τ (k + 1))) < Real.log (τ k)) →
      ∀ k : ℕ, 2 ≤ k → ∀ f_prev : ℂ → ℂ,
        DifferentiableOn ℂ (f_prev^[k]) (collarDomain U τ k) →
        (∀ z ∈ closure (collarDomain U τ k),
          ‖f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k) →
        ∃ g_k : ℂ → ℂ, Differentiable ℂ g_k ∧
          (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ boundaryNet U τ k,
            Set.MapsTo (fun w ↦ (midRadius τ k : ℂ) * g_k w)
              (Metric.ball ((f_prev^[k] a - (τ k : ℂ)) / (midRadius τ k : ℂ))
                ((1 / 50 : ℝ) * δ * localConstS * collarRadius τ k))
              (Metric.ball (-(τ 1 : ℂ)) (δ ^ 2 / τ (k + 1) ^ 2))) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)), ‖(midRadius τ k : ℂ) *
              g_k ((f_prev^[k] z - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
            (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1) ^ 2) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)),
            ∀ w ∈ Metric.ball (f_prev^[k] z) (collarRadius τ k / 10),
              ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - (deriv (fun t ↦ (f_prev^[k]
                (riemannMapExt U ((midRadius τ k : ℂ) * t)) - (τ k : ℂ)) / (midRadius τ k : ℂ))
                0)⁻¹ * (‖deriv (fun t ↦ (f_prev^[k] (riemannMapExt U ((midRadius τ k : ℂ) * t)) -
                  (τ k : ℂ)) / (midRadius τ k : ℂ)) 0‖ : ℂ)‖ <
                Real.log (τ k) ^ (if useLogSq then 2 else 3) / (4 * τ k) ∧
              ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ <
                Real.log (τ k) ^ (if useLogSq then 2 else 3) / (4 * τ k) ∧
              |‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ - 1| <
                Real.log (τ k) ^ (if useLogSq then 2 else 3) / (4 * τ k)) ∧
          Complex.maxModulus g_k (τ k / 3) <
            Real.exp (Real.log (τ (k + 1)) ^ 7) / midRadius τ k := by
  classical
  obtain ⟨T0, hT0, hρ0⟩ := collarRadius_zero_lt_riemannExtRadius hU α
  obtain ⟨T3, _, h3b⟩ := tau_three_pow_mul_log_lt_collarRadius hα
  obtain ⟨Tg, _, hgap⟩ := scaleGap_bounds α
  obtain ⟨Tinj, _, hinj⟩ := injOn_midCollarDomain_of_approx_collarDomain hU hα
  obtain ⟨Tnet, _, hnet⟩ := exists_threshold_boundaryNet hU α
  let L₀ : ℝ := max (max 20 (2 * Real.log (3 * localConstD + 1)))
    (max (4800 + 960 * Real.log (324000 * localConstD + 1)) ((40 * localConstD) ^ 2))
  let T : ℝ := max (max T0 T3) (max (max Tg Tinj) (max Tnet (Real.exp (Real.exp (max 12 L₀)))))
  refine ⟨T, lt_of_lt_of_le hT0 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun τ hτ hT hfast k hk f_prev hf_diff hf_approx ↦ ?_⟩
  simp only [T, max_lt_iff] at hT
  rcases hT with ⟨⟨hT0', hT3'⟩, ⟨⟨hTg', hTinj'⟩, ⟨hTnet', hB'⟩⟩⟩
  have hk1 : 1 ≤ k := by omega
  have hτk_pos := lt_trans zero_lt_one (one_lt_tau hτ hk1)
  have hτk1_gt1 := one_lt_tau hτ (by omega : 1 ≤ k + 1)
  have hτ1_le_k := tau_mono hτ le_rfl hk1; have hτk_le_k1 := tau_mono hτ hk1 (Nat.le_succ k)
  have hρ_lt := hρ0 τ hτ hT0'; have hρk_pos := collarRadius_pos hτ k
  let r_k := midRadius τ k; let γ_k := scaleGap τ k
  let c₀ : ℂ := (f_prev^[k] 0 - (τ k : ℂ)) / (r_k : ℂ)
  let φ_k : ℂ → ℂ := fun z ↦
    (f_prev^[k] (riemannMapExt U ((r_k : ℂ) * z)) - (τ k : ℂ)) / (r_k : ℂ)
  let ε₀ : ℝ := (3 : ℝ) ^ k / (r_k * τ k); let ε : ℝ := 3 * ε₀
  have hrk_gt1 := one_lt_midRadius hτ k; have hrk_lt2 := midRadius_lt_two hτ k
  have hrk_pos : 0 < r_k := by linarith
  have hrkC : (r_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrk_pos.ne'
  have hgapk := hgap τ hτ hTg' k; have hγ_pos : 0 < γ_k := by linarith [hgapk.1]
  have hll1_gt := lt_log_log_of_exp_exp hB'
  have hlogτ1_gt : L₀ < Real.log (Real.log (τ (k + 1))) := (le_max_right 12 L₀).trans_lt
    (hll1_gt.trans_le (Real.log_le_log (Real.log_pos (one_lt_tau hτ le_rfl))
      (Real.log_le_log (lt_trans zero_lt_one (one_lt_tau hτ le_rfl)) (hτ1_le_k.trans hτk_le_k1))))
  have hL_ge : L₀ < Real.log (τ (k + 1)) := by
    have h4 := Real.exp_lt_exp.mpr hlogτ1_gt; rw [Real.exp_log (Real.log_pos hτk1_gt1)] at h4
    exact lt_of_le_of_lt (by linarith only [Real.add_one_le_exp L₀]) h4
  have hlogτk_gt20 : 20 < Real.log (τ k) := by
    have h4 := Real.exp_lt_exp.mpr (((le_trans (le_max_left _ _) (le_max_left _ _)).trans_lt
      ((le_max_right 12 L₀).trans_lt hll1_gt)).trans_le (Real.log_le_log (Real.log_pos
        (one_lt_tau hτ le_rfl)) (Real.log_le_log (lt_trans zero_lt_one (one_lt_tau hτ le_rfl))
        hτ1_le_k)))
    rw [Real.exp_log (Real.log_pos (one_lt_tau hτ hk1))] at h4
    linarith only [Real.add_one_le_exp (20 : ℝ), h4]
  have hinv_ρ : 1 / collarRadius τ k = Real.log (Real.log (τ (k + 1))) := by
    rw [collarRadius_apply, one_div_one_div]
  have hγ_le : γ_k ≤ 1 / 4 := by
    have h20 : (20 : ℝ) ≤ 1 / collarRadius τ k := by
      rw [hinv_ρ]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans hlogτ1_gt.le
    rw [← one_div_one_div (collarRadius τ k)] at h20
    linarith only [hgapk.2, (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 20) h20).trans_eq'
      (one_div_one_div _)]
  have he12 : Real.exp (Real.exp 12) < τ 1 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))) hB'
  have hnet_k := (hnet τ hτ hTnet').2 k hk1
  obtain ⟨hφ_ext_diff, hφt_diff, hφt_bij, hWt_open, hWt_sc, hφt0, hc₀_lt, hφ_close_cb,
      hε_mem, hε_half, hfr_Wt, hε_small, ha_mem, ha_disj⟩ :=
    prop_gk_map_and_net hU hτ hk1 hf_diff hf_approx hρ_lt (h3b τ hτ hT3' k hk1).2
      (hinj τ hτ hTinj' k hk1 (f_prev^[k]) (τ k : ℂ) hf_diff
        fun z hz ↦ hf_approx z (subset_closure hz))
      hgapk.1 hgapk.2 hnet_k.2.1 hnet_k.2.2.1 hlogτk_gt20
  have hA_gt2 : 2 < τ 1 / r_k := (lt_div_iff₀ hrk_pos).mpr (by
    have h2 : (4 : ℝ) < Real.exp (Real.exp 1) := (by linarith only [exp_two_gt_seven] :
      (4 : ℝ) < Real.exp 2).trans (Real.exp_lt_exp.mpr (by linarith only [Real.exp_one_gt_d9]))
    linarith only [((isAdmissibleScaleSeq_iff α τ).1 hτ).1, h2, hrk_lt2])
  obtain ⟨gt, hgt_diff, hL1, hL2a, hL2b, hL3⟩ := exists_entire_local_construction
    (κ := (1 / 6 : ℝ)) (η := γ_k) (A := τ 1 / r_k) (τ := τ (k + 1) / r_k)
    ⟨by norm_num, by norm_num⟩ ⟨hγ_pos.le, hγ_le⟩ hA_gt2
    (div_le_div_of_nonneg_right (hτ1_le_k.trans hτk_le_k1) hrk_pos.le)
    hWt_open hWt_sc hφt_diff hφt_bij hφt0 hε_mem hfr_Wt hε_small ha_mem ha_disj
  have hγ_log : 2 * Real.log (Real.log (τ (k + 1))) ≤ 1 / γ_k := by
    rw [← hinv_ρ, mul_one_div, div_le_div_iff₀ hρk_pos hγ_pos]; linarith only [hgapk.2]
  have hγ_up : 1 / γ_k ≤ 5 * Real.log (Real.log (τ (k + 1))) := by
    rw [← hinv_ρ, mul_one_div, div_le_div_iff₀ hγ_pos hρk_pos]; linarith only [hgapk.1]
  have herr_bd := prop_gk_err_bound hγ_pos hγ_le hrk_gt1 hτk1_gt1 hγ_log hγ_up
    (((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge.le)
  have hD_pos := lt_trans zero_lt_one one_lt_localConstD
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hE1_nn : 0 ≤ localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) := by rw [localErrE1_apply]; positivity
  have hE2_pos : 0 < localErrE2 (1 / 6) γ_k := by rw [localErrE2_apply]; positivity
  have hE2_le_pow : localErrE2 (1 / 6) γ_k ≤ (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hE2_pos (by
      rw [localErrE2_apply]; exact Real.exp_le_one_iff.mpr
        (by nlinarith only [Real.exp_pos (1 / γ_k - 1 / 12)])) (by norm_num))
  have h2ε₀ : 2 * ε₀ ≤ (1 / 3 : ℝ) * γ_k := by
    have h1 : Real.exp 1 ≤ 1 / ε := (le_div_iff₀ hε_mem.1).mpr
      ((mul_lt_mul_of_pos_left hε_mem.2 (Real.exp_pos 1)).le.trans (by
        rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by norm_num)))
    have hlog1 := Real.log_le_log (Real.exp_pos 1) h1
    rw [Real.log_exp] at hlog1
    linarith only [le_mul_of_one_le_right (show 0 ≤ 3 * ε by positivity) hlog1, hε_small,
      show ε = 3 * ε₀ from rfl, hε₀_pos]
  have h1_sub_γ : (1 + collarRadius τ (k + 1)) / r_k = 1 - γ_k := by
    dsimp [γ_k, r_k]; rw [scaleGap_apply, midRadius_apply]
    set ρ₀ := collarRadius τ k; set ρ₁ := collarRadius τ (k + 1)
    have hd2 : 2 + ρ₁ + ρ₀ ≠ 0 := by linarith only [collarRadius_pos hτ (k + 1), hρk_pos]
    rw [show 1 + (ρ₁ + ρ₀) / 2 = (2 + ρ₁ + ρ₀) / 2 by ring]; field_simp [hd2]; ring
  have hmul_ε₀ : ε₀ * r_k = (3 : ℝ) ^ k / τ k := by dsimp [ε₀]; field_simp [hrk_pos.ne']
  have hε₀_bd : ε₀ ≤ (3 : ℝ) ^ k / τ k := by
    dsimp [ε₀]; exact div_le_div_of_nonneg_left (by positivity) hτk_pos
      (le_mul_of_one_le_left hτk_pos.le hrk_gt1.le)
  have h6r_bd : r_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / (1 / 6 : ℝ) *
      (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40)) < 1 / τ (k + 1) ^ 2 := by
    have h6r : 6 * r_k ≤ 36 / γ_k :=
      (le_div_iff₀ hγ_pos).mpr (by nlinarith only [hrk_lt2, hγ_le, hγ_pos, hrk_pos])
    have hlt4 : 1 / (4 * τ (k + 1) ^ 2) < 1 / τ (k + 1) ^ 2 :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by nlinarith only [hτk1_gt1])
    linarith only [herr_bd, hlt4, mul_le_mul_of_nonneg_right h6r (mul_nonneg hE1_nn
        (Real.rpow_nonneg hE2_pos.le ((1 : ℝ) / 40))),
      show r_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / (1 / 6 : ℝ) * (localErrE2 (1 / 6) γ_k)
        ^ ((1 : ℝ) / 40)) = 6 * r_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) *
        (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40)) by ring,
      show 36 / γ_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) * (localErrE2 (1 / 6) γ_k) ^
        ((1 : ℝ) / 40)) = 36 * localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / γ_k *
        (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) by ring]
  have hrk_E_le : r_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) * localErrE2 (1 / 6) γ_k) ≤
      1 / τ (k + 1) ^ 2 := (mul_le_mul_of_nonneg_left (mul_le_mul ((le_div_iff₀
    (by norm_num)).mpr (by linarith only [hE1_nn])) hE2_le_pow hE2_pos.le (by positivity))
    hrk_pos.le).trans h6r_bd.le
  refine ⟨fun w ↦ gt (w - c₀), hgt_diff.comp (differentiable_id.sub_const c₀), ?_, ?_, ?_, ?_⟩
  · intro δ hδ a ha w hw; let n := (boundaryNet U τ k).equivFin ⟨a, ha⟩
    have hl1 := mem_ball_iff_norm.mp (hL1 δ hδ n (by
      rw [mem_ball_iff_norm, show (boundaryNet U τ k).equivFin.symm n = ⟨a, ha⟩ by simp [n],
        show w - c₀ - ((f_prev^[k] a - (τ k : ℂ)) / (r_k : ℂ) - c₀) =
          w - (f_prev^[k] a - (τ k : ℂ)) / (r_k : ℂ) by ring]
      exact (mem_ball_iff_norm.mp hw).trans_le
        (by nlinarith only [hgapk.1, mul_nonneg hδ.1.le localConstS_mem_Ioo.1.le])))
    have hll := lt_trans zero_lt_one (one_lt_log_log_tau hτ (by omega : 1 ≤ k + 1))
    have h2D : 2 * Real.log (3 * localConstD + 1) < 1 / γ_k := (((le_max_right _ _).trans
      (le_max_left _ _)).trans_lt hlogτ1_gt).trans_le ((by linarith only [hll] :
        Real.log (Real.log (τ (k + 1))) ≤ 2 * Real.log (Real.log (τ (k + 1)))).trans hγ_log)
    have hexp_ge3 : 3 ≤ 1 / localConstD * Real.exp (1 / γ_k) := by
      have hexp := Real.exp_lt_exp.mpr h2D
      rw [show 2 * Real.log (3 * localConstD + 1) = ((2 : ℕ) : ℝ) * Real.log (3 * localConstD + 1)
          by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith only [hD_pos])] at hexp
      rw [one_div_mul_eq_div, le_div_iff₀ hD_pos]; nlinarith only [hD_pos, hexp]
    have hδ_pow : δ ^ (1 / localConstD * Real.exp (1 / γ_k) - 1) ≤ δ ^ 2 := by
      rw [← Real.rpow_natCast δ 2]
      exact Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2.le (by linarith only [hexp_ge3])
    rw [mem_ball_iff_norm, show (r_k : ℂ) * gt (w - c₀) - (-(τ 1 : ℂ)) = (r_k : ℂ) *
        (gt (w - c₀) - -((τ 1 / r_k : ℝ) : ℂ)) by rw [Complex.ofReal_div, mul_sub, mul_neg,
        mul_div_cancel₀ _ hrkC], norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
    linarith only [mul_lt_mul_of_pos_left hl1 hrk_pos, mul_le_mul_of_nonneg_left hδ_pow
      (by positivity : 0 ≤ r_k * (localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) *
        localErrE2 (1 / 6) γ_k)), mul_le_mul_of_nonneg_right hrk_E_le (sq_nonneg δ),
      show δ ^ 2 / τ (k + 1) ^ 2 = (1 / τ (k + 1) ^ 2) * δ ^ 2 by ring]
  · intro z hz
    have hz_cl := closure_mono ((collarDomain_succ_subset_midCollarDomain hτ k).trans
      (midCollarDomain_subset_collarDomain hτ k)) hz
    rw [closure_collarDomain hU hτ hρ_lt (k + 1)] at hz; obtain ⟨ζ, hζ_cb, rfl⟩ := hz
    have hζ_norm : ‖ζ‖ ≤ 1 + collarRadius τ (k + 1) := mem_closedBall_zero_iff.mp hζ_cb
    have hinv_ζ := riemannMapInv_leftInv hU (mem_ball_zero_iff.mpr (by
      linarith only [hζ_norm, collarRadius_anti hτ (Nat.zero_le (k + 1)),
        riemannExtRadius_pos hU, hρ_lt]))
    have hfa := (hf_approx (riemannMapExt U ζ) hz_cl).trans_eq hmul_ε₀.symm; rw [hinv_ζ] at hfa
    have hinv_φt := hφt_bij.injOn.leftInvOn_invFunOn (show ζ / (r_k : ℂ) ∈ Metric.ball (0 : ℂ) 1
      by rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le,
        div_lt_one hrk_pos]; exact hζ_norm.trans_lt (midRadius_bounds hτ k).1)
    rw [show (f_prev^[k] (riemannMapExt U ((r_k : ℂ) * (ζ / (r_k : ℂ)))) - (τ k : ℂ)) /
        (r_k : ℂ) - c₀ = (f_prev^[k] (riemannMapExt U ζ) - (τ k : ℂ)) / (r_k : ℂ) - c₀ by
        rw [mul_div_cancel₀ _ hrkC]] at hinv_φt
    let w : ℂ := (f_prev^[k] (riemannMapExt U ζ) - (τ k : ℂ)) / (r_k : ℂ) - c₀
    have hdiv : ‖(f_prev^[k] (riemannMapExt U ζ) - (ζ + (τ k : ℂ))) / (r_k : ℂ)‖ < ε₀ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le, div_lt_iff₀ hrk_pos]
      exact hfa
    have hz_div : ‖ζ / (r_k : ℂ)‖ ≤ 1 - γ_k := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le, ← h1_sub_γ]
      exact div_le_div_of_nonneg_right hζ_norm hrk_pos.le
    have hw_norm : ‖w‖ ≤ 1 - (1 / 6 : ℝ) * γ_k := by
      calc ‖w‖ = ‖(f_prev^[k] (riemannMapExt U ζ) - (ζ + (τ k : ℂ))) / (r_k : ℂ) +
            ζ / (r_k : ℂ) - c₀‖ := by congr 1; dsimp [w]; ring
        _ ≤ ‖(f_prev^[k] (riemannMapExt U ζ) - (ζ + (τ k : ℂ))) / (r_k : ℂ)‖ +
            ‖ζ / (r_k : ℂ)‖ + ‖c₀‖ := by grw [norm_sub_le, norm_add_le]
        _ ≤ 1 - (1 / 6 : ℝ) * γ_k := by linarith only [hdiv, hz_div, hc₀_lt, h2ε₀, hγ_pos]
    have hl2a := hL2a w hw_norm; rw [hinv_φt] at hl2a
    rw [hinv_ζ, show (r_k : ℂ) * gt w - (ζ + (τ (k + 1) : ℂ)) = (r_k : ℂ) * (gt w -
        (ζ / (r_k : ℂ) + ((τ (k + 1) / r_k : ℝ) : ℂ))) by rw [Complex.ofReal_div, mul_sub,
        mul_add, mul_div_cancel₀ _ hrkC, mul_div_cancel₀ _ hrkC], norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hrk_pos.le]
    exact (mul_le_mul_of_nonneg_left hl2a hrk_pos.le).trans_lt h6r_bd
  · intro z hz w hw
    have hz_cl := closure_mono ((collarDomain_succ_subset_midCollarDomain hτ k).trans
      (midCollarDomain_subset_collarDomain hτ k)) hz
    have hinv_norm : ‖riemannMapInv U z‖ ≤ 1 + collarRadius τ (k + 1) := by
      rw [closure_collarDomain hU hτ hρ_lt (k + 1)] at hz; obtain ⟨ζ, hζ_cb, rfl⟩ := hz
      rw [riemannMapInv_leftInv hU (mem_ball_zero_iff.mpr (by
        linarith only [mem_closedBall_zero_iff.mp hζ_cb, collarRadius_anti hτ (Nat.zero_le (k + 1)),
          riemannExtRadius_pos hU, hρ_lt]))]
      exact mem_closedBall_zero_iff.mp hζ_cb
    let w' : ℂ := (w - (τ k : ℂ)) / (r_k : ℂ) - c₀
    have hw'_norm : ‖w'‖ ≤ 1 - (1 / 6 : ℝ) * γ_k := by
      have hd1 : ‖(w - f_prev^[k] z) / (r_k : ℂ)‖ < collarRadius τ k / 10 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
        exact (div_lt_div_of_pos_right (mem_ball_iff_norm.mp hw) hrk_pos).trans_le
          (div_le_self (by positivity) hrk_gt1.le)
      have hd2 : ‖(f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))) / (r_k : ℂ)‖ < ε₀ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le, div_lt_iff₀ hrk_pos,
          hmul_ε₀]; exact hf_approx z hz_cl
      have hd3 : ‖riemannMapInv U z / (r_k : ℂ)‖ ≤ 1 - γ_k := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le, ← h1_sub_γ]
        exact div_le_div_of_nonneg_right hinv_norm hrk_pos.le
      calc ‖w'‖ = ‖(w - f_prev^[k] z) / (r_k : ℂ) + (f_prev^[k] z - (riemannMapInv U z +
            (τ k : ℂ))) / (r_k : ℂ) + riemannMapInv U z / (r_k : ℂ) - c₀‖ := by
            congr 1; dsimp [w']; ring
        _ ≤ ‖(w - f_prev^[k] z) / (r_k : ℂ)‖ +
            ‖(f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))) / (r_k : ℂ)‖ +
            ‖riemannMapInv U z / (r_k : ℂ)‖ + ‖c₀‖ := by grw [norm_sub_le, norm_add_le, norm_add_le]
        _ ≤ 1 - (1 / 6 : ℝ) * γ_k := by linarith only [hd1, hd2, hd3, hc₀_lt, h2ε₀, hgapk.1]
    have hderiv_g : deriv (fun y ↦ gt (y - c₀)) ((w - (τ k : ℂ)) / (r_k : ℂ)) = deriv gt w' := by
      simpa [w', Function.comp_def] using ((hgt_diff w').hasDerivAt.comp
        ((w - (τ k : ℂ)) / (r_k : ℂ)) ((hasDerivAt_id _).sub_const c₀)).deriv
    have hderiv_φt : deriv (fun t ↦ φ_k t - c₀) 0 = deriv φ_k 0 := ((hφ_ext_diff.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))).hasDerivAt.sub_const c₀).deriv
    have hl2b := hL2b w' hw'_norm; rw [hderiv_φt, ← hderiv_g] at hl2b
    let p : ℕ := if useLogSq then 2 else 3
    have hp_ge400 : 400 ≤ Real.log (τ k) ^ p := (by nlinarith only [hlogτk_gt20] :
      400 ≤ Real.log (τ k) ^ 2).trans (pow_le_pow_right₀ (by linarith only [hlogτk_gt20])
      (by dsimp [p]; cases useLogSq <;> decide : 2 ≤ p))
    have hLτ_pos : 0 < Real.log (τ k) ^ p / τ k := div_pos (by linarith only [hp_ge400]) hτk_pos
    have hterm1 : localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / ((1 / 6 : ℝ) ^ 2 * γ_k) *
        (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) < Real.log (τ k) ^ p / (100 * τ k) := by
      have hτ_sq : τ k < τ (k + 1) ^ 2 := by nlinarith only [hτk_le_k1, hτk1_gt1, hτk_pos]
      have h1 : 1 / (4 * τ (k + 1) ^ 2) < Real.log (τ k) ^ p / (100 * τ k) :=
        (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
          (by nlinarith only [hτ_sq, hp_ge400, hτk_pos])
      linarith only [herr_bd, h1, show localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) / ((1 / 6 : ℝ) ^ 2
        * γ_k) * (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) = 36 * localErrE1 (1 / 6) γ_k
        (τ (k + 1) / r_k) / γ_k * (localErrE2 (1 / 6) γ_k) ^ ((1 : ℝ) / 40) by ring]
    have hterm2 : 12 / ((1 / 6 : ℝ) * γ_k) * ε * Real.log (1 / ε) <
        Real.log (τ k) ^ p / (8 * τ k) := prop_gk_iib_term2 hα hτ he12 hk1 hlogτk_gt20 hγ_pos
      hgapk.1 hrk_gt1 hrk_lt2 rfl hε_half useLogSq (fun h ↦ hfast h k hk1)
    have hsum_bd : Real.log (τ k) ^ p / (100 * τ k) + Real.log (τ k) ^ p / (8 * τ k) +
        Real.log (τ k) ^ p / (100 * τ k) < Real.log (τ k) ^ p / (4 * τ k) := by
      linarith only [hLτ_pos, show Real.log (τ k) ^ p / (100 * τ k) = (1 / 100 : ℝ) *
        (Real.log (τ k) ^ p / τ k) by ring, show Real.log (τ k) ^ p / (8 * τ k) = (1 / 8 : ℝ) *
        (Real.log (τ k) ^ p / τ k) by ring, show Real.log (τ k) ^ p / (4 * τ k) = (1 / 4 : ℝ) *
        (Real.log (τ k) ^ p / τ k) by ring]
    have hrot_lt : ‖deriv (fun y ↦ gt (y - c₀)) ((w - (τ k : ℂ)) / (r_k : ℂ)) - (deriv φ_k 0)⁻¹ *
        (‖deriv φ_k 0‖ : ℂ)‖ < Real.log (τ k) ^ p / (4 * τ k) := by
      linarith only [hl2b, hterm1, hterm2, hsum_bd,
        show (0 : ℝ) < Real.log (τ k) ^ p / (100 * τ k) by positivity]
    have hrot_close_1 : ‖(deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ) - 1‖ <
        Real.log (τ k) ^ p / (100 * τ k) := by
      have hmul : 4 * (3 : ℝ) ^ k / τ k < Real.log (τ k) ^ p / (100 * τ k) := by
        have h3k := three_pow_le_log_tau hτ he12 hk1
        have hlog_ge1 : 1 ≤ Real.log (τ k) := by linarith only [hlogτk_gt20]
        have hpow : Real.log (τ k) ≤ Real.log (τ k) ^ p :=
          (pow_one (Real.log (τ k))).symm.trans_le
            (pow_le_pow_right₀ hlog_ge1 (by dsimp [p]; cases useLogSq <;> decide : 1 ≤ p))
        have h400 : 400 * (3 : ℝ) ^ k < Real.log (τ k) ^ p := by
          linarith only [h3k, hpow, pow_pos (by norm_num : (0 : ℝ) < 3) k]
        exact (div_lt_div_iff₀ hτk_pos (by positivity)).mpr (by nlinarith only [h400, hτk_pos])
      exact (prop_gk_iib_cauchy hrk_pos (midRadius_bounds hτ k).2 (by
        change 3 * ε₀ < 1 / 2 at hε_half; linarith only [hε_half])
        hφ_ext_diff hφ_close_cb).trans_lt (((mul_le_mul_of_nonneg_left hε₀_bd
          (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (mul_div_assoc _ _ _).symm).trans_lt hmul)
    have hsub1 : ‖deriv (fun y ↦ gt (y - c₀)) ((w - (τ k : ℂ)) / (r_k : ℂ)) - 1‖ <
        Real.log (τ k) ^ p / (4 * τ k) := by
      have htri := norm_add_le (deriv (fun y ↦ gt (y - c₀)) ((w - (τ k : ℂ)) / (r_k : ℂ)) -
        (deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ)) ((deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ) - 1)
      rw [sub_add_sub_cancel] at htri
      linarith only [htri, hl2b, hterm1, hterm2, hrot_close_1, hsum_bd]
    exact ⟨hrot_lt, hsub1, by
      simpa only [norm_one] using (abs_norm_sub_norm_le _ (1 : ℂ)).trans_lt hsub1⟩
  · have hc₀1 : ‖c₀‖ < 1 := hc₀_lt.trans (hε₀_bd.trans_lt ((div_le_div_of_nonneg_right
      (by linarith only [three_pow_le_log_tau hτ he12 hk1, pow_pos (by norm_num : (0 : ℝ) < 3) k])
      hτk_pos.le).trans_lt ((div_lt_one hτk_pos).mpr ((Real.log_le_sub_one_of_pos
      hτk_pos).trans_lt (sub_one_lt (τ k))))))
    have hmax_shift : Complex.maxModulus (fun w ↦ gt (w - c₀)) (τ k / 3) ≤
        Complex.maxModulus gt (τ k / 3 + 1) := (Complex.maxModulus_le_iff (hgt_diff.continuous.comp
      (continuous_id'.sub continuous_const)) (by positivity)).2 fun w hw ↦
      Complex.norm_le_maxModulus_of_mem_closedBall hgt_diff (mem_closedBall_zero_iff.mpr
        ((norm_sub_le _ _).trans (by linarith only [mem_sphere_zero_iff_norm.mp hw, hc₀1])))
    have hexp20 : (20 : ℝ) < τ k := by
      have h := Real.exp_lt_exp.mpr hlogτk_gt20; rw [Real.exp_log hτk_pos] at h
      linarith only [Real.add_one_le_exp (20 : ℝ), h]
    have hE12_le1 : localErrE1 (1 / 6) γ_k (τ (k + 1) / r_k) * localErrE2 (1 / 6) γ_k ≤ 1 := by
      have h1 := div_le_one_of_le₀ (by nlinarith only [hτk1_gt1] : 1 ≤ τ (k + 1) ^ 2) (sq_nonneg _)
      nlinarith only [hrk_E_le, h1, hrk_gt1, hE1_nn, hE2_pos]
    have h1 := (mul_le_of_le_one_left (by positivity : 0 ≤ (τ k / 3 + 1) ^ (localConstD / γ_k *
      Real.exp (1 / γ_k))) hE12_le1).trans (Real.rpow_le_rpow (by linarith only [hexp20])
      (by linarith only [hexp20] : τ k / 3 + 1 ≤ τ k) (by positivity))
    have hL_bd2 : max 10 ((40 * localConstD) ^ 2) ≤ Real.log (τ (k + 1)) :=
      (max_le (le_trans (by norm_num) ((le_max_left _ _).trans (le_max_left _ _)))
        ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge.le
    have h_gt_bd : Complex.maxModulus (fun w ↦ gt (w - c₀)) (τ k / 3) ≤
        τ (k + 1) / r_k + τ k ^ (localConstD / γ_k * Real.exp (1 / γ_k)) := by
      linarith only [hmax_shift, hL3 (τ k / 3 + 1) (by linarith only [hexp20]), h1]
    exact (lt_div_iff₀' hrk_pos).mpr
      ((mul_le_mul_of_nonneg_left h_gt_bd hrk_pos.le).trans_lt (prop_gk_growth_bound
        hrk_gt1 hrk_lt2 (by linarith only [hexp20]) hτk_le_k1 hγ_up hL_bd2))

/-- **Tightened Repaired Proposition 4.5 (`\label{prop:gk}`):**
Same as `exists_prop_gk`, with the sharper `(ii_k)(b)` derivative error bound
`Real.log (τ k) ^ 3 / (4 * τ k)` in all three derivative estimates. -/
theorem exists_prop_gk_tight {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ k : ℕ, 2 ≤ k → ∀ f_prev : ℂ → ℂ,
        DifferentiableOn ℂ (f_prev^[k]) (collarDomain U τ k) →
        (∀ z ∈ closure (collarDomain U τ k),
          ‖f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k) →
        ∃ g_k : ℂ → ℂ, Differentiable ℂ g_k ∧
          (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ boundaryNet U τ k,
            Set.MapsTo (fun w ↦ (midRadius τ k : ℂ) * g_k w)
              (Metric.ball ((f_prev^[k] a - (τ k : ℂ)) / (midRadius τ k : ℂ))
                ((1 / 50 : ℝ) * δ * localConstS * collarRadius τ k))
              (Metric.ball (-(τ 1 : ℂ)) (δ ^ 2 / τ (k + 1) ^ 2))) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)), ‖(midRadius τ k : ℂ) *
              g_k ((f_prev^[k] z - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
            (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1) ^ 2) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)),
            ∀ w ∈ Metric.ball (f_prev^[k] z) (collarRadius τ k / 10),
              ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - (deriv (fun t ↦ (f_prev^[k]
                (riemannMapExt U ((midRadius τ k : ℂ) * t)) - (τ k : ℂ)) / (midRadius τ k : ℂ))
                0)⁻¹ * (‖deriv (fun t ↦ (f_prev^[k] (riemannMapExt U ((midRadius τ k : ℂ) * t)) -
                  (τ k : ℂ)) / (midRadius τ k : ℂ)) 0‖ : ℂ)‖ <
                Real.log (τ k) ^ 3 / (4 * τ k) ∧
              ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ <
                Real.log (τ k) ^ 3 / (4 * τ k) ∧
              |‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ - 1| <
                Real.log (τ k) ^ 3 / (4 * τ k)) ∧
          Complex.maxModulus g_k (τ k / 3) <
            Real.exp (Real.log (τ (k + 1)) ^ 7) / midRadius τ k := by
  obtain ⟨T, hT, hcore⟩ := prop_gk_core hU hα false
  exact ⟨T, hT, fun τ hτ hT1 ↦ hcore τ hτ hT1 (fun h ↦ by cases h)⟩

/-- **Repaired Proposition 4.5 (`\label{prop:gk}`):**
Given a normalized analytic domain `U` and `α ∈ (0, 1)`, there exists a threshold `T > 0` such
that for every admissible scale sequence `τ` with `T < τ 1`, stage `k ≥ 2`, and `f_prev`
holomorphic on `collarDomain U τ k` satisfying `(S_c)(iii)` on `closure (collarDomain U τ k)`,
there exists an entire `g_k` satisfying `(i_k)` with `δ ^ 2 / τ (k + 1) ^ 2`, `(ii_k)(a)` with
`1 / τ (k + 1) ^ 2`, `(ii_k)(b)` with all three derivative estimates, and the corrected
`(iii_k)` growth bound with `τ (k + 1)`. -/
theorem exists_prop_gk {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ k : ℕ, 2 ≤ k → ∀ f_prev : ℂ → ℂ,
        DifferentiableOn ℂ (f_prev^[k]) (collarDomain U τ k) →
        (∀ z ∈ closure (collarDomain U τ k),
          ‖f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k) →
        let r_k : ℝ := midRadius τ k
        let φ_k : ℂ → ℂ := fun z ↦
          (f_prev^[k] (riemannMapExt U ((r_k : ℂ) * z)) - (τ k : ℂ)) / (r_k : ℂ)
        ∃ g_k : ℂ → ℂ, Differentiable ℂ g_k ∧
          (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ boundaryNet U τ k,
            Set.MapsTo (fun w ↦ (r_k : ℂ) * g_k w)
              (Metric.ball ((f_prev^[k] a - (τ k : ℂ)) / (r_k : ℂ))
                ((1 / 50 : ℝ) * δ * localConstS * collarRadius τ k))
              (Metric.ball (-(τ 1 : ℂ)) (δ ^ 2 / τ (k + 1) ^ 2))) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)),
            ‖(r_k : ℂ) * g_k ((f_prev^[k] z - (τ k : ℂ)) / (r_k : ℂ)) -
              (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1) ^ 2) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)),
            ∀ w ∈ Metric.ball (f_prev^[k] z) (collarRadius τ k / 10),
              ‖deriv g_k ((w - (τ k : ℂ)) / (r_k : ℂ)) -
                  (deriv φ_k 0)⁻¹ * (‖deriv φ_k 0‖ : ℂ)‖ <
                Real.log (τ k) ^ 3 / (2 * τ k) ∧
              ‖deriv g_k ((w - (τ k : ℂ)) / (r_k : ℂ)) - 1‖ <
                Real.log (τ k) ^ 3 / (2 * τ k) ∧
              |‖deriv g_k ((w - (τ k : ℂ)) / (r_k : ℂ))‖ - 1| <
                Real.log (τ k) ^ 3 / (2 * τ k)) ∧
          Complex.maxModulus g_k (τ k / 3) <
            Real.exp (Real.log (τ (k + 1)) ^ 7) / r_k := by
  obtain ⟨T, hT, htight⟩ := exists_prop_gk_tight hU hα
  refine ⟨T, hT, fun τ hτ hT1 k hk f_prev hf_diff hf_approx ↦ ?_⟩
  obtain ⟨g_k, hg_diff, hgi, hgiia, hgiib, hgiii⟩ := htight τ hτ hT1 k hk f_prev hf_diff hf_approx
  have hτk1 := one_lt_tau hτ (by omega : 1 ≤ k)
  have h42 : Real.log (τ k) ^ 3 / (4 * τ k) < Real.log (τ k) ^ 3 / (2 * τ k) :=
    div_lt_div_of_pos_left (pow_pos (Real.log_pos hτk1) 3) (by positivity) (by linarith)
  exact ⟨g_k, hg_diff, hgi, hgiia, fun z hz w hw ↦
    (fun ⟨h1, h2, h3⟩ ↦ ⟨h1.trans h42, h2.trans h42, h3.trans h42⟩) (hgiib z hz w hw), hgiii⟩

/-- **Quadratic-logarithm Proposition 4.5 (`\label{prop:gk}`):**
Under the fast-growth condition `8640 * 3 ^ k * log (log (τ (k + 1))) < log (τ k)`, gives the
sharper `(ii_k)(b)` derivative error `Real.log (τ k) ^ 2 / (4 * τ k)` needed for Proposition 4.6
and Theorem 4.3. -/
theorem exists_prop_gk_log_sq {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      (∀ k : ℕ, 1 ≤ k →
        8640 * (3 : ℝ) ^ k * Real.log (Real.log (τ (k + 1))) < Real.log (τ k)) →
      ∀ k : ℕ, 2 ≤ k → ∀ f_prev : ℂ → ℂ,
        DifferentiableOn ℂ (f_prev^[k]) (collarDomain U τ k) →
        (∀ z ∈ closure (collarDomain U τ k),
          ‖f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k) →
        ∃ g_k : ℂ → ℂ, Differentiable ℂ g_k ∧
          (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ boundaryNet U τ k,
            Set.MapsTo (fun w ↦ (midRadius τ k : ℂ) * g_k w)
              (Metric.ball ((f_prev^[k] a - (τ k : ℂ)) / (midRadius τ k : ℂ))
                ((1 / 50 : ℝ) * δ * localConstS * collarRadius τ k))
              (Metric.ball (-(τ 1 : ℂ)) (δ ^ 2 / τ (k + 1) ^ 2))) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)), ‖(midRadius τ k : ℂ) *
              g_k ((f_prev^[k] z - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
            (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1) ^ 2) ∧
          (∀ z ∈ closure (collarDomain U τ (k + 1)),
            ∀ w ∈ Metric.ball (f_prev^[k] z) (collarRadius τ k / 10),
              ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - (deriv (fun t ↦ (f_prev^[k]
                (riemannMapExt U ((midRadius τ k : ℂ) * t)) - (τ k : ℂ)) / (midRadius τ k : ℂ))
                0)⁻¹ * (‖deriv (fun t ↦ (f_prev^[k] (riemannMapExt U ((midRadius τ k : ℂ) * t)) -
                  (τ k : ℂ)) / (midRadius τ k : ℂ)) 0‖ : ℂ)‖ <
                Real.log (τ k) ^ 2 / (4 * τ k) ∧
              ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ <
                Real.log (τ k) ^ 2 / (4 * τ k) ∧
              |‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ - 1| <
                Real.log (τ k) ^ 2 / (4 * τ k)) ∧
          Complex.maxModulus g_k (τ k / 3) <
            Real.exp (Real.log (τ (k + 1)) ^ 7) / midRadius τ k := by
  obtain ⟨T, hT, hcore⟩ := prop_gk_core hU hα true
  exact ⟨T, hT, fun τ hτ hT1 hfast ↦ hcore τ hτ hT1 (fun _ ↦ hfast)⟩

/-- For every `k₁ ≥ 18`, the doubly exponential scale sequence `doubleExpScaleSeq k₁` satisfies the
fast-growth condition `8640 * 3 ^ k * log (log (τ (k + 1))) < log (τ k)` for all `k ≥ 1`. -/
theorem doubleExpScaleSeq_fast_log_tau :
    ∃ K : ℕ, ∀ k₁ ≥ K, ∀ k ≥ 1,
      8640 * (3 : ℝ) ^ k * Real.log (Real.log (doubleExpScaleSeq k₁ (k + 1))) <
        Real.log (doubleExpScaleSeq k₁ k) := by
  refine ⟨18, fun k₁ hk₁ k hk ↦ ?_⟩; simp only [doubleExpScaleSeq_apply, Real.log_exp]
  set x : ℝ := (2 : ℝ) ^ (k + k₁); have hx_pos : 0 < x := by positivity
  have hx_ge : (524288 : ℝ) ≤ x := (by norm_num : (524288 : ℝ) = (2 : ℝ) ^ 19).trans_le
    (pow_le_pow_right₀ (by norm_num) (by omega : 19 ≤ k + k₁))
  have h3_le : (3 : ℝ) ^ k ≤ x ^ 2 := ((pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 4)
    k).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul])).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k k₁)) 2)
  have hsum := (Finset.single_le_sum (f := fun i : ℕ ↦ x ^ i / (Nat.factorial i : ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (show 4 < 5 by decide))).trans
    (Real.sum_le_exp_of_nonneg hx_pos.le 5)
  rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at hsum
  rw [show (2 : ℝ) ^ (k + 1 + k₁) = 2 * x by
    dsimp [x]; rw [show k + 1 + k₁ = (k + k₁) + 1 by omega, pow_succ']]
  nlinarith only [h3_le, hx_ge, pow_pos hx_pos 3, hsum, hx_pos]

end

end Papers.arxiv_2511_23343
