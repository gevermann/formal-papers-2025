module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn Rudolph, "Choosing iteration maps for
   the parallel Pollard rho method", arXiv:2506.12844, https://arxiv.org/abs/2506.12844, DOI:
   https://doi.org/10.1007/s10623-026-01865-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2506_12844.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2506_12844.ProbApprox
import Papers.arxiv_2506_12844.RandomMaps
import Papers.arxiv_2506_12844.RayleighApprox
import Papers.arxiv_2506_12844.RayleighMultiSum

/-!
# Main Asymptotic Theorem for the Parallel Pollard Rho Method

This module proves Theorem 1 (`\label{th:main}`, `\label{eq:general}`) and its Section 1.1
specializations (`\label{eq:main}`) in Finn Rudolph,
*Choosing iteration maps for the parallel Pollard rho method* (`arXiv:2506.12844v1`).

## Main declarations

* `Papers.«arxiv-2506.12844».integral_minRunningTime_sub_rayleighApproxTime_isLittleO`,
  `Papers.«arxiv-2506.12844».integral_minRunningTime_isEquivalent_rayleighApproxTime`,
  `Papers.«arxiv-2506.12844».expected_minRunningTime_isEquivalent_of_two_le`: coordinate-by-
  coordinate Rayleigh-to-exact replacement and Theorem 1 under $\forall i,\, 2 \le d_i$.
* `Papers.«arxiv-2506.12844».expected_minRunningTime_isEquivalent`: sharp Theorem 1
  (`\label{th:main}`, `\label{eq:general}`) under $(\forall i,\, 1 \le d_i) \land (\exists i,\,
  2 \le d_i)$, showing that bijective coordinates ($d_i = 1$) perturb the expectation by only
  $O(1)$.
* `Papers.«arxiv-2506.12844».sqrt_pi_pred_isEquivalent_sqrt_pi`,
  `Papers.«arxiv-2506.12844».expected_minRunningTime_pollardRho_specialization`,
  `Papers.«arxiv-2506.12844».expected_minRunningTime_single_machine`,
  `Papers.«arxiv-2506.12844».expected_minRunningTime_classical_pollardRho`: Section 1.1
  specializations (`\label{eq:main}`).
* `Papers.«arxiv-2506.12844».intended_domain_nonvacuity_example`: joint non-vacuity witness on a
  non-degenerate two-machine configuration.

## Source correspondence

* `rho-k-formula.tex` (`arXiv:2506.12844v1`):
  * Section 4, proof of Theorem 1: `integral_minRunningTime_sub_rayleighApproxTime_isLittleO`,
    `integral_minRunningTime_isEquivalent_rayleighApproxTime`,
    `expected_minRunningTime_isEquivalent_of_two_le`.
  * Section 1.2, `\label{th:main}` (`\label{eq:general}`): `expected_minRunningTime_isEquivalent`.
  * Section 1.1, `\label{eq:main}` and single-machine cases:
    `sqrt_pi_pred_isEquivalent_sqrt_pi`, `expected_minRunningTime_pollardRho_specialization`,
    `expected_minRunningTime_single_machine`, `expected_minRunningTime_classical_pollardRho`.

## Formalization notes

* **Indegree $d_i = 1$ in Theorem 1 (`\label{th:main}`, `arXiv:2506.12844v1`)**: when every
  coordinate has $d_i = 1$, the $(-1/2)$-power in `\label{eq:general}` has zero base while the
  expectation grows linearly in $n$ (`RandomMaps.integral_minRunningTime_of_indegree_one`).
  Requiring $\exists i,\, 2 \le d_i$ in `expected_minRunningTime_isEquivalent` is the sharp
  necessary and sufficient condition.
-/

public section

namespace Papers.arxiv_2506_12844

open Asymptotics Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Nat Topology

/-! ### 1. Coordinate-by-Coordinate Rayleigh Replacement (`∀ i, 2 ≤ d i`) -/

private def finSuccPiEquiv (M : ℕ) : (Fin (M + 1) → ℕ) ≃ ℕ × (Fin M → ℕ) where
  toFun s := (s 0, fun i ↦ s i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv s := by funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := Prod.ext rfl (funext fun _ ↦ rfl)

private lemma summable_and_tsum_pi_prod_of_nonneg {M : ℕ} {f : Fin M → ℕ → ℝ}
    (hf_nn : ∀ i k, 0 ≤ f i k) (hf_sum : ∀ i, Summable (f i)) :
    Summable (fun s : Fin M → ℕ ↦ ∏ i : Fin M, f i (s i)) ∧
      ∑' s : Fin M → ℕ, ∏ i : Fin M, f i (s i) = ∏ i : Fin M, ∑' k : ℕ, f i k := by
  induction M with
  | zero => exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype]; simp⟩
  | succ M ih =>
    have htail := ih (fun i k ↦ hf_nn i.succ k) (fun i ↦ hf_sum i.succ)
    have hcomp : (fun p : ℕ × (Fin M → ℕ) ↦
        ∏ i : Fin (M + 1), f i ((finSuccPiEquiv M).symm p i)) =
        fun p : ℕ × (Fin M → ℕ) ↦ f 0 p.1 * ∏ i : Fin M, f i.succ (p.2 i) := by
      funext ⟨k, s⟩; rw [Fin.prod_univ_succ]; rfl
    have hprod : Summable (fun p : ℕ × (Fin M → ℕ) ↦ f 0 p.1 * ∏ i : Fin M, f i.succ (p.2 i)) :=
      (hf_sum 0).mul_of_nonneg htail.1 (fun k ↦ hf_nn 0 k)
        (fun s ↦ Finset.prod_nonneg fun i _ ↦ hf_nn i.succ (s i))
    refine ⟨(finSuccPiEquiv M).symm.summable_iff.mp (hprod.congr fun p ↦ (congrFun hcomp p).symm),
      ?_⟩
    rw [← (finSuccPiEquiv M).symm.tsum_eq, hcomp, hprod.tsum_prod, Fin.prod_univ_succ]
    simp_rw [tsum_mul_left, htail.2, tsum_mul_right]

private lemma effParam_pos_of_two_le {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) : 0 < effParam n d := by
  rw [effParam_apply]
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact div_pos (by positivity) (by linarith)

private noncomputable def hybridWeight {M : ℕ} (d : Fin M → ℕ) (n r : ℕ) (i : Fin M) (s : ℕ) :
    ℝ :=
  if (i : ℕ) < r then exactStepProb n (d i) s else rayleighDensity (effParam n (d i)) (s : ℝ)

private noncomputable def hybridSum {M : ℕ} (d : Fin M → ℕ) (lam : Fin M → ℝ) (n r : ℕ) : ℝ :=
  ∑' s : Fin M → ℕ,
    (∏ i : Fin M, hybridWeight d n r i (s i)) * tupleMin (fun i ↦ lam i * (s i : ℝ))

private lemma hybridWeight_nonneg {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n) (hd : ∀ i, 2 ≤ d i)
    (hdvd : ∀ i, d i ∣ n) (r : ℕ) (i : Fin M) (s : ℕ) : 0 ≤ hybridWeight d n r i s := by
  unfold hybridWeight; split_ifs
  · exact exactStepProb_nonneg hn (by have := hd i; omega) (hdvd i)
  · exact rayleighDensity_nonneg (effParam_pos_of_two_le hn (hd i)) (Nat.cast_nonneg s)

private lemma summable_hybridWeight {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n) (hd : ∀ i, 2 ≤ d i)
    (r : ℕ) (i : Fin M) : Summable (hybridWeight d n r i) := by
  unfold hybridWeight; split_ifs
  · exact summable_exactStepProb n (d i)
  · exact summable_rayleighDensity (effParam_pos_of_two_le hn (hd i))

private lemma summable_mul_hybridWeight {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n) (hd : ∀ i, 2 ≤ d i)
    (r : ℕ) (i : Fin M) : Summable (fun s : ℕ ↦ (s : ℝ) * hybridWeight d n r i s) := by
  unfold hybridWeight; split_ifs
  · exact summable_of_ne_finset_zero (s := Finset.range (n + 2)) fun s hs ↦ by
      rw [Finset.mem_range] at hs; have := Nat.div_le_self n (d i)
      rw [exactStepProb_of_gt (by omega), mul_zero]
  · exact summable_mul_rayleighDensity (effParam_pos_of_two_le hn (hd i))

private lemma summable_hybridSum_term {M n : ℕ} (hM : 0 < M) {d : Fin M → ℕ} {lam : Fin M → ℝ}
    (hn : 1 ≤ n) (hd : ∀ i, 2 ≤ d i) (hdvd : ∀ i, d i ∣ n) (hlam : ∀ i, 0 < lam i) (r : ℕ) :
    Summable (fun s : Fin M → ℕ ↦
      (∏ i : Fin M, hybridWeight d n r i (s i)) * tupleMin (fun i ↦ lam i * (s i : ℝ))) := by
  let i₀ : Fin M := ⟨0, hM⟩
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let g : Fin M → ℕ → ℝ := fun i u ↦
    if i = i₀ then (u : ℝ) * hybridWeight d n r i u else hybridWeight d n r i u
  have hg_nn : ∀ i u, 0 ≤ g i u := fun i u ↦ by
    dsimp only [g]; split_ifs
    · exact mul_nonneg (Nat.cast_nonneg u) (hybridWeight_nonneg hn hd hdvd r i u)
    · exact hybridWeight_nonneg hn hd hdvd r i u
  have hg_sum : ∀ i, Summable (g i) := fun i ↦ by
    dsimp only [g]; split_ifs
    · exact summable_mul_hybridWeight hn hd r i
    · exact summable_hybridWeight hn hd r i
  refine Summable.of_nonneg_of_le (fun s ↦ mul_nonneg
      (Finset.prod_nonneg fun i _ ↦ hybridWeight_nonneg hn hd hdvd r i (s i))
      (by rw [tupleMin_eq_inf' hne]; exact Finset.le_inf' hne _ fun i _ ↦
        mul_nonneg (hlam i).le (Nat.cast_nonneg (s i))))
    (fun s ↦ ?_) ((summable_and_tsum_pi_prod_of_nonneg hg_nn hg_sum).1.mul_left (lam i₀))
  have hmin_le : tupleMin (fun i ↦ lam i * (s i : ℝ)) ≤ lam i₀ * (s i₀ : ℝ) := by
    rw [tupleMin_eq_inf' hne]; exact Finset.inf'_le (fun i ↦ lam i * (s i : ℝ)) (Finset.mem_univ i₀)
  refine (mul_le_mul_of_nonneg_left hmin_le
    (Finset.prod_nonneg fun i _ ↦ hybridWeight_nonneg hn hd hdvd r i (s i))).trans_eq ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ hybridWeight d n r i (s i)) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (s i)) (Finset.mem_univ i₀)]
  have h0 : g i₀ (s i₀) = (s i₀ : ℝ) * hybridWeight d n r i₀ (s i₀) := by simp [g]
  have hr : ∏ i ∈ Finset.univ.erase i₀, g i (s i) =
      ∏ i ∈ Finset.univ.erase i₀, hybridWeight d n r i (s i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [g, (Finset.mem_erase.mp hi).1]
  rw [h0, hr]; ring

private lemma eventually_effParam_ge_divisibleAtTop {M : ℕ} {d : Fin M → ℕ}
    (hd : ∀ i, 2 ≤ d i) (i : Fin M) (B : ℝ) :
    ∀ᶠ n : ℕ in divisibleAtTop d, B ≤ effParam n (d i) := by
  have hdi : (0 : ℝ) < (d i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
    linarith
  filter_upwards [(tendsto_natCast_atTop_atTop.mono_left (inf_le_left (b := _))).eventually
    (eventually_ge_atTop (B * ((d i : ℝ) - 1)))] with n hn
  rwa [effParam_apply, le_div_iff₀ hdi]

private lemma tsum_mul_hybridWeight_le {M : ℕ} {d : Fin M → ℕ} (hd : ∀ i, 2 ≤ d i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 1 ≤ n → (∀ i, d i ∣ n) → ∀ (r : ℕ) (j : Fin M),
      256 ≤ effParam n (d j) →
      ∑' u : ℕ, (u : ℝ) * hybridWeight d n r j u ≤ C * Real.sqrt (n : ℝ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := tsum_mul_rayleighDensity_le
  obtain ⟨C₂, hC₂, hbd₂⟩ := tsum_mul_abs_rayleighDensity_sub_exactStepProb_le
  refine ⟨C₁ + C₂, by positivity, fun {n} hn hdvd r j hqj256 ↦ ?_⟩
  have hqj1 : 1 ≤ effParam n (d j) := by linarith
  have hqj_le_n : effParam n (d j) ≤ (n : ℝ) := by
    rw [effParam_apply]
    have hd1 : (1 : ℝ) ≤ (d j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d j : ℝ) := by exact_mod_cast hd j
      linarith
    exact div_le_self (Nat.cast_nonneg n) hd1
  have hsqrt_le : Real.sqrt (effParam n (d j)) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hqj_le_n
  have hray := hbd₁ hqj1
  unfold hybridWeight; split_ifs with hlt
  · have herr := hbd₂ hn (hd j) (hdvd j) hqj256
    have hpow_le : (effParam n (d j)) ^ (3 / 8 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      ((Real.rpow_le_rpow_of_exponent_le hqj1 (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2)).trans
        (by rw [← Real.sqrt_eq_rpow])).trans hsqrt_le
    have hsum_e : Summable (fun u : ℕ ↦ (u : ℝ) * exactStepProb n (d j) u) := by
      simpa [hybridWeight, hlt] using summable_mul_hybridWeight hn hd r j
    have hsum_r := summable_mul_rayleighDensity (by linarith : 0 < effParam n (d j))
    have hsum_d := summable_mul_abs_rayleighDensity_sub_exactStepProb hn (hd j)
    calc ∑' u : ℕ, (u : ℝ) * exactStepProb n (d j) u
        ≤ (∑' u : ℕ, (u : ℝ) * rayleighDensity (effParam n (d j)) (u : ℝ)) +
            ∑' u : ℕ, (u : ℝ) * |rayleighDensity (effParam n (d j)) (u : ℝ) -
              exactStepProb n (d j) u| := by
          rw [← hsum_r.tsum_add hsum_d]
          exact hsum_e.tsum_le_tsum (fun u ↦ by
            have := neg_le_abs (rayleighDensity (effParam n (d j)) (u : ℝ) -
              exactStepProb n (d j) u)
            nlinarith [Nat.cast_nonneg (α := ℝ) u]) (hsum_r.add hsum_d)
      _ ≤ C₁ * Real.sqrt (n : ℝ) + C₂ * Real.sqrt (n : ℝ) :=
          add_le_add (hray.trans (mul_le_mul_of_nonneg_left hsqrt_le hC₁))
            (herr.trans (mul_le_mul_of_nonneg_left hpow_le hC₂))
      _ = (C₁ + C₂) * Real.sqrt (n : ℝ) := by ring
  · exact hray.trans ((mul_le_mul_of_nonneg_left hsqrt_le hC₁).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))

private lemma hybridSum_step_isLittleO {M : ℕ} (hM : 0 < M) {d : Fin M → ℕ} {lam : Fin M → ℝ}
    (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 < lam i) (k : Fin M) :
    (fun n : ℕ ↦ hybridSum d lam n (k.1 + 1) - hybridSum d lam n k.1)
      =o[divisibleAtTop d] fun n : ℕ ↦ Real.sqrt (n : ℝ) := by
  have hmem : ∀ᶠ n in divisibleAtTop d, 1 ≤ n ∧ ∀ i, d i ∣ n :=
    Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)
  let term : ℕ → (Fin M → ℕ) → ℝ := fun n s ↦
    (exactStepProb n (d k) (s k) - rayleighDensity (effParam n (d k)) (s k : ℝ)) *
      (∏ i ∈ Finset.univ.erase k, hybridWeight d n k.1 i (s i)) *
      tupleMin (fun i ↦ lam i * (s i : ℝ))
  have hstep_diff : ∀ {n : ℕ}, 1 ≤ n → (∀ i, d i ∣ n) →
      hybridSum d lam n (k.1 + 1) - hybridSum d lam n k.1 = ∑' s : Fin M → ℕ, term n s := by
    intro n hn hdvd
    rw [hybridSum, hybridSum, ← (summable_hybridSum_term hM hn hd hdvd hlam (k.1 + 1)).tsum_sub
      (summable_hybridSum_term hM hn hd hdvd hlam k.1)]
    refine tsum_congr fun s ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ hybridWeight d n (k.1 + 1) i (s i))
        (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ hybridWeight d n k.1 i (s i))
        (Finset.mem_univ k)]
    have hpeq : ∏ i ∈ Finset.univ.erase k, hybridWeight d n (k.1 + 1) i (s i) =
        ∏ i ∈ Finset.univ.erase k, hybridWeight d n k.1 i (s i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hne : i.1 ≠ k.1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp only [hybridWeight, show (i.1 < k.1 + 1) ↔ (i.1 < k.1) by omega]
    dsimp only [term]; rw [hpeq]
    simp only [hybridWeight, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false]; ring
  by_cases hM1 : M = 1
  · subst hM1; have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
    have ho := (isLittleO_tsum_mul_abs_rayleighDensity_sub_exactStepProb_sqrt hd 0).const_mul_left
      (lam 0)
    rw [Asymptotics.isLittleO_iff] at ho ⊢; intro c hc
    filter_upwards [hmem, ho hc] with n ⟨hn, hdvd⟩ hbd
    rw [hstep_diff hn hdvd, Real.norm_eq_abs]; rw [Real.norm_eq_abs] at hbd
    have hsum_eq : ∑' s : Fin 1 → ℕ, term n s =
        ∑' u : ℕ, (exactStepProb n (d 0) u - rayleighDensity (effParam n (d 0)) (u : ℝ)) *
          (lam 0 * (u : ℝ)) := by
      rw [← (Equiv.funUnique (Fin 1) ℕ).tsum_eq]
      refine tsum_congr fun s ↦ ?_
      have hmin : tupleMin (fun i : Fin 1 ↦ lam i * (s i : ℝ)) = lam 0 * (s 0 : ℝ) := by
        rw [tupleMin_eq_inf' ⟨0, Finset.mem_univ 0⟩]; simp
      dsimp only [term]; rw [hmin]; simp
    have hnorm : ∀ u : ℕ, ‖(exactStepProb n (d 0) u -
        rayleighDensity (effParam n (d 0)) (u : ℝ)) * (lam 0 * (u : ℝ))‖ =
        lam 0 * ((u : ℝ) * |rayleighDensity (effParam n (d 0)) (u : ℝ) -
          exactStepProb n (d 0) u|) := fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm,
        abs_of_nonneg (mul_nonneg (hlam 0).le (Nat.cast_nonneg u))]; ring
    have hsum_abs := ((summable_mul_abs_rayleighDensity_sub_exactStepProb hn (hd 0)).mul_left
      (lam 0)).congr fun u ↦ (hnorm u).symm
    have hrhs_nn : 0 ≤ lam 0 * ∑' u : ℕ, (u : ℝ) *
        |rayleighDensity (effParam n (d 0)) (u : ℝ) - exactStepProb n (d 0) u| :=
      mul_nonneg (hlam 0).le (tsum_nonneg fun u ↦ mul_nonneg (Nat.cast_nonneg u) (abs_nonneg _))
    rw [abs_of_nonneg hrhs_nn] at hbd; rw [hsum_eq]
    calc |∑' u : ℕ, (exactStepProb n (d 0) u - rayleighDensity (effParam n (d 0)) (u : ℝ)) *
            (lam 0 * (u : ℝ))|
        ≤ ∑' u : ℕ, ‖(exactStepProb n (d 0) u - rayleighDensity (effParam n (d 0)) (u : ℝ)) *
            (lam 0 * (u : ℝ))‖ := norm_tsum_le_tsum_norm hsum_abs
      _ = lam 0 * ∑' u : ℕ, (u : ℝ) *
            |rayleighDensity (effParam n (d 0)) (u : ℝ) - exactStepProb n (d 0) u| := by
          rw [← tsum_mul_left]; exact tsum_congr hnorm
      _ ≤ c * ‖Real.sqrt (n : ℝ)‖ := hbd
  · have hM2 : 2 ≤ M := by omega
    let j : Fin M := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, hM⟩
    have hjk : j ≠ k := by
      intro heq; dsimp only [j] at heq; split_ifs at heq with hk0
      · have := congrArg Fin.val heq; dsimp only at this; omega
      · have := congrArg Fin.val heq; dsimp only at this; exact hk0 this.symm
    obtain ⟨C, _, hmul_bd⟩ := tsum_mul_hybridWeight_le hd
    have hq256_all : ∀ᶠ n : ℕ in divisibleAtTop d, ∀ i : Fin M, 256 ≤ effParam n (d i) :=
      Filter.eventually_all.mpr fun i ↦ eventually_effParam_ge_divisibleAtTop hd i 256
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hsmall : ∀ᶠ n : ℕ in divisibleAtTop d, lam j * C * (7 : ℝ) ^ M *
        (∑' u : ℕ, |rayleighDensity (effParam n (d k)) (u : ℝ) - exactStepProb n (d k) u|) ≤ c := by
      have ht := (tendsto_tsum_abs_rayleighDensity_sub_exactStepProb_zero hd k).const_mul
        (lam j * C * (7 : ℝ) ^ M)
      rw [mul_zero] at ht; exact ht.eventually (Iic_mem_nhds hc)
    filter_upwards [hmem, hq256_all, hsmall] with n ⟨hn, hdvd⟩ hq256 hsm
    rw [hstep_diff hn hdvd, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    let errK : ℝ := ∑' u : ℕ, |rayleighDensity (effParam n (d k)) (u : ℝ) - exactStepProb n (d k) u|
    let g : Fin M → ℕ → ℝ := fun i u ↦
      if i = k then |rayleighDensity (effParam n (d k)) (u : ℝ) - exactStepProb n (d k) u|
      else if i = j then (u : ℝ) * hybridWeight d n k.1 j u else hybridWeight d n k.1 i u
    have hg_nn : ∀ i u, 0 ≤ g i u := fun i u ↦ by
      dsimp only [g]; split_ifs
      · exact abs_nonneg _
      · exact mul_nonneg (Nat.cast_nonneg u) (hybridWeight_nonneg hn hd hdvd k.1 j u)
      · exact hybridWeight_nonneg hn hd hdvd k.1 i u
    have hg_sum : ∀ i, Summable (g i) := fun i ↦ by
      dsimp only [g]; split_ifs
      · exact summable_abs_rayleighDensity_sub_exactStepProb hn (hd k)
      · exact summable_mul_hybridWeight hn hd k.1 j
      · exact summable_hybridWeight hn hd k.1 i
    have hdom : ∀ s : Fin M → ℕ, ‖term n s‖ ≤ lam j * ∏ i : Fin M, g i (s i) := fun s ↦ by
      have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨k, Finset.mem_univ k⟩
      have hmin_nn : 0 ≤ tupleMin (fun i ↦ lam i * (s i : ℝ)) := by
        rw [tupleMin_eq_inf' hne]
        exact Finset.le_inf' hne _ fun i _ ↦ mul_nonneg (hlam i).le (Nat.cast_nonneg (s i))
      have hmin_le : tupleMin (fun i ↦ lam i * (s i : ℝ)) ≤ lam j * (s j : ℝ) := by
        rw [tupleMin_eq_inf' hne]; exact Finset.inf'_le _ (Finset.mem_univ j)
      have hprod_nn : 0 ≤ ∏ i ∈ Finset.univ.erase k, hybridWeight d n k.1 i (s i) :=
        Finset.prod_nonneg fun i _ ↦ hybridWeight_nonneg hn hd hdvd k.1 i (s i)
      dsimp only [term]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sub_comm, abs_of_nonneg hprod_nn,
        abs_of_nonneg hmin_nn]
      refine (mul_le_mul_of_nonneg_left hmin_le (mul_nonneg (abs_nonneg _) hprod_nn)).trans_eq ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (s i)) (Finset.mem_univ k),
        ← Finset.mul_prod_erase (Finset.univ.erase k) (fun i ↦ g i (s i))
          (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩),
        ← Finset.mul_prod_erase (Finset.univ.erase k) (fun i ↦ hybridWeight d n k.1 i (s i))
          (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)]
      have hgk : g k (s k) = |rayleighDensity (effParam n (d k)) (s k : ℝ) -
          exactStepProb n (d k) (s k)| := by simp [g]
      have hgj : g j (s j) = (s j : ℝ) * hybridWeight d n k.1 j (s j) := by simp [g, hjk]
      have hrest : ∏ i ∈ (Finset.univ.erase k).erase j, g i (s i) =
          ∏ i ∈ (Finset.univ.erase k).erase j, hybridWeight d n k.1 i (s i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp [g, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
      rw [hgk, hgj, hrest]; ring
    have hprod_g := summable_and_tsum_pi_prod_of_nonneg hg_nn hg_sum
    have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
      (hprod_g.1.mul_left (lam j))
    have hgj_le : ∑' u : ℕ, g j u ≤ C * Real.sqrt (n : ℝ) := by
      have : g j = fun u : ℕ ↦ (u : ℝ) * hybridWeight d n k.1 j u := funext fun u ↦ by simp [g, hjk]
      rw [this]; exact hmul_bd hn hdvd k.1 j (hq256 j)
    have hrest_le : ∏ i ∈ (Finset.univ.erase k).erase j, ∑' u : ℕ, g i u ≤ (7 : ℝ) ^ M := by
      have hle : ∏ i ∈ (Finset.univ.erase k).erase j, ∑' u : ℕ, g i u ≤
          ∏ _i ∈ (Finset.univ.erase k).erase j, (7 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ ↦ tsum_nonneg fun u ↦ hg_nn i u) fun i hi ↦ by
          have : g i = hybridWeight d n k.1 i := funext fun u ↦ by
            simp [g, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
          rw [this]; unfold hybridWeight; split_ifs
          · rw [tsum_exactStepProb_eq_one hn (hdvd i)]; norm_num
          · have hqi1 : 1 ≤ effParam n (d i) := by linarith [hq256 i]
            have h6 : 6 / Real.sqrt (effParam n (d i)) ≤ 6 :=
              div_le_self (by norm_num) (Real.one_le_sqrt.mpr hqi1)
            linarith [tsum_rayleighDensity_le (by linarith : 0 < effParam n (d i))]
      rw [Finset.prod_const] at hle
      exact hle.trans (pow_le_pow_right₀ (by norm_num)
        ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin M)))
    have hprod_split : ∏ i : Fin M, ∑' u : ℕ, g i u =
        errK * ((∑' u : ℕ, g j u) * ∏ i ∈ (Finset.univ.erase k).erase j, ∑' u : ℕ, g i u) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ∑' u : ℕ, g i u) (Finset.mem_univ k),
        ← Finset.mul_prod_erase (Finset.univ.erase k) (fun i ↦ ∑' u : ℕ, g i u)
          (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)]
      congr 1; exact tsum_congr fun u ↦ by simp [g]
    have hlamj_nn : 0 ≤ lam j := (hlam j).le
    have hk_nn : 0 ≤ errK := tsum_nonneg fun _ ↦ abs_nonneg _
    have hgj_nn : 0 ≤ ∑' u : ℕ, g j u := tsum_nonneg fun u ↦ hg_nn j u
    have hrest_nn : 0 ≤ ∏ i ∈ (Finset.univ.erase k).erase j, ∑' u : ℕ, g i u :=
      Finset.prod_nonneg fun i _ ↦ tsum_nonneg fun u ↦ hg_nn i u
    calc |∑' s : Fin M → ℕ, term n s|
        ≤ ∑' s : Fin M → ℕ, ‖term n s‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' s : Fin M → ℕ, lam j * ∏ i : Fin M, g i (s i) :=
          hsum_norm.tsum_le_tsum hdom (hprod_g.1.mul_left (lam j))
      _ = lam j * (errK * ((∑' u : ℕ, g j u) *
            ∏ i ∈ (Finset.univ.erase k).erase j, ∑' u : ℕ, g i u)) := by
          rw [tsum_mul_left, hprod_g.2, hprod_split]
      _ ≤ lam j * (errK * ((C * Real.sqrt (n : ℝ)) * (7 : ℝ) ^ M)) := by gcongr
      _ = lam j * C * (7 : ℝ) ^ M * errK * Real.sqrt (n : ℝ) := by ring
      _ ≤ c * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hsm (Real.sqrt_nonneg _)

/-- The difference between the exact expected minimum running time on $\Omega$ and the
Rayleigh-approximated multi-sum $T_{d, \lambda}(n)$ is $o(\sqrt{n})$ along `divisibleAtTop d`
whenever $M \ge 1$, $d_i \ge 2$, and $\lambda_i > 0$ for all $i$. -/
theorem integral_minRunningTime_sub_rayleighApproxTime_isLittleO {M : ℕ} (hM : 0 < M)
    {d : Fin M → ℕ} {lam : Fin M → ℝ} (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 < lam i) :
    (fun n : ℕ ↦ (∫ ω, minRunningTime lam ω ∂(probMeasure M n d)) -
      rayleighApproxTime d lam n) =o[divisibleAtTop d] fun n : ℕ ↦ Real.sqrt (n : ℝ) := by
  have hfin : ∀ S : Finset (Fin M),
      (fun n : ℕ ↦ ∑ k ∈ S, (hybridSum d lam n (k.1 + 1) - hybridSum d lam n k.1))
        =o[divisibleAtTop d] fun n : ℕ ↦ Real.sqrt (n : ℝ) := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      exact ((hybridSum_step_isLittleO hM hd hlam k).add ih).congr'
        (Eventually.of_forall fun n ↦ by simp [Finset.sum_insert hk]) EventuallyEq.rfl
  refine (hfin Finset.univ).congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)]
    with n ⟨hn, hdvd⟩
  have hd' : ∀ i, 1 ≤ d i ∧ d i ∣ n := fun i ↦ ⟨by have := hd i; omega, hdvd i⟩
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ hybridSum d lam n (r + 1) - hybridSum d lam n r),
    Finset.sum_range_sub (fun r ↦ hybridSum d lam n r) M,
    integral_minRunningTime_eq_tsum hn hd' lam,
    show hybridSum d lam n 0 = rayleighApproxTime d lam n by
      simp [hybridSum, hybridWeight, rayleighApproxTime_def]]
  congr 1
  refine tsum_congr fun s ↦ congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [probMeasure_stepCount_eq hn hd' i (s i)]; simp [hybridWeight, i.isLt]

/-- Asymptotic equivalence between the exact expected minimum running time and the
Rayleigh-approximated multi-sum $T_{d, \lambda}(n)$ along `divisibleAtTop d`. -/
theorem integral_minRunningTime_isEquivalent_rayleighApproxTime {M : ℕ} (hM : 0 < M)
    {d : Fin M → ℕ} {lam : Fin M → ℝ} (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 < lam i) :
    (fun n : ℕ ↦ ∫ ω, minRunningTime lam ω ∂(probMeasure M n d)) ~[divisibleAtTop d]
      rayleighApproxTime d lam := by
  let c : ℝ := Real.sqrt (Real.pi / 2) *
    (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < c := mul_pos (Real.sqrt_pos.mpr (by positivity))
    (Real.rpow_pos_of_pos (Finset.sum_pos (fun i _ ↦ div_pos (sub_pos.mpr (by
      exact_mod_cast (by have := hd i; omega : 1 < d i))) (sq_pos_of_pos (hlam i)))
      ⟨⟨0, hM⟩, Finset.mem_univ _⟩) _)
  have hsqrt_O : (fun n : ℕ ↦ Real.sqrt (n : ℝ)) =O[divisibleAtTop d]
      fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) *
        (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨c⁻¹, Eventually.of_forall fun n ↦ ?_⟩
    have hlead : Real.sqrt (Real.pi * (n : ℝ) / 2) *
        (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ)) = c * Real.sqrt (n : ℝ) := by
      dsimp only [c]; rw [show Real.pi * (n : ℝ) / 2 = (Real.pi / 2) * (n : ℝ) by ring,
        Real.sqrt_mul (by positivity)]; ring
    rw [hlead, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.sqrt_nonneg _)),
      ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  exact (integral_minRunningTime_sub_rayleighApproxTime_isLittleO hM hd hlam).trans_isBigO
    (hsqrt_O.trans (rayleighApproxTime_isEquivalent_divisibleAtTop hM hd hlam).symm.isBigO)

/-- Asymptotic expected minimum running time across $M \ge 1$ parallel machines in the
all-branching regime $\forall i,\, 2 \le d_i$ with $\lambda_i > 0$. -/
theorem expected_minRunningTime_isEquivalent_of_two_le {M : ℕ} (hM : 0 < M)
    {d : Fin M → ℕ} {lam : Fin M → ℝ} (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 < lam i) :
    (fun n : ℕ ↦ ∫ ω, minRunningTime lam ω ∂(probMeasure M n d)) ~[divisibleAtTop d]
      fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) *
        (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ)) :=
  (integral_minRunningTime_isEquivalent_rayleighApproxTime hM hd hlam).trans
    (rayleighApproxTime_isEquivalent_divisibleAtTop hM hd hlam)

/-! ### 2. Sharp Theorem 1 Allowing Mixed `d_i = 1` Coordinates -/

private lemma tsum_cube_mul_exp_neg_div_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℝ}, 1 ≤ q →
      ∑' m : ℕ, (m : ℝ) ^ 3 * Real.exp (-(m : ℝ) ^ 2 / (2 * q)) ≤ C * q ^ 2 := by
  have hsum_blk : Summable (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(r : ℝ) ^ 2 / 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
      (((summable_nat_pow_mul_exp_neg_div 3 one_pos).mul_left (8 : ℝ)).add
        (summable_nat_pow_mul_exp_neg_div 0 one_pos))
    have hcube : ((r + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * (r : ℝ) ^ 3 + 1 := by
      push_cast; rcases le_or_gt (r : ℝ) 1 with hr1 | hr1
      · have hr0 : r = 0 ∨ r = 1 := by
          have : r ≤ 1 := by exact_mod_cast hr1
          omega
        rcases hr0 with rfl | rfl <;> norm_num
      · nlinarith [sq_nonneg ((r : ℝ) - 1)]
    have he : -(r : ℝ) ^ 2 / (2 * (1 : ℝ)) = -(r : ℝ) ^ 2 / 2 := by ring
    simp only [pow_zero, one_mul, he]; nlinarith [Real.exp_pos (-(r : ℝ) ^ 2 / 2)]
  let C_blk : ℝ := ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(r : ℝ) ^ 2 / 2)
  have hC_nn : 0 ≤ C_blk := tsum_nonneg fun _ ↦ by positivity
  refine ⟨16 * C_blk, by positivity, fun {q} hq ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  set K : ℕ := ⌈Real.sqrt q⌉₊
  have hK_ge : Real.sqrt q ≤ (K : ℝ) := Nat.le_ceil (Real.sqrt q)
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hq0)
  have hK_le : (K : ℝ) ≤ 2 * Real.sqrt q := by
    linarith [Real.one_le_sqrt.mpr hq, Nat.ceil_lt_add_one (Real.sqrt_nonneg q)]
  let eK : ℕ ≃ ℕ × Fin K :=
    { toFun := fun m ↦ (m / K, ⟨m % K, Nat.mod_lt m hK_pos⟩)
      invFun := fun p ↦ p.1 * K + p.2.1
      left_inv := fun m ↦ by dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]
      right_inv := fun ⟨r, b⟩ ↦ Prod.ext
        (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt b.isLt,
          add_zero])
        (Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt])) }
  let f : ℕ → ℝ := fun m ↦ (m : ℝ) ^ 3 * Real.exp (-(m : ℝ) ^ 2 / (2 * q))
  have hsum_lhs : Summable (fun p : ℕ × Fin K ↦ f (eK.symm p)) :=
    (summable_nat_pow_mul_exp_neg_div 3 hq0).comp_injective eK.symm.injective
  have hsum_rhs : Summable (fun p : ℕ × Fin K ↦
      (K : ℝ) ^ 3 * (((p.1 + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(p.1 : ℝ) ^ 2 / 2))) :=
    ((hsum_blk.mul_left ((K : ℝ) ^ 3)).mul_of_nonneg
      (hasSum_fintype (fun _ : Fin K ↦ (1 : ℝ))).summable (fun _ ↦ by positivity)
      (fun _ ↦ zero_le_one)).congr fun _ ↦ mul_one _
  have hpt : ∀ p : ℕ × Fin K, f (eK.symm p) ≤
      (K : ℝ) ^ 3 * (((p.1 + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(p.1 : ℝ) ^ 2 / 2)) := fun ⟨r, b⟩ ↦ by
    have hm_le : ((r * K + b.1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (K : ℝ) := by
      exact_mod_cast (show r * K + b.1 ≤ (r + 1) * K by rw [Nat.add_mul, one_mul]; omega)
    have hm_ge : (r : ℝ) * Real.sqrt q ≤ ((r * K + b.1 : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hK_ge (Nat.cast_nonneg r)).trans
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) b.1])
    have hsq_ge : (r : ℝ) ^ 2 * q ≤ ((r * K + b.1 : ℕ) : ℝ) ^ 2 := by
      calc (r : ℝ) ^ 2 * q = ((r : ℝ) * Real.sqrt q) ^ 2 := by rw [mul_pow, Real.sq_sqrt hq0.le]
        _ ≤ ((r * K + b.1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm_ge 2
    have hexp_le : Real.exp (-((r * K + b.1 : ℕ) : ℝ) ^ 2 / (2 * q)) ≤
        Real.exp (-(r : ℝ) ^ 2 / 2) := Real.exp_le_exp.mpr <| by
      rw [show -(r : ℝ) ^ 2 / 2 = -((r : ℝ) ^ 2 * q) / (2 * q) by field_simp [hq0.ne']]
      exact div_le_div_of_nonneg_right (neg_le_neg hsq_ge) (by positivity)
    have hcube_le : ((r * K + b.1 : ℕ) : ℝ) ^ 3 ≤ (K : ℝ) ^ 3 * ((r + 1 : ℕ) : ℝ) ^ 3 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 3).trans_eq (by ring)
    exact (mul_le_mul hcube_le hexp_le (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hK4 : (K : ℝ) ^ 4 ≤ 16 * q ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 4).trans_eq
      (by rw [show (2 * Real.sqrt q) ^ 4 = 16 * (Real.sqrt q ^ 2) ^ 2 by ring, Real.sq_sqrt hq0.le])
  calc ∑' m : ℕ, f m = ∑' p : ℕ × Fin K, f (eK.symm p) := (eK.symm.tsum_eq f).symm
    _ ≤ ∑' p : ℕ × Fin K, (K : ℝ) ^ 3 * (((p.1 + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-(p.1 : ℝ) ^ 2 / 2)) :=
        hsum_lhs.tsum_le_tsum hpt hsum_rhs
    _ = (K : ℝ) ^ 4 * C_blk := by
        rw [hsum_rhs.tsum_prod]
        simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
    _ ≤ 16 * C_blk * q ^ 2 := by nlinarith

private lemma sum_exactStepProb_mul_sq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ}, 1 ≤ n → 2 ≤ d → d ∣ n →
      ∑ u ∈ Finset.range (n + 2), exactStepProb n d u * (u : ℝ) ^ 2 ≤ C * (n : ℝ) := by
  obtain ⟨C_c, hCc_nn, hcube⟩ := tsum_cube_mul_exp_neg_div_le
  refine ⟨4 + 81 * C_c, by positivity, fun {n d} hn hd hdn ↦ ?_⟩
  set q : ℝ := effParam n d
  have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) hdn
  have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hq1 : 1 ≤ q := by
    dsimp only [q]; rw [effParam_apply, one_le_div (by linarith)]
    have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
    linarith
  have hq0 : 0 < q := by linarith
  have hq_le_n : q ≤ (n : ℝ) := by
    dsimp only [q]; rw [effParam_apply]; exact div_le_self (Nat.cast_nonneg n) hd1_ge1
  rw [show n + 2 = 3 + (n - 1) by omega, Finset.sum_range_add]
  have hhead : ∑ u ∈ Finset.range 3, exactStepProb n d u * (u : ℝ) ^ 2 ≤ 4 := by
    calc ∑ u ∈ Finset.range 3, exactStepProb n d u * (u : ℝ) ^ 2
        ≤ (∑ u ∈ Finset.range 3, exactStepProb n d u) * 4 := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun u hu ↦ ?_
          have hu2 : (u : ℝ) ≤ 2 := by
            exact_mod_cast (by have := Finset.mem_range.mp hu; omega : u ≤ 2)
          exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) u])
            (exactStepProb_nonneg hn (by omega) hdn)
      _ ≤ (∑ u ∈ Finset.range (n + 2), exactStepProb n d u) * 4 := by
          gcongr; exacts [fun _ _ _ ↦ exactStepProb_nonneg hn (by omega) hdn, by omega]
      _ = 4 := by rw [sum_exactStepProb_eq_one hn hdn, one_mul]
  let f : ℕ → ℝ := fun m ↦ (m : ℝ) ^ 3 * Real.exp (-(m : ℝ) ^ 2 / (2 * q))
  have htail_pt : ∀ k : ℕ, exactStepProb n d (3 + k) * ((3 + k : ℕ) : ℝ) ^ 2 ≤
      (81 / q) * f (k + 1) := fun k ↦ by
    set u : ℕ := 3 + k
    let E : ℝ := Real.exp (-((u : ℝ) - 1) * ((u : ℝ) - 2) / (2 * q))
    have hu_cast : (u : ℝ) = ((k + 1 : ℕ) : ℝ) + 2 := by dsimp only [u]; push_cast; ring
    have hm1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hexp_arg : -((u : ℝ) - 1) * ((u : ℝ) - 2) ≤ -((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [hu_cast]; nlinarith
    have hP_le : exactStepProb n d u ≤ (3 * (u : ℝ) / q) * E := by
      have habs := (abs_le.mp (abs_rayleighDensity_sub_exactStepProb_le_exp hn hd hdn u)).1
      have hQ_le : rayleighDensity q (u : ℝ) ≤ ((u : ℝ) / q) * E := by
        rw [rayleighDensity_apply]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (by nlinarith) (by positivity))) (by positivity)
      have h3 : (3 * (u : ℝ) / q) * E = ((u : ℝ) / q) * E + (2 * (u : ℝ) / q) * E := by ring
      linarith
    calc exactStepProb n d u * (u : ℝ) ^ 2
        ≤ (3 / q) * ((u : ℝ) ^ 3 * E) :=
          (mul_le_mul_of_nonneg_right hP_le (sq_nonneg _)).trans_eq (by ring)
      _ ≤ (3 / q) * ((3 * ((k + 1 : ℕ) : ℝ)) ^ 3 *
            Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / (2 * q))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg u)
            (by linarith) 3) (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hexp_arg
            (by positivity))) (Real.exp_pos _).le (by positivity)) (by positivity)
      _ = (81 / q) * f (k + 1) := by dsimp only [f]; ring
  have hle_tsum : ∑ k ∈ Finset.range (n - 1), f (k + 1) ≤ ∑' m : ℕ, f m := by
    rw [(Finset.sum_image (f := f) (g := fun k : ℕ ↦ k + 1)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)).symm]
    exact (summable_nat_pow_mul_exp_neg_div 3 hq0).sum_le_tsum _ fun _ _ ↦ by positivity
  have htail : ∑ k ∈ Finset.range (n - 1), exactStepProb n d (3 + k) * ((3 + k : ℕ) : ℝ) ^ 2 ≤
      81 * C_c * (n : ℝ) := by
    calc _ ≤ (81 / q) * ∑ k ∈ Finset.range (n - 1), f (k + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ htail_pt k
      _ ≤ (81 / q) * (C_c * q ^ 2) :=
          mul_le_mul_of_nonneg_left (hle_tsum.trans (hcube hq1)) (by positivity)
      _ = 81 * C_c * q := by field_simp [hq0.ne']
      _ ≤ 81 * C_c * (n : ℝ) := by gcongr
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma sum_piFinset_prod_marginal {M n : ℕ} {d : Fin M → ℕ}
    (hn : 1 ≤ n) (hdvd : ∀ i, d i ∣ n) (A : Finset (Fin M)) (g : (Fin M → ℕ) → ℝ)
    (hg : ∀ s₁ s₂ : Fin M → ℕ, (∀ i ∈ A, s₁ i = s₂ i) → g s₁ = g s₂) :
    ∑ s ∈ (Fintype.piFinset fun _ : Fin M ↦ Finset.range (n + 2)),
        (∏ i : Fin M, exactStepProb n (d i) (s i)) * g s =
      ∑ sA ∈ (Fintype.piFinset fun _ : A ↦ Finset.range (n + 2)),
        (∏ i : A, exactStepProb n (d i.1) (sA i)) *
          g (fun i ↦ if h : i ∈ A then sA ⟨i, h⟩ else 0) := by
  classical
  let SA : Finset (A → ℕ) := Fintype.piFinset fun _ : A ↦ Finset.range (n + 2)
  let SAc : Finset (↥Aᶜ → ℕ) := Fintype.piFinset fun _ : ↥Aᶜ ↦ Finset.range (n + 2)
  have hbij : ∑ s ∈ (Fintype.piFinset fun _ : Fin M ↦ Finset.range (n + 2)),
        (∏ i : Fin M, exactStepProb n (d i) (s i)) * g s =
      ∑ p ∈ SA ×ˢ SAc, ((∏ i : A, exactStepProb n (d i.1) (p.1 i)) *
        (∏ i : ↥Aᶜ, exactStepProb n (d i.1) (p.2 i))) *
        g (fun i ↦ if h : i ∈ A then p.1 ⟨i, h⟩ else 0) := by
    refine Finset.sum_bij (fun s _ ↦ (fun i : A ↦ s i.1, fun i : ↥Aᶜ ↦ s i.1))
      (fun s hs ↦ Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          (Fintype.mem_piFinset.mp hs) i.1,
        Fintype.mem_piFinset.mpr fun i ↦ (Fintype.mem_piFinset.mp hs) i.1⟩)
      (fun s₁ _ s₂ _ heq ↦ funext fun i ↦ by
        by_cases hi : i ∈ A
        · exact congrFun (congrArg Prod.fst heq) ⟨i, hi⟩
        · exact congrFun (congrArg Prod.snd heq) ⟨i, Finset.mem_compl.mpr hi⟩)
      (fun p hp ↦ ⟨fun i ↦ if h : i ∈ A then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩,
        Fintype.mem_piFinset.mpr fun i ↦ by
          by_cases h : i ∈ A
          · simp only [dite_eq_left h]
            exact (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).1) ⟨i, h⟩
          · simp only [dite_eq_right h]
            exact (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2)
              ⟨i, Finset.mem_compl.mpr h⟩,
        Prod.ext (funext fun i ↦ by simp [i.2])
          (funext fun i ↦ by simp [Finset.mem_compl.mp i.2])⟩) (fun s _ ↦ ?_)
    have hprod : ∏ i : Fin M, exactStepProb n (d i) (s i) =
        (∏ i : A, exactStepProb n (d i.1) (s i.1)) *
          ∏ i : ↥Aᶜ, exactStepProb n (d i.1) (s i.1) := by
      rw [Finset.prod_coe_sort A (fun i ↦ exactStepProb n (d i) (s i)),
        Finset.prod_coe_sort Aᶜ (fun i ↦ exactStepProb n (d i) (s i)), Finset.prod_mul_prod_compl]
    rw [hprod, hg s (fun i ↦ if h : i ∈ A then s i else 0) fun i hi ↦ by simp [hi]]
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun sA _ ↦ ?_
  have hfac : ∑ sAc ∈ SAc, ((∏ i : A, exactStepProb n (d i.1) (sA i)) *
        (∏ i : ↥Aᶜ, exactStepProb n (d i.1) (sAc i))) *
        g (fun i ↦ if h : i ∈ A then sA ⟨i, h⟩ else 0) =
      (∑ sAc ∈ SAc, ∏ i : ↥Aᶜ, exactStepProb n (d i.1) (sAc i)) *
        ((∏ i : A, exactStepProb n (d i.1) (sA i)) *
          g (fun i ↦ if h : i ∈ A then sA ⟨i, h⟩ else 0)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac, show ∑ sAc ∈ SAc, ∏ i : ↥Aᶜ, exactStepProb n (d i.1) (sAc i) = 1 by
    rw [← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun i _ ↦ sum_exactStepProb_eq_one hn (hdvd i.1), one_mul]

private lemma sum_indegree_one_pair_le {M n : ℕ} {d : Fin M → ℕ} {lam : Fin M → ℝ}
    (hn : 1 ≤ n) (hdvd : ∀ i, d i ∣ n) (hlam : ∀ i, 0 < lam i)
    {i₀ i₁ : Fin M} (hi₀ : 2 ≤ d i₀) (hdi₁ : d i₁ = 1) {C₀ : ℝ}
    (hsq : ∑ u ∈ Finset.range (n + 2), exactStepProb n (d i₀) u * (u : ℝ) ^ 2 ≤ C₀ * (n : ℝ)) :
    ∑ s ∈ (Fintype.piFinset fun _ : Fin M ↦ Finset.range (n + 2)),
        (∏ i : Fin M, exactStepProb n (d i) (s i)) *
          (if lam i₁ * (s i₁ : ℝ) < lam i₀ * (s i₀ : ℝ) then lam i₀ * (s i₀ : ℝ) else 0) ≤
      C₀ * (lam i₀) ^ 2 / lam i₁ := by
  classical
  have hne01 : i₀ ≠ i₁ := fun h ↦ by subst h; omega
  let P : Finset (Fin M) := {i₀, i₁}
  have hi₀P : i₀ ∈ P := by simp [P]
  have hi₁P : i₁ ∈ P := by simp [P]
  let ind : ℕ → ℕ → ℝ := fun u v ↦
    if lam i₁ * (v : ℝ) < lam i₀ * (u : ℝ) then lam i₀ * (u : ℝ) else 0
  have hp1 : ∀ v : ℕ, exactStepProb n 1 v = if 1 ≤ v ∧ v ≤ n then (n : ℝ)⁻¹ else 0 := fun v ↦ by
    have hd : ∀ j : Fin 1, 1 ≤ (fun _ : Fin 1 ↦ 1) j ∧ (fun _ : Fin 1 ↦ 1) j ∣ n :=
      fun _ ↦ ⟨le_rfl, one_dvd n⟩
    rw [← probMeasure_stepCount_eq hn hd 0 v]
    exact probMeasure_stepCount_eq_of_indegree_one hn hd rfl v
  change ∑ s ∈ (Fintype.piFinset fun _ : Fin M ↦ Finset.range (n + 2)),
    (∏ i : Fin M, exactStepProb n (d i) (s i)) * ind (s i₀) (s i₁) ≤ _
  rw [sum_piFinset_prod_marginal hn hdvd P (fun s ↦ ind (s i₀) (s i₁))
    (fun _ _ h ↦ by rw [h i₀ hi₀P, h i₁ hi₁P])]
  have hdouble : ∑ sP ∈ (Fintype.piFinset fun _ : P ↦ Finset.range (n + 2)),
        (∏ i : P, exactStepProb n (d i.1) (sP i)) *
          ind (if h : i₀ ∈ P then sP ⟨i₀, h⟩ else 0) (if h : i₁ ∈ P then sP ⟨i₁, h⟩ else 0) =
      ∑ u ∈ Finset.range (n + 2), exactStepProb n (d i₀) u *
        ∑ v ∈ Finset.range (n + 2), exactStepProb n 1 v * ind u v := by
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun sP _ ↦ (sP ⟨i₀, hi₀P⟩, sP ⟨i₁, hi₁P⟩))
      (fun sP hsP ↦ Finset.mem_product.mpr
        ⟨(Fintype.mem_piFinset.mp hsP) ⟨i₀, hi₀P⟩, (Fintype.mem_piFinset.mp hsP) ⟨i₁, hi₁P⟩⟩)
      (fun s₁ _ s₂ _ heq ↦ funext fun ⟨x, hx⟩ ↦ by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact congrArg Prod.fst heq
        · exact congrArg Prod.snd heq)
      (fun ⟨u, v⟩ huv ↦ ⟨fun x ↦ if x.1 = i₀ then u else v,
        Fintype.mem_piFinset.mpr fun x ↦ by
          split_ifs
          · exact (Finset.mem_product.mp huv).1
          · exact (Finset.mem_product.mp huv).2,
        Prod.ext (by simp) (by simp [hne01.symm])⟩) (fun sP _ ↦ ?_)
    have hunivP : (Finset.univ : Finset P) = {⟨i₀, hi₀P⟩, ⟨i₁, hi₁P⟩} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        Subtype.mk.injEq, true_iff]; simpa [P] using hx
    rw [hunivP, Finset.prod_pair (fun h ↦ hne01 (congrArg Subtype.val h)), hdi₁,
      dite_eq_left hi₀P, dite_eq_left hi₁P]; ring
  rw [hdouble]
  have hinner : ∀ u : ℕ, ∑ v ∈ Finset.range (n + 2), exactStepProb n 1 v * ind u v ≤
      ((lam i₀) ^ 2 / (lam i₁ * (n : ℝ))) * (u : ℝ) ^ 2 := fun u ↦ by
    let x : ℝ := (lam i₀ / lam i₁) * (u : ℝ)
    let T : Finset ℕ := (Finset.range (n + 2)).filter
      fun v ↦ (1 ≤ v ∧ v ≤ n) ∧ lam i₁ * (v : ℝ) < lam i₀ * (u : ℝ)
    have hsumT : ∑ v ∈ Finset.range (n + 2), exactStepProb n 1 v * ind u v =
        (#T : ℝ) * ((n : ℝ)⁻¹ * (lam i₀ * (u : ℝ))) := by
      rw [← Finset.sum_subset (s₁ := T) (Finset.filter_subset _ _)]
      · calc ∑ v ∈ T, exactStepProb n 1 v * ind u v
            = ∑ _v ∈ T, (n : ℝ)⁻¹ * (lam i₀ * (u : ℝ)) := Finset.sum_congr rfl fun v hv ↦ by
                have h := (Finset.mem_filter.mp hv).2
                simp only [ind, hp1, ite_eq_left h.1, ite_eq_left h.2]
          _ = (#T : ℝ) * ((n : ℝ)⁻¹ * (lam i₀ * (u : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      · intro v hv hvT; rw [hp1 v]; dsimp only [ind]
        by_cases h1 : 1 ≤ v ∧ v ≤ n
        · by_cases h2 : lam i₁ * (v : ℝ) < lam i₀ * (u : ℝ)
          · exact absurd (Finset.mem_filter.mpr ⟨hv, h1, h2⟩) hvT
          · simp [h1, h2]
        · simp [h1]
    have hT_sub : T ⊆ Finset.Icc 1 ⌊x⌋₊ := fun v hv ↦ by
      have h := (Finset.mem_filter.mp hv).2
      have hv_lt : (v : ℝ) < x := by
        dsimp only [x]; rw [div_mul_eq_mul_div, lt_div_iff₀' (hlam i₁)]; exact h.2
      exact Finset.mem_Icc.mpr ⟨h.1.1, Nat.le_floor hv_lt.le⟩
    have hcardT : (#T : ℝ) ≤ x := by
      have h1 : #T ≤ ⌊x⌋₊ := by
        have := Finset.card_le_card hT_sub; rw [Nat.card_Icc] at this; omega
      exact (Nat.cast_le.mpr h1).trans
        (Nat.floor_le (mul_nonneg (div_nonneg (hlam i₀).le (hlam i₁).le) (Nat.cast_nonneg u)))
    rw [hsumT]
    exact (mul_le_mul_of_nonneg_right hcardT (by have := hlam i₀; positivity)).trans_eq
      (by dsimp only [x]; field_simp [(hlam i₁).ne', (by positivity : (n : ℝ) ≠ 0)])
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc ∑ u ∈ Finset.range (n + 2), exactStepProb n (d i₀) u *
          ∑ v ∈ Finset.range (n + 2), exactStepProb n 1 v * ind u v
      ≤ ((lam i₀) ^ 2 / (lam i₁ * (n : ℝ))) *
          ∑ u ∈ Finset.range (n + 2), exactStepProb n (d i₀) u * (u : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
        exact (mul_le_mul_of_nonneg_left (hinner u)
          (exactStepProb_nonneg hn (by omega) (hdvd i₀))).trans_eq (by ring)
    _ ≤ ((lam i₀) ^ 2 / (lam i₁ * (n : ℝ))) * (C₀ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq (by have := hlam i₁; positivity)
    _ = C₀ * (lam i₀) ^ 2 / lam i₁ := by field_simp [(hlam i₁).ne', hn_pos.ne']

/-- Asymptotic expected minimum running time across $M$ independent parallel machines in sharp
generality: whenever every machine has $d_i \ge 1$ and at least one machine satisfies $d_i \ge 2$
(with $\lambda_i > 0$ for all $i$),
$$\mathbb{E}\Bigl(\min_{i=1}^M X_i\Bigr) \sim \sqrt{\frac{\pi n}{2}}
  \Bigl(\sum_{i=1}^M \frac{d_i - 1}{\lambda_i^2}\Bigr)^{-1/2}$$
along `divisibleAtTop d`. -/
theorem expected_minRunningTime_isEquivalent {M : ℕ} {d : Fin M → ℕ} {lam : Fin M → ℝ}
    (hd1 : ∀ i : Fin M, 1 ≤ d i) (hd2 : ∃ i : Fin M, 2 ≤ d i)
    (hlam : ∀ i : Fin M, 0 < lam i) :
    (fun n : ℕ ↦ ∫ ω, minRunningTime lam ω ∂(probMeasure M n d)) ~[divisibleAtTop d]
      (fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) *
        (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hd2
  let A₂ : Finset (Fin M) := Finset.univ.filter fun i ↦ 2 ≤ d i
  let M₂ : ℕ := Fintype.card A₂
  let e : Fin M₂ ≃ A₂ := (Fintype.equivFin A₂).symm
  have hM₂ : 0 < M₂ :=
    Fintype.card_pos_iff.mpr ⟨⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩⟩
  let d₂ : Fin M₂ → ℕ := fun j ↦ d (e j).1
  let lam₂ : Fin M₂ → ℝ := fun j ↦ lam (e j).1
  have hd₂ : ∀ j : Fin M₂, 2 ≤ d₂ j := fun j ↦ (Finset.mem_filter.mp (e j).2).2
  have hlam₂ : ∀ j : Fin M₂, 0 < lam₂ j := fun j ↦ hlam (e j).1
  have hcoeff_eq : ∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2 =
      ∑ j : Fin M₂, ((d₂ j : ℝ) - 1) / (lam₂ j) ^ 2 := by
    have hfilt : ∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2 =
        ∑ i ∈ A₂, ((d i : ℝ) - 1) / (lam i) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ A₂)]
      intro i _ hi
      have hdi1 : d i = 1 := by
        have hnot : ¬ 2 ≤ d i := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have := hd1 i; omega
      simp [hdi1]
    rw [hfilt]
    exact (Finset.sum_bij (fun j _ ↦ (e j).1) (fun j _ ↦ (e j).2)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun i hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)).symm
  let rhs : ℕ → ℝ := fun n ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) *
    (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))
  have hfilt_le : divisibleAtTop d ≤ divisibleAtTop d₂ :=
    inf_le_inf_left _ (Filter.principal_mono.mpr fun _ ⟨hn, hdvd⟩ ↦ ⟨hn, fun j ↦ hdvd (e j).1⟩)
  have heq₂ : (fun n : ℕ ↦ ∫ ω, minRunningTime lam₂ ω ∂(probMeasure M₂ n d₂)) ~[divisibleAtTop d]
      rhs := by
    dsimp only [rhs]; rw [hcoeff_eq]
    exact (expected_minRunningTime_isEquivalent_of_two_le hM₂ hd₂ hlam₂).mono hfilt_le
  obtain ⟨C₀, _, hsq⟩ := sum_exactStepProb_mul_sq_le
  let B : ℝ := ∑ i₁ ∈ Finset.univ.filter (fun i ↦ d i = 1), C₀ * (lam i₀) ^ 2 / lam i₁
  have hdiff_O : (fun n : ℕ ↦ (∫ ω, minRunningTime lam ω ∂(probMeasure M n d)) -
      ∫ ω, minRunningTime lam₂ ω ∂(probMeasure M₂ n d₂)) =O[divisibleAtTop d]
      fun _ ↦ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨B, ?_⟩
    filter_upwards [Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)]
      with n ⟨hn, hdvd⟩
    rw [Real.norm_eq_abs, norm_one, mul_one]
    have hd_all : ∀ i, 1 ≤ d i ∧ d i ∣ n := fun i ↦ ⟨hd1 i, hdvd i⟩
    have hd₂_all : ∀ j, 1 ≤ d₂ j ∧ d₂ j ∣ n := fun j ↦ ⟨by have := hd₂ j; omega, hdvd (e j).1⟩
    let S : Finset (Fin M → ℕ) := Fintype.piFinset fun _ : Fin M ↦ Finset.range (n + 2)
    let m : (Fin M → ℕ) → ℝ := fun s ↦ tupleMin (fun i ↦ lam i * (s i : ℝ))
    let m₂ : (Fin M → ℕ) → ℝ := fun s ↦ tupleMin (fun j : Fin M₂ ↦ lam₂ j * (s (e j).1 : ℝ))
    have hE : ∫ ω, minRunningTime lam ω ∂(probMeasure M n d) =
        ∑ s ∈ S, (∏ i : Fin M, exactStepProb n (d i) (s i)) * m s := by
      rw [integral_minRunningTime_eq_sum_range hn hd_all lam]
      exact Finset.sum_congr rfl fun s _ ↦ congrArg (· * _)
        (Finset.prod_congr rfl fun i _ ↦ probMeasure_stepCount_eq hn hd_all i (s i))
    have hE₂ : ∫ ω, minRunningTime lam₂ ω ∂(probMeasure M₂ n d₂) =
        ∑ s ∈ S, (∏ i : Fin M, exactStepProb n (d i) (s i)) * m₂ s := by
      rw [integral_minRunningTime_eq_sum_range hn hd₂_all lam₂]
      have h1 : ∑ s₂ ∈ (Fintype.piFinset fun _ : Fin M₂ ↦ Finset.range (n + 2)),
            (∏ j : Fin M₂, (probMeasure M₂ n d₂).real {ω | stepCount j ω = s₂ j}) *
              tupleMin (fun j ↦ lam₂ j * (s₂ j : ℝ)) =
          ∑ sA ∈ (Fintype.piFinset fun _ : A₂ ↦ Finset.range (n + 2)),
            (∏ i : A₂, exactStepProb n (d i.1) (sA i)) *
              tupleMin (fun j : Fin M₂ ↦ lam₂ j * (sA (e j) : ℝ)) := by
        refine Finset.sum_bij (fun s₂ _ i ↦ s₂ (e.symm i))
          (fun s₂ hs₂ ↦ Fintype.mem_piFinset.mpr fun i ↦ (Fintype.mem_piFinset.mp hs₂) (e.symm i))
          (fun _ _ _ _ heq ↦ funext fun j ↦ by simpa using congrFun heq (e j))
          (fun sA hsA ↦ ⟨fun j ↦ sA (e j),
            Fintype.mem_piFinset.mpr fun j ↦ (Fintype.mem_piFinset.mp hsA) (e j),
            funext fun i ↦ by simp⟩) (fun s₂ _ ↦ ?_)
        congr 1
        · exact (Finset.prod_congr rfl fun j _ ↦ probMeasure_stepCount_eq hn hd₂_all j (s₂ j)).trans
            (Fintype.prod_equiv e _ _ fun j ↦ by simp [d₂])
        · congr 1; funext j; simp
      rw [h1, sum_piFinset_prod_marginal hn hdvd A₂ m₂
        (fun _ _ h ↦ by dsimp only [m₂]; congr 1; funext j; rw [h (e j).1 (e j).2])]
      exact Finset.sum_congr rfl fun _ _ ↦ congrArg (_ * ·)
        (congrArg tupleMin (funext fun j ↦ by simp [(e j).2]))
    have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    have hne₂ : (Finset.univ : Finset (Fin M₂)).Nonempty := ⟨⟨0, hM₂⟩, Finset.mem_univ _⟩
    have hpt : ∀ s : Fin M → ℕ, 0 ≤ m₂ s - m s ∧ m₂ s - m s ≤
        ∑ i₁ ∈ Finset.univ.filter (fun i ↦ d i = 1),
          if lam i₁ * (s i₁ : ℝ) < lam i₀ * (s i₀ : ℝ) then lam i₀ * (s i₀ : ℝ) else 0 := by
      intro s
      have hle : m s ≤ m₂ s := by
        dsimp only [m, m₂]; rw [tupleMin_eq_inf' hne, tupleMin_eq_inf' hne₂]
        exact Finset.le_inf' hne₂ _ fun j _ ↦ Finset.inf'_le _ (Finset.mem_univ (e j).1)
      refine ⟨sub_nonneg.mpr hle, ?_⟩
      have hterm_nn : ∀ i₁ ∈ Finset.univ.filter (fun i ↦ d i = 1),
          0 ≤ if lam i₁ * (s i₁ : ℝ) < lam i₀ * (s i₀ : ℝ) then lam i₀ * (s i₀ : ℝ) else 0 :=
        fun _ _ ↦ by split_ifs; exacts [mul_nonneg (hlam i₀).le (Nat.cast_nonneg _), le_rfl]
      have hrhs_nn := Finset.sum_nonneg hterm_nn
      obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_inf' hne (fun i : Fin M ↦ lam i * (s i : ℝ))
      have hm_eq : m s = lam im * (s im : ℝ) := by dsimp only [m]; rw [tupleMin_eq_inf' hne, him]
      have hm₂_le : ∀ {i : Fin M}, 2 ≤ d i → m₂ s ≤ lam i * (s i : ℝ) := fun {i} h2 ↦
        let j : Fin M₂ := e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        calc m₂ s = Finset.univ.inf' hne₂ (fun j ↦ lam₂ j * (s (e j).1 : ℝ)) :=
              tupleMin_eq_inf' hne₂ _
          _ ≤ lam₂ j * (s (e j).1 : ℝ) := Finset.inf'_le _ (Finset.mem_univ j)
          _ = lam i * (s i : ℝ) := by simp [j, lam₂]
      rw [hm_eq]
      by_cases h2 : 2 ≤ d im
      · linarith [hm₂_le h2]
      · have hdim1 : d im = 1 := by have := hd1 im; omega
        by_cases hlt : lam im * (s im : ℝ) < lam i₀ * (s i₀ : ℝ)
        · have hsing := Finset.single_le_sum hterm_nn
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdim1⟩)
          rw [ite_eq_left hlt] at hsing
          have him_nn : 0 ≤ lam im * (s im : ℝ) := mul_nonneg (hlam im).le (Nat.cast_nonneg _)
          linarith [hm₂_le hi₀]
        · linarith [hm₂_le hi₀]
    have hE₂_sub : ∫ ω, minRunningTime lam₂ ω ∂(probMeasure M₂ n d₂) -
        ∫ ω, minRunningTime lam ω ∂(probMeasure M n d) =
        ∑ s ∈ S, (∏ i : Fin M, exactStepProb n (d i) (s i)) * (m₂ s - m s) := by
      rw [hE₂, hE, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnn_diff : 0 ≤ ∫ ω, minRunningTime lam₂ ω ∂(probMeasure M₂ n d₂) -
        ∫ ω, minRunningTime lam ω ∂(probMeasure M n d) := by
      rw [hE₂_sub]
      exact Finset.sum_nonneg fun s _ ↦ mul_nonneg
        (Finset.prod_nonneg fun i _ ↦ exactStepProb_nonneg hn (hd1 i) (hdvd i)) (hpt s).1
    rw [abs_sub_comm, abs_of_nonneg hnn_diff, hE₂_sub]
    calc _ ≤ ∑ s ∈ S, (∏ i : Fin M, exactStepProb n (d i) (s i)) *
            ∑ i₁ ∈ Finset.univ.filter (fun i ↦ d i = 1),
              if lam i₁ * (s i₁ : ℝ) < lam i₀ * (s i₀ : ℝ) then lam i₀ * (s i₀ : ℝ) else 0 :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpt s).2
            (Finset.prod_nonneg fun i _ ↦ exactStepProb_nonneg hn (hd1 i) (hdvd i))
      _ = ∑ i₁ ∈ Finset.univ.filter (fun i ↦ d i = 1),
            ∑ s ∈ S, (∏ i : Fin M, exactStepProb n (d i) (s i)) *
              if lam i₁ * (s i₁ : ℝ) < lam i₀ * (s i₀ : ℝ) then lam i₀ * (s i₀ : ℝ) else 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ B := Finset.sum_le_sum fun i₁ hi₁ ↦
          sum_indegree_one_pair_le hn hdvd hlam hi₀ (Finset.mem_filter.mp hi₁).2
            (hsq hn hi₀ (hdvd i₀))
  have hS_pos : 0 < ∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2 := by
    rw [hcoeff_eq]
    exact Finset.sum_pos (fun j _ ↦ div_pos (sub_pos.mpr (by
      exact_mod_cast (by have := hd₂ j; omega : 1 < d₂ j))) (sq_pos_of_pos (hlam₂ j)))
      ⟨⟨0, hM₂⟩, Finset.mem_univ _⟩
  have hrhs_atTop : Tendsto rhs (divisibleAtTop d) atTop := by
    have hc : 0 < Real.sqrt (Real.pi / 2) *
        (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ)) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hS_pos _)
    refine (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).mono_left
      inf_le_left).const_mul_atTop hc).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, rhs]
    rw [show Real.pi * (n : ℝ) / 2 = (Real.pi / 2) * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity)]; ring
  have hdiff_o := hdiff_O.trans_isLittleO
    (Asymptotics.isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hrhs_atTop)))
  exact (hdiff_o.add heq₂).congr' (Eventually.of_forall fun n ↦ by
    dsimp only [Pi.add_apply, Pi.sub_apply]; ring) EventuallyEq.rfl

/-! ### 3. Section 1.1 Specializations (`\label{eq:main}`) and Non-Vacuity -/

/-- Asymptotic equivalence $\sqrt{\pi (p - 1) / 2} \sim \sqrt{\pi p / 2}$ as $p \to \infty$,
allowing $n = p - 1$ to be replaced by $p$ in the prime-order Pollard rho specialization. -/
theorem sqrt_pi_pred_isEquivalent_sqrt_pi :
    (fun p : ℕ ↦ Real.sqrt (Real.pi * ((p - 1 : ℕ) : ℝ) / 2)) ~[atTop]
      fun p : ℕ ↦ Real.sqrt (Real.pi * (p : ℝ) / 2) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hinv : Tendsto (fun p : ℕ ↦ (1 : ℝ) - ((p : ℝ))⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun p : ℕ ↦ ((p : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have hsqrt : Tendsto (fun p : ℕ ↦ Real.sqrt ((1 : ℝ) - ((p : ℝ))⁻¹)) atTop (𝓝 1) := by
      have h1 := (Real.continuous_sqrt.tendsto 1).comp hinv
      rwa [Real.sqrt_one] at h1
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    dsimp only [Pi.div_apply]
    rw [← Real.sqrt_div (by positivity), Nat.cast_sub hp, Nat.cast_one]
    congr 1; field_simp [Real.pi_ne_zero, hp_pos.ne']
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Parallel Pollard rho specialization for $M \ge 1$, exponent parameters
$k_1, \dots, k_M \ge 1$, and any odd prime $p$: setting $d_i = \gcd(p - 1, 2 k_i)$ and
$\lambda_i = \log_2(2 k_i)$ yields $2 \le d_i \mid (p - 1)$, $\lambda_i > 0$, a strictly positive
asymptotic denominator $\sum_{i=1}^M (d_i - 1) / \lambda_i^2 > 0$, and the asymptotic expected
minimum running time formula along `divisibleAtTop d`. -/
theorem expected_minRunningTime_pollardRho_specialization {M : ℕ} (hM : 1 ≤ M)
    (k : Fin M → ℕ) (hk : ∀ i, 1 ≤ k i) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let d : Fin M → ℕ := fun i ↦ Nat.gcd (p - 1) (2 * k i)
    let lam : Fin M → ℝ := fun i ↦ Real.logb 2 (2 * (k i : ℝ))
    (∀ i, 2 ≤ d i ∧ d i ∣ (p - 1)) ∧
    (∀ i, 0 < lam i) ∧
    (0 < ∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ∧
    ((fun n : ℕ ↦ ∫ ω, minRunningTime lam ω ∂(probMeasure M n d)) ~[divisibleAtTop d]
      fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) *
        (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))) := by
  dsimp only
  have h2dvd_p1 : 2 ∣ p - 1 := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2; exact ⟨m, by omega⟩
  have hd_prop : ∀ i : Fin M, 2 ≤ Nat.gcd (p - 1) (2 * k i) ∧
      Nat.gcd (p - 1) (2 * k i) ∣ (p - 1) := fun i ↦
    ⟨Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (p - 1) (by have := hk i; omega))
      (Nat.dvd_gcd h2dvd_p1 (dvd_mul_right 2 (k i))), Nat.gcd_dvd_left _ _⟩
  have hlam_pos : ∀ i : Fin M, 0 < Real.logb 2 (2 * (k i : ℝ)) := fun i ↦ by
    have hki : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk i
    exact Real.logb_pos (by norm_num) (by linarith)
  have hdenom_pos : 0 < ∑ i : Fin M,
      ((Nat.gcd (p - 1) (2 * k i) : ℝ) - 1) / (Real.logb 2 (2 * (k i : ℝ))) ^ 2 :=
    Finset.sum_pos (fun i _ ↦ div_pos (sub_pos.mpr (by exact_mod_cast (by
      have := (hd_prop i).1; omega : 1 < Nat.gcd (p - 1) (2 * k i))))
      (sq_pos_of_pos (hlam_pos i))) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact ⟨hd_prop, hlam_pos, hdenom_pos,
    expected_minRunningTime_isEquivalent (fun i ↦ by have := (hd_prop i).1; omega)
      ⟨⟨0, hM⟩, (hd_prop ⟨0, hM⟩).1⟩ hlam_pos⟩

/-- Single-machine ($M = 1$) specialization of the expected running time asymptotic: for $d_0 \ge 2$
and $\lambda_0 > 0$,
$$\mathbb{E}(X_0) \sim \sqrt{\frac{\pi n}{2}} \cdot \frac{\lambda_0}{\sqrt{d_0 - 1}}$$
along `divisibleAtTop (fun _ : Fin 1 ↦ d₀)`. -/
theorem expected_minRunningTime_single_machine {d₀ : ℕ} (hd₀ : 2 ≤ d₀) {lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) :
    (fun n : ℕ ↦ ∫ ω, minRunningTime (fun _ : Fin 1 ↦ lam₀) ω ∂(probMeasure 1 n (fun _ ↦ d₀)))
      ~[divisibleAtTop (fun _ : Fin 1 ↦ d₀)]
      fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) * (lam₀ / Real.sqrt ((d₀ : ℝ) - 1)) := by
  have heq := expected_minRunningTime_isEquivalent (M := 1) (d := fun _ ↦ d₀)
    (lam := fun _ ↦ lam₀) (fun _ ↦ by omega) ⟨0, hd₀⟩ (fun _ ↦ hlam₀)
  refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
  have hd_pos : 0 < (d₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
    linarith
  rw [Fin.sum_univ_one, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    Real.sqrt_div hd_pos.le, Real.sqrt_sq hlam₀.le, inv_div]

/-- Classical single-machine Pollard rho asymptotic ($M = 1$, $d_0 = 2$, $\lambda_0 = 1$):
$\mathbb{E}(S_0) \sim \sqrt{\pi n / 2}$ as $n \to \infty$ along even positive integers. -/
theorem expected_minRunningTime_classical_pollardRho :
    (fun n : ℕ ↦ ∫ ω, minRunningTime (fun _ : Fin 1 ↦ (1 : ℝ)) ω ∂(probMeasure 1 n (fun _ ↦ 2)))
      ~[divisibleAtTop (fun _ : Fin 1 ↦ 2)]
      fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) := by
  refine (expected_minRunningTime_single_machine (d₀ := 2) le_rfl one_pos).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  norm_num

/-- Concrete non-degenerate two-machine instance ($M = 2$, $d = (2, 4)$, $\lambda = (1, 2)$)
witnessing that the hypotheses and filter non-triviality of `expected_minRunningTime_isEquivalent`
hold simultaneously, with asymptotic factor $\sqrt{\pi n / 2} \cdot (7 / 4)^{-1/2}$. -/
theorem intended_domain_nonvacuity_example :
    let d : Fin 2 → ℕ := ![2, 4]
    let lam : Fin 2 → ℝ := ![(1 : ℝ), 2]
    (∀ i : Fin 2, 1 ≤ d i) ∧
    (∃ i : Fin 2, 2 ≤ d i) ∧
    (∀ i : Fin 2, 0 < lam i) ∧
    NeBot (divisibleAtTop d) ∧
    ((fun n : ℕ ↦ ∫ ω, minRunningTime lam ω ∂(probMeasure 2 n d)) ~[divisibleAtTop d]
      fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) * (7 / 4 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  dsimp only
  have hd1 : ∀ i : Fin 2, 1 ≤ (![2, 4] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hd2 : ∃ i : Fin 2, 2 ≤ (![2, 4] : Fin 2 → ℕ) i := ⟨0, by decide⟩
  have hlam : ∀ i : Fin 2, 0 < (![(1 : ℝ), 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hsum : ∑ i : Fin 2, (((![2, 4] : Fin 2 → ℕ) i : ℝ) - 1) /
      ((![(1 : ℝ), 2] : Fin 2 → ℝ) i) ^ 2 = (7 / 4 : ℝ) := by rw [Fin.sum_univ_two]; norm_num
  refine ⟨hd1, hd2, hlam, neBot_divisibleAtTop hd1, ?_⟩
  exact (expected_minRunningTime_isEquivalent hd1 hd2 hlam).congr_right
    (Eventually.of_forall fun _ ↦ by rw [hsum])

end Papers.arxiv_2506_12844
