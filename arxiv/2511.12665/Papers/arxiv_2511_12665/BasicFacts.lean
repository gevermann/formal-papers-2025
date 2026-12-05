/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preliminary Analytic and Probabilistic Facts

This module formalizes the preliminary facts and remarks collected in Section 2 (together with
their Appendix A proofs) of `arXiv:2511.12665v4`:

* Fact 2.1 and Remark 2.2: convergence of nonnegative scalar sequences
  decreasing up to summable additive errors (`tendsto_of_succ_sub_le`).
* Fact 2.3: discrete Bihari–LaSalle inequality
  (`discrete_bihari_lasalle`).
* Fact 2.4: Hilbert-space Opial lemma (`opial_weak_converge`).
* Remark 2.5: weakened Opial criterion via boundedness and convergence of
  inner-product differences along anchors in `S` (`opial_weak_converge_of_inner_tendsto`).
* Fact 2.6: Boţ–Chen averaging lemma (`tendsto_of_add_mul_sub`).
* Fact 2.7: Robbins–Siegmund nonnegative almost-supermartingale
  convergence theorem (`robbins_siegmund_ae_tendsto`).

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* Fact 2.1 (`\label{lem:20201030b}`, lines 558–566, 1980–1985) and Remark 2.2 (lines 568–571):
  `tendsto_of_succ_sub_le`.
* Fact 2.3 (`\label{lem:Bih-LaS}`, lines 575–583, 1987–2001): `discrete_bihari_lasalle`.
* Fact 2.4 (`\label{lem:20160601}`, lines 588–620): `opial_weak_converge`.
* Remark 2.5 (`\label{rmk:opial}`, lines 622–633): `opial_weak_converge_of_inner_tendsto`.
* Fact 2.6 (`\label{lem:radu_enis}`, lines 637–644, 2003–2054): `tendsto_of_add_mul_sub`.
* Fact 2.7 (`\label{thm:RiSi71}`, lines 649–662): `robbins_siegmund_ae_tendsto`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory Set Topology
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2511_12665

/-! ### Deterministic scalar recurrence facts -/

section DeterministicScalarFacts

/-- A nonnegative sequence `α : ℕ → ℝ` satisfying `α (k + 1) - α k ≤ ε k` with nonnegative
summable `ε` converges to a finite nonnegative limit. -/
theorem tendsto_of_succ_sub_le {α ε : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hε : ∀ k, 0 ≤ ε k)
    (hε_sum : Summable ε) (hrec : ∀ k, α (k + 1) - α k ≤ ε k) :
    ∃ l ≥ 0, Tendsto α atTop (𝓝 l) :=
  (quasi_fejer_additive hα (fun _ ↦ le_rfl) hε
    (fun k ↦ by linarith [hrec k]) hε_sum).2.2

/-- **Discrete Bihari–LaSalle inequality:** if `μ, lam, σs : ℕ → ℝ` are nonnegative with `σs`
monotone and `μ k ≤ σs k + ∑ i ∈ Finset.range (k + 1), lam i * √(μ i)` for all `k`, then for
every `k` and `i ≤ k`,
`√(μ i) ≤ (∑ j ∈ range (k + 1), lam j) / 2 + √(((∑ j ∈ range (k + 1), lam j) / 2) ^ 2 + σs k)`. -/
theorem discrete_bihari_lasalle {μ lam σs : ℕ → ℝ} (hμ : ∀ k, 0 ≤ μ k) (hlam : ∀ k, 0 ≤ lam k)
    (hσ0 : ∀ k, 0 ≤ σs k) (hσ_mono : Monotone σs)
    (hrec : ∀ k, μ k ≤ σs k + ∑ i ∈ range (k + 1), lam i * Real.sqrt (μ i))
    (k : ℕ) :
    ∀ i ≤ k, Real.sqrt (μ i) ≤
      (∑ j ∈ range (k + 1), lam j) / 2 +
        Real.sqrt (((∑ j ∈ range (k + 1), lam j) / 2) ^ 2 + σs k) := by
  let γ : ℕ → ℝ := fun m ↦ σs m + ∑ j ∈ range (m + 1), lam j * Real.sqrt (μ j)
  have hγ_nonneg : ∀ m, 0 ≤ γ m := fun m ↦
    add_nonneg (hσ0 m) (sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (Real.sqrt_nonneg _))
  have hγ_mono : Monotone γ := fun m n hmn ↦ by
    dsimp [γ]
    refine add_le_add (hσ_mono hmn) ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hmn 1))
      fun j _ _ ↦ mul_nonneg (hlam j) (Real.sqrt_nonneg _)
  have hbound : ∀ m, Real.sqrt (γ m) ≤
      (∑ j ∈ range (m + 1), lam j) / 2 +
        Real.sqrt (((∑ j ∈ range (m + 1), lam j) / 2) ^ 2 + σs m) := by
    intro m
    let L : ℝ := ∑ j ∈ range (m + 1), lam j
    let x : ℝ := Real.sqrt (γ m)
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hγ_le : γ m ≤ σs m + x * L := by
      calc γ m = σs m + ∑ j ∈ range (m + 1), lam j * Real.sqrt (μ j) := rfl
        _ ≤ σs m + ∑ j ∈ range (m + 1), lam j * Real.sqrt (γ j) := by
            refine add_le_add le_rfl (sum_le_sum fun j _ ↦ ?_)
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hrec j)) (hlam j)
        _ ≤ σs m + ∑ j ∈ range (m + 1), lam j * x := by
            refine add_le_add le_rfl (sum_le_sum fun j hj ↦ ?_)
            have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hγ_mono hj_le)) (hlam j)
        _ = σs m + x * L := by
            rw [← sum_mul, mul_comm L x]
    have hx_sq : x ^ 2 = γ m := Real.sq_sqrt (hγ_nonneg m)
    have hquad : (x - L / 2) ^ 2 ≤ (L / 2) ^ 2 + σs m := by linarith
    have hdiff : x - L / 2 ≤ Real.sqrt ((L / 2) ^ 2 + σs m) := by
      have hsq_root := Real.sqrt_le_sqrt hquad
      exact (le_abs_self (x - L / 2)).trans ((Real.sqrt_sq_eq_abs _).symm ▸ hsq_root)
    linarith
  intro i hik
  have hsq : Real.sqrt (μ i) ^ 2 ≤ Real.sqrt (γ i) ^ 2 := by
    rw [Real.sq_sqrt (hμ i), Real.sq_sqrt (hγ_nonneg i)]
    exact hrec i
  have h1 : Real.sqrt (μ i) ≤ Real.sqrt (γ i) :=
    (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
  have h2 : Real.sqrt (γ i) ≤
      (∑ j ∈ range (i + 1), lam j) / 2 +
        Real.sqrt (((∑ j ∈ range (i + 1), lam j) / 2) ^ 2 + σs i) := hbound i
  have hL_le : ∑ j ∈ range (i + 1), lam j ≤ ∑ j ∈ range (k + 1), lam j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hik 1))
      fun j _ _ ↦ hlam j
  have hL_nonneg : 0 ≤ ∑ j ∈ range (i + 1), lam j := sum_nonneg fun j _ ↦ hlam j
  have hsq_le : ((∑ j ∈ range (i + 1), lam j) / 2) ^ 2 + σs i ≤
      ((∑ j ∈ range (k + 1), lam j) / 2) ^ 2 + σs k := by
    refine add_le_add ?_ (hσ_mono hik)
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hL_le (by positivity)) 2
  exact h1.trans (h2.trans (add_le_add (div_le_div_of_nonneg_right hL_le (by positivity))
    (Real.sqrt_le_sqrt hsq_le)))

/-- **Boţ–Chen averaging lemma:** if `lam : ℕ → ℝ` is strictly positive with
`∑_{k=0}^∞ 1 / lam k = +∞`, and `a (k + 1) + lam k * (a (k + 1) - a k) → ℓ`, then `a k → ℓ`. -/
theorem tendsto_of_add_mul_sub {a lam : ℕ → ℝ} {ℓ : ℝ} (hlam : ∀ k, 0 < lam k)
    (hdiv : Tendsto (fun n ↦ ∑ k ∈ range n, (lam k)⁻¹) atTop atTop)
    (hlim : Tendsto (fun k ↦ a (k + 1) + lam k * (a (k + 1) - a k)) atTop (𝓝 ℓ)) :
    Tendsto a atTop (𝓝 ℓ) := by
  let b : ℕ → ℝ := fun k ↦ a (k + 1) + lam k * (a (k + 1) - a k)
  let W : ℕ → ℝ := Nat.rec 1 (fun k wk ↦ wk * (1 + (lam k)⁻¹))
  have hW0 : W 0 = 1 := rfl
  have hWsucc : ∀ k, W (k + 1) = W k * (1 + (lam k)⁻¹) := fun _ ↦ rfl
  let w : ℕ → ℝ := fun k ↦ W k / lam k
  have hW_one_le : ∀ k, 1 ≤ W k := by
    intro k
    induction k with
    | zero => simp [hW0]
    | succ k ih =>
      rw [hWsucc]
      have hinv : 0 < (lam k)⁻¹ := inv_pos.mpr (hlam k)
      nlinarith
  have hW_pos : ∀ k, 0 < W k := fun k ↦ zero_lt_one.trans_le (hW_one_le k)
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ div_nonneg (hW_pos k).le (hlam k).le
  have hw_eq : ∀ k, w k = W (k + 1) - W k := fun k ↦ by
    simp only [w, hWsucc]; ring
  have hwb_tel : ∀ k, w k * b k = W (k + 1) * a (k + 1) - W k * a k := fun k ↦ by
    have hk_ne : lam k ≠ 0 := (hlam k).ne'
    dsimp [w, b]
    rw [hWsucc]
    field_simp
    ring
  have hW_lower : ∀ n, 1 + ∑ k ∈ range n, (lam k)⁻¹ ≤ W n := by
    intro n
    induction n with
    | zero => simp [hW0]
    | succ n ih =>
      rw [sum_range_succ, hWsucc]
      have h1 : (lam n)⁻¹ ≤ W n * (lam n)⁻¹ :=
        le_mul_of_one_le_left (inv_nonneg.mpr (hlam n).le) (hW_one_le n)
      linarith
  have hW_atTop : Tendsto W atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (tendsto_atTop.mp hdiv (B - 1)).mono fun n hn ↦ by
      linarith [hW_lower n]
  have hid : ∀ n, W n * (a n - ℓ) = (a 0 - ℓ) + ∑ k ∈ range n, w k * (b k - ℓ) := by
    intro n
    have hsum_wb : ∑ k ∈ range n, w k * b k = W n * a n - a 0 := by
      have htel := sum_range_sub (fun k ↦ W k * a k) n
      rw [hW0, one_mul] at htel
      rw [← htel]
      exact sum_congr rfl fun k _ ↦ hwb_tel k
    have hsum_w : ∑ k ∈ range n, w k = W n - 1 := by
      have htel := sum_range_sub W n
      rw [hW0] at htel
      rw [← htel]
      exact sum_congr rfl fun k _ ↦ hw_eq k
    calc W n * (a n - ℓ) = (W n * a n - a 0) - (W n - 1) * ℓ + (a 0 - ℓ) := by ring
      _ = (∑ k ∈ range n, w k * b k) - (∑ k ∈ range n, w k) * ℓ + (a 0 - ℓ) := by
          rw [hsum_wb, hsum_w]
      _ = (a 0 - ℓ) + ∑ k ∈ range n, w k * (b k - ℓ) := by
          rw [sum_mul, ← sum_sub_distrib]
          have hcongr : ∑ k ∈ range n, (w k * b k - w k * ℓ) =
              ∑ k ∈ range n, w k * (b k - ℓ) := sum_congr rfl fun k _ ↦ by ring
          rw [hcongr]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  let C : ℝ := |a 0 - ℓ| + ∑ k ∈ range N, w k * |b k - ℓ|
  have hC_nonneg : 0 ≤ C :=
    add_nonneg (abs_nonneg _) (sum_nonneg fun k _ ↦ mul_nonneg (hw_nonneg k) (abs_nonneg _))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hW_atTop.eventually_gt_atTop (2 * C / ε))
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := (le_max_left N M).trans hn
  have hMn : M ≤ n := (le_max_right N M).trans hn
  have hWn_pos : 0 < W n := hW_pos n
  have hsplit : ∑ k ∈ range n, w k * (b k - ℓ) =
      ∑ k ∈ range N, w k * (b k - ℓ) + ∑ k ∈ Ico N n, w k * (b k - ℓ) := by
    rw [← sum_range_add_sum_Ico _ hNn]
  have hIco_sum : ∑ k ∈ Ico N n, w k = W n - W N := by
    have hfull := sum_range_add_sum_Ico w hNn
    have hsum_w : ∀ m, ∑ k ∈ range m, w k = W m - 1 := fun m ↦ by
      have htel := sum_range_sub W m
      rw [hW0] at htel
      rw [← htel]
      exact sum_congr rfl fun k _ ↦ hw_eq k
    rw [hsum_w n, hsum_w N] at hfull
    linarith
  have htail : |∑ k ∈ Ico N n, w k * (b k - ℓ)| ≤ (ε / 2) * W n := by
    calc |∑ k ∈ Ico N n, w k * (b k - ℓ)|
        ≤ ∑ k ∈ Ico N n, |w k * (b k - ℓ)| := abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Ico N n, w k * |b k - ℓ| :=
          sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nonneg k)]
      _ ≤ ∑ k ∈ Ico N n, w k * (ε / 2) := by
          refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hw_nonneg k)
          exact (Real.dist_eq (b k) ℓ ▸ hN k (mem_Ico.mp hk).1).le
      _ = (∑ k ∈ Ico N n, w k) * (ε / 2) := (sum_mul _ _ _).symm
      _ = (W n - W N) * (ε / 2) := by rw [hIco_sum]
      _ ≤ W n * (ε / 2) := by
          nlinarith [hW_pos N, half_pos hε]
      _ = (ε / 2) * W n := mul_comm _ _
  have hhead : |∑ k ∈ range N, w k * (b k - ℓ)| ≤ ∑ k ∈ range N, w k * |b k - ℓ| := by
    calc |∑ k ∈ range N, w k * (b k - ℓ)|
        ≤ ∑ k ∈ range N, |w k * (b k - ℓ)| := abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ range N, w k * |b k - ℓ| :=
          sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nonneg k)]
  have htotal : W n * |a n - ℓ| ≤ C + (ε / 2) * W n := by
    calc W n * |a n - ℓ| = |W n * (a n - ℓ)| := by rw [abs_mul, abs_of_pos hWn_pos]
      _ = |(a 0 - ℓ) + ∑ k ∈ range n, w k * (b k - ℓ)| := by rw [hid n]
      _ ≤ |a 0 - ℓ| + |∑ k ∈ range n, w k * (b k - ℓ)| := abs_add_le _ _
      _ ≤ |a 0 - ℓ| + (|∑ k ∈ range N, w k * (b k - ℓ)| + |∑ k ∈ Ico N n, w k * (b k - ℓ)|) := by
          rw [hsplit]; exact add_le_add le_rfl (abs_add_le _ _)
      _ ≤ C + (ε / 2) * W n := by dsimp [C]; linarith [hhead, htail]
  have hC_lt : C < (ε / 2) * W n := by
    have hgt : 2 * C / ε < W n := hM n hMn
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  rw [Real.dist_eq]
  have hmul_lt : W n * |a n - ℓ| < W n * ε := by linarith
  exact (mul_lt_mul_iff_right₀ hWn_pos).mp hmul_lt

end DeterministicScalarFacts

/-! ### Fact 2.4 and Remark 2.5: Hilbert Opial criteria -/

section OpialLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Opial's weak convergence lemma:** if `S` is nonempty, every sequential weak cluster point of
`x : ℕ → H` lies in `S`, and `‖x k - y‖` converges for every `y ∈ S`, then `x` converges weakly to
a unique point in `S`. -/
theorem opial_weak_converge {S : Set H} (hS : S.Nonempty) {x : ℕ → H}
    (hcl : Optimization.weakSeqClusterSet x ⊆ S)
    (hnorm : ∀ y ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - y‖) atTop (𝓝 l)) :
    ∃! xBar : H, xBar ∈ S ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) :=
  Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub hS hnorm hcl

/-- **Inner-product Opial criterion:** if `x : ℕ → H` is norm-bounded, every sequential weak
cluster point of `x` lies in `S`, and `⟪x k, y₂ - y₁⟫` converges for all `y₁, y₂ ∈ S`, then `x`
converges weakly to a unique point in `S` (whose nonemptiness follows automatically from
boundedness and weak sequential compactness). -/
theorem opial_weak_converge_of_inner_tendsto {S : Set H} {x : ℕ → H}
    (hbdd : IsBounded (range x)) (hcl : Optimization.weakSeqClusterSet x ⊆ S)
    (hinner : ∀ y₁ ∈ S, ∀ y₂ ∈ S, ∃ β : ℝ, Tendsto (fun k ↦ ⟪x k, y₂ - y₁⟫) atTop (𝓝 β)) :
    ∃! xBar : H, xBar ∈ S ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  have huniq : ∀ {y₁ y₂ : H}, y₁ ∈ Optimization.weakSeqClusterSet x →
      y₂ ∈ Optimization.weakSeqClusterSet x → y₁ = y₂ := by
    intro y₁ y₂ hy₁ hy₂
    have hy₁S : y₁ ∈ S := hcl hy₁
    have hy₂S : y₂ ∈ S := hcl hy₂
    obtain ⟨φ₁, hφ₁, hlim₁⟩ := hy₁
    obtain ⟨φ₂, hφ₂, hlim₂⟩ := hy₂
    obtain ⟨β, hβ⟩ := hinner y₁ hy₁S y₂ hy₂S
    have h₁ : Tendsto (fun k ↦ ⟪x (φ₁ k), y₂ - y₁⟫) atTop (𝓝 ⟪y₁, y₂ - y₁⟫) := by
      simpa only [innerSL_apply_apply, real_inner_comm] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (y₂ - y₁))
    have h₂ : Tendsto (fun k ↦ ⟪x (φ₂ k), y₂ - y₁⟫) atTop (𝓝 ⟪y₂, y₂ - y₁⟫) := by
      simpa only [innerSL_apply_apply, real_inner_comm] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (y₂ - y₁))
    have hβ₁ : ⟪y₁, y₂ - y₁⟫ = β := tendsto_nhds_unique h₁ (hβ.comp hφ₁.tendsto_atTop)
    have hβ₂ : ⟪y₂, y₂ - y₁⟫ = β := tendsto_nhds_unique h₂ (hβ.comp hφ₂.tendsto_atTop)
    have hzero : ⟪y₂ - y₁, y₂ - y₁⟫ = 0 := by rw [inner_sub_left, hβ₂, hβ₁, sub_self]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨xBar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hxBar_cl : xBar ∈ Optimization.weakSeqClusterSet x := ⟨φ₀, hφ₀, hlim₀⟩
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, hσ, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨y, ψ, hψ, hlimψ⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦
        mem_range_self (ν (σ n))
    have hy_cl : y ∈ Optimization.weakSeqClusterSet x :=
      ⟨fun n ↦ ν (σ (ψ n)), hνσ.comp hψ, hlimψ⟩
    have hy_eq : y = xBar := huniq hy_cl hxBar_cl
    exact ⟨σ ∘ ψ, hy_eq ▸ hlimψ⟩
  refine ⟨xBar, ⟨hcl hxBar_cl, hfull⟩, ?_⟩
  rintro y ⟨_, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

end OpialLemmas

/-! ### Fact 2.7: Robbins–Siegmund theorem -/

section RobbinsSiegmundFact

/-- **Robbins–Siegmund almost-supermartingale convergence:** on a probability space `(Ω, mΩ, P)`
with a filtration `ℱ`, if nonnegative adapted processes `ξ, χ, ε, ζ : ℕ → Ω → ℝ` satisfy
`∀ k, Integrable (ξ k) P`, `∑ χ_k < ∞` a.s., `∑ ε_k < ∞` a.s., and
`E[ξ_{k+1} | ℱ_k] ≤ (1 + χ_k) ξ_k + ε_k - ζ_k` a.s., then there exists a nonnegative measurable
random variable `ξInf` such that `ξ_k → ξInf` a.s. and `∑ ζ_k < ∞` a.s. -/
theorem robbins_siegmund_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {ξ χ ε ζ : ℕ → Ω → ℝ}
    (hξ_meas : ∀ k, Measurable[ℱ k] (ξ k)) (hχ_meas : ∀ k, Measurable[ℱ k] (χ k))
    (hε_meas : ∀ k, Measurable[ℱ k] (ε k)) (hζ_meas : ∀ k, Measurable[ℱ k] (ζ k))
    (hξ_nonneg : ∀ k ω, 0 ≤ ξ k ω) (hχ_nonneg : ∀ k ω, 0 ≤ χ k ω)
    (hε_nonneg : ∀ k ω, 0 ≤ ε k ω) (hζ_nonneg : ∀ k ω, 0 ≤ ζ k ω)
    (hξ_int : ∀ k, Integrable (ξ k) P)
    (hχ_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ χ k ω))
    (hε_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ ε k ω))
    (hrec : ∀ k, P[ξ (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ (1 + χ k ω) * ξ k ω + ε k ω - ζ k ω) :
    ∃ ξInf : Ω → ℝ, (∀ ω, 0 ≤ ξInf ω) ∧ Measurable ξInf ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ ξ k ω) atTop (𝓝 (ξInf ω))) ∧
      (∀ᵐ ω ∂P, Summable (fun k ↦ ζ k ω)) := by
  have hasm : IsAlmostSupermartingale ξ χ ζ ε ℱ P := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨fun k ↦ (hξ_meas k).stronglyMeasurable, fun k ↦ (hχ_meas k).stronglyMeasurable,
      fun k ↦ (hζ_meas k).stronglyMeasurable, fun k ↦ (hε_meas k).stronglyMeasurable,
      hξ_int, fun k ↦ ae_of_all P (hξ_nonneg k), fun k ↦ ae_of_all P (hχ_nonneg k),
      fun k ↦ ae_of_all P (hζ_nonneg k), fun k ↦ ae_of_all P (hε_nonneg k), fun k ↦ ?_⟩
    filter_upwards [hrec k] with ω hω
    linarith
  obtain ⟨hζ_sum, hξ_conv⟩ := hasm.ae_summable_and_exists_tendsto hχ_sum hε_sum
  let ξInf : Ω → ℝ := fun ω ↦ max 0 (liminf (fun k ↦ (ξ k ω : EReal)) atTop).toReal
  refine ⟨ξInf, fun _ ↦ le_max_left _ _, ?_, ?_, hζ_sum⟩
  · have hmeas_ereal : ∀ k, Measurable (fun ω ↦ (ξ k ω : EReal)) := fun k ↦
      continuous_coe_real_ereal.measurable.comp ((hξ_meas k).mono (ℱ.le k) le_rfl)
    exact measurable_const.max (Measurable.ereal_toReal (Measurable.liminf hmeas_ereal))
  · filter_upwards [hξ_conv] with ω ⟨v, hv0, hv_lim⟩
    have hv_ereal : Tendsto (fun k ↦ (ξ k ω : EReal)) atTop (𝓝 (v : EReal)) :=
      (continuous_coe_real_ereal.tendsto v).comp hv_lim
    have hlim_eq : ξInf ω = v := by
      dsimp [ξInf]
      rw [hv_ereal.liminf_eq, EReal.toReal_coe, max_eq_right hv0]
    rwa [hlim_eq]

end RobbinsSiegmundFact

end Papers.arxiv_2511_12665

end
