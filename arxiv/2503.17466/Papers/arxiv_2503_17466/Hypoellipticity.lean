/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, Alexandre Kirilov,
   "Global hypoellipticity and solvability with loss of derivatives on the torus",
   arXiv:2503.17466, https://arxiv.org/abs/2503.17466, DOI:
   https://doi.org/10.1016/j.jfa.2025.111231. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2503_17466.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Hypoellipticity with Loss of Derivatives for Torus Fourier Multipliers

This module formalizes the characterization of global hypoellipticity with loss of $r$ derivatives
(GH-$r$) and the global hypoellipticity index $\mathrm{ind}_{GH}(p(D))$ for Fourier multiplier
operators on the $n$-dimensional torus $\mathbb{T}^n = (\mathbb{R} / 2\pi\mathbb{Z})^n$, together
with the Greenfield–Wallach equivalence, the single-Sobolev-order reduction via Bessel potentials,
and canonical examples (logarithmic non-elliptic multiplier, Laplacian, heat operator with its
$C^k \to C^{k'}$ Sobolev embedding consequence, and rational-speed wave operator). All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17466.isGH_iff_finite_zeros_and_lower_bound_of_exists_order`,
  `Papers.arxiv_2503_17466.isGH_iff_finite_zeros_and_lower_bound`:
  symbol characterization of GH-$r$.
* `Papers.arxiv_2503_17466.not_isGH_of_infinite_upper_bound`,
  `Papers.arxiv_2503_17466.le_indGH_of_infinite_upper_bound`:
  lower bound on $\mathrm{ind}_{GH}(p(D))$ from infinitely many small symbol values.
* `Papers.arxiv_2503_17466.indGH_eq_iff`: exact symbol characterization of
  $\mathrm{ind}_{GH}(p(D)) = r$.
* `Papers.arxiv_2503_17466.isGH_zero_of_isEllipticSymbol`,
  `Papers.arxiv_2503_17466.indGH_eq_zero_of_isEllipticSymbol`:
  every elliptic Fourier multiplier is GH-$0$ with index $0$.
* `Papers.arxiv_2503_17466.logMultiplierSymbol`,
  `Papers.arxiv_2503_17466.hasIntrinsicOrder_logMultiplierSymbol`,
  `Papers.arxiv_2503_17466.indGH_logMultiplierSymbol`,
  `Papers.arxiv_2503_17466.not_isEllipticSymbol_logMultiplierSymbol`:
  non-elliptic symbol on $\mathbb{T}^1$ with global hypoellipticity index $0$.
* `Papers.arxiv_2503_17466.hasIntrinsicOrder_laplacianSymbol`,
  `Papers.arxiv_2503_17466.isGH_zero_laplacian`,
  `Papers.arxiv_2503_17466.indGH_laplacian_eq_zero`,
  `Papers.arxiv_2503_17466.hasIntrinsicOrder_partialDeriv1DSymbol`,
  `Papers.arxiv_2503_17466.isGH_zero_partialDeriv1D`,
  `Papers.arxiv_2503_17466.indGH_partialDeriv1D_eq_zero`:
  GH-$0$ regularity of $\Delta_{\mathbb{T}^n}$ and $\partial_x$ on $\mathbb{T}^1$.
* `Papers.arxiv_2503_17466.hasIntrinsicOrder_heatSymbol`,
  `Papers.arxiv_2503_17466.isGH_one_heat`,
  `Papers.arxiv_2503_17466.indGH_heat_eq_one`,
  `Papers.arxiv_2503_17466.contDiff_evalTorus_heatOp`:
  GH-$1$ regularity and $C^k \to C^{k'}$ Sobolev embedding for the heat operator.
* `Papers.arxiv_2503_17466.hasIntrinsicOrder_waveSymbol`,
  `Papers.arxiv_2503_17466.not_isGH_wave_rat`,
  `Papers.arxiv_2503_17466.indGH_wave_rat_eq_top`:
  failure of GH-$r$ and infinite index for the rational-speed wave operator.
* `Papers.arxiv_2503_17466.isGloballyHypoelliptic_fourierMultiplier_iff`,
  `Papers.arxiv_2503_17466.isGloballyHypoelliptic_tfae`:
  Greenfield–Wallach criterion and equivalence between classical GH and finite
  $\mathrm{ind}_{GH}$.
* `Papers.arxiv_2503_17466.isGH_iff_exists_sobolev_order`,
  `Papers.arxiv_2503_17466.indGH_eq_sInf_single_sobolev_order`:
  single-Sobolev-order characterization via Bessel potentials.

## Source correspondence

* `main_v2.tex` (`arXiv:2503.17466`):
  * Introduction Theorem 1.1 and Section 2 (Remark 2.3, Theorem 2.4 `theoGH`, Corollary 2.5
    `coroGH`, Theorem 2.6 `theoGHindex`, Remark 2.7 `elliptic_is_GH-0`, Examples 2.8–2.11
    `example_log`, `Laplacian_GH-0`, `Heat_GH-1`, `Wave_GH-infty`, Theorem 2.13 `theoGW`,
    Corollary 2.14 `coro_GH_equiv`, Proposition 2.15 `prop_single_sobolev_order`,
    Corollary 2.16 `coro_ind_gr_char`).
-/

public section

open Complex Filter Function MeasureTheory PaperLib Set
open scoped ENNReal Real Topology

noncomputable section

namespace Papers.arxiv_2503_17466

local instance instFactTwoPiPosHypo : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Private Frequency-Ball and Indicator-Distribution Helpers -/

private lemma finite_l1Norm_le {n : ℕ} (R : ℝ) :
    {ξ : Fin n → ℤ | l1Norm ξ ≤ R}.Finite := by
  let M : ℤ := ⌈max R 0⌉
  have hsub : {ξ : Fin n → ℤ | l1Norm ξ ≤ R} ⊆
      Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-M) M) := by
    intro ξ hξ j _
    have hj : |(ξ j : ℝ)| ≤ l1Norm ξ := by
      rw [l1Norm_def]
      exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (ξ i : ℝ)) (Finset.mem_univ j)
    have hM : |(ξ j : ℝ)| ≤ (M : ℝ) :=
      hj.trans (hξ.trans ((le_max_left R 0).trans (Int.le_ceil _)))
    have h1 := abs_le.1 hM
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  exact (Set.Finite.pi fun _ ↦ Set.finite_Icc (-M) M).subset hsub

private lemma exists_pos_le_finset {α : Type*} (t : Finset α) (f : α → ℝ)
    (K₀ : ℝ) (hK₀ : 0 < K₀) (hf : ∀ a ∈ t, 0 < f a) :
    ∃ K > (0 : ℝ), K ≤ K₀ ∧ ∀ a ∈ t, K ≤ f a := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨K₀, hK₀, le_rfl, fun _ h ↦ by simp at h⟩
  | insert a s ha ih =>
    obtain ⟨K₁, hK₁, hK₁le, hK₁s⟩ := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    refine ⟨min K₁ (f a), lt_min hK₁ hfa, (min_le_left _ _).trans hK₁le, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hbs
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hK₁s b hbs)

private lemma exists_lower_bound_of_eventually_lower_bound {n : ℕ} {p : (Fin n → ℤ) → ℂ} {s : ℝ}
    (h : ∃ K₀ > (0 : ℝ), ∃ R : ℝ,
      ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 → R ≤ l1Norm ξ → K₀ * (l1Norm ξ) ^ s ≤ ‖p ξ‖) :
    ∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 → K * (l1Norm ξ) ^ s ≤ ‖p ξ‖ := by
  classical
  obtain ⟨K₀, hK₀, R, hR⟩ := h
  let S : Set (Fin n → ℤ) := {ξ | ξ ≠ 0 ∧ p ξ ≠ 0 ∧ l1Norm ξ ≤ R}
  have hSfin : S.Finite := (finite_l1Norm_le R).subset fun _ hξ ↦ hξ.2.2
  let ratio : (Fin n → ℤ) → ℝ := fun ξ ↦ ‖p ξ‖ / (l1Norm ξ) ^ s
  obtain ⟨K, hK, hKK₀, hKS⟩ := exists_pos_le_finset hSfin.toFinset ratio K₀ hK₀ fun ξ hξ ↦ by
    have hξS : ξ ∈ S := hSfin.mem_toFinset.1 hξ
    exact div_pos (norm_pos_iff.2 hξS.2.1) (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hξS.1) s)
  refine ⟨K, hK, fun ξ hξ hpξ ↦ ?_⟩
  rcases le_or_gt R (l1Norm ξ) with hge | hlt
  · exact (mul_le_mul_of_nonneg_right hKK₀
      (Real.rpow_nonneg (l1Norm_nonneg ξ) s)).trans (hR ξ hξ hpξ hge)
  · exact (le_div_iff₀ (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hξ) s)).1
      (hKS ξ (hSfin.mem_toFinset.2 ⟨hξ, hpξ, hlt.le⟩))

private lemma exists_lower_bound_of_finite_bad {n : ℕ} {p : (Fin n → ℤ) → ℂ} {s : ℝ}
    (hfin : {ξ : Fin n → ℤ | ξ ≠ 0 ∧ p ξ ≠ 0 ∧ ‖p ξ‖ ≤ (l1Norm ξ) ^ s}.Finite) :
    ∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 → K * (l1Norm ξ) ^ s ≤ ‖p ξ‖ := by
  classical
  let R : ℝ := 1 + ∑ ξ ∈ hfin.toFinset, l1Norm ξ
  refine exists_lower_bound_of_eventually_lower_bound ⟨1, zero_lt_one, R, fun ξ hξ hpξ hge ↦ ?_⟩
  rw [one_mul]
  by_contra hlt
  push Not at hlt
  have hle : l1Norm ξ ≤ ∑ η ∈ hfin.toFinset, l1Norm η :=
    Finset.single_le_sum (fun η _ ↦ l1Norm_nonneg η) (hfin.mem_toFinset.2 ⟨hξ, hpξ, hlt.le⟩)
  linarith

private lemma exists_indicator_dist {n : ℕ} (ξ : ℕ → Fin n → ℤ) :
    ∃ u : TorusDist n,
      (∀ η : Fin n → ℤ, u.fourierCoeff η = Set.indicator (Set.range ξ) (fun _ ↦ (1 : ℂ)) η) := by
  classical
  let c : (Fin n → ℤ) → ℂ := Set.indicator (Set.range ξ) (fun _ ↦ (1 : ℂ))
  have hbd : ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ η : Fin n → ℤ, ‖c η‖ ≤ C * (1 + ‖η‖) ^ M := by
    refine ⟨0, 1, zero_le_one, fun η ↦ ?_⟩
    by_cases hη : η ∈ Set.range ξ <;> simp [c, hη]
  exact ⟨TorusDistribution.ofFourierCoeffs c hbd,
    TorusDistribution.fourierCoeff_ofFourierCoeffs c hbd⟩

private lemma not_memSobolev_zero_of_indicator {n : ℕ} {ξ : ℕ → Fin n → ℤ}
    (hinj : Function.Injective ξ) {u : TorusDist n}
    (hu : ∀ η, u.fourierCoeff η = Set.indicator (Set.range ξ) (fun _ ↦ (1 : ℂ)) η) :
    ¬ MemSobolev 0 u := by
  rw [memSobolev_iff]
  intro hsum
  have hcomp := hsum.comp_injective hinj
  have hconst : ((fun ξ ↦ (1 + l2NormSq ξ) ^ (0 : ℝ) * ‖u.fourierCoeff ξ‖ ^ 2) ∘ ξ) =
      fun _ ↦ (1 : ℝ) := by
    ext j
    simp [hu (ξ j)]
  rw [hconst] at hcomp
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hcomp.tendsto_atTop_zero
  norm_num at h10

private lemma exists_injective_of_infinite {α : Type*} {S : Set α} (hS : S.Infinite) :
    ∃ f : ℕ → α, Function.Injective f ∧ ∀ j : ℕ, f j ∈ S := by
  have : Infinite S := hS.to_subtype
  let e := Infinite.natEmbedding S
  exact ⟨fun j ↦ (e j).1, fun _ _ h ↦ e.injective (Subtype.ext h), fun j ↦ (e j).2⟩

private lemma not_isSymbolOfOrder_of_seq_growth {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m m' : ℝ}
    (hm' : m' < m) (ξ : ℕ → Fin n → ℤ)
    (hnorm : ∀ k : ℕ, 1 ≤ k → l2NormSq (ξ k) = (k : ℝ) ^ 2)
    (hp : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ m ≤ ‖p (ξ k)‖) :
    ¬ IsSymbolOfOrder p m' := by
  rw [isSymbolOfOrder_iff]
  rintro ⟨C, hC, hbd⟩
  have hpos_diff : 0 < m - m' := sub_pos.2 hm'
  let B : ℝ := C * (2 : ℝ) ^ (max m' 0 / 2)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (B ^ (1 / (m - m'))) 1)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    exact_mod_cast this.le
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hkge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have h1 : (k : ℝ) ^ m ≤ C * (1 + (k : ℝ) ^ 2) ^ (m' / 2) := by
    simpa [hnorm k hk1] using (hp k hk1).trans (hbd (ξ k))
  have h2 : (1 + (k : ℝ) ^ 2) ^ (m' / 2) ≤ (2 : ℝ) ^ (max m' 0 / 2) * (k : ℝ) ^ m' := by
    have hpow : ((2 : ℕ) : ℝ) * (m' / 2) = m' := by push_cast; ring
    have hsq_rpow : ((k : ℝ) ^ 2) ^ (m' / 2) = (k : ℝ) ^ m' := by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hkpos.le, hpow]
    rcases le_or_gt 0 m' with hm'0 | hm'0
    · rw [max_eq_left hm'0]
      have hr := Real.rpow_le_rpow (by positivity)
        (by nlinarith : 1 + (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2) (by positivity : 0 ≤ m' / 2)
      rwa [Real.mul_rpow (by positivity) (sq_nonneg _), hsq_rpow] at hr
    · rw [max_eq_right hm'0.le, zero_div, Real.rpow_zero, one_mul]
      have hr := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hkpos)
        (by linarith : (k : ℝ) ^ 2 ≤ 1 + (k : ℝ) ^ 2) (by linarith : m' / 2 ≤ 0)
      rwa [hsq_rpow] at hr
  have h3 : (k : ℝ) ^ m ≤ B * (k : ℝ) ^ m' :=
    h1.trans ((mul_le_mul_of_nonneg_left h2 hC.le).trans (by dsimp only [B]; ring_nf; rfl))
  have h4 : (k : ℝ) ^ (m - m') ≤ B := by
    rw [Real.rpow_sub hkpos, div_le_iff₀ (Real.rpow_pos_of_pos hkpos m')]
    exact h3
  have h5 : (k : ℝ) ≤ B ^ (1 / (m - m')) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hkpos.le _) h4
      (by positivity : 0 ≤ 1 / (m - m'))
    rwa [← Real.rpow_mul hkpos.le, mul_one_div_cancel hpos_diff.ne', Real.rpow_one] at hr
  linarith [lt_of_le_of_lt (le_max_left _ _) hk]

/-! ### 2. Symbol Characterization of GH-$r$ and $\mathrm{ind}_{GH}$ -/

/-- Symbol characterization of global hypoellipticity with loss of $r$ derivatives for any symbol
$p$ admitting a finite order. -/
theorem isGH_iff_finite_zeros_and_lower_bound_of_exists_order {n : ℕ}
    {p : (Fin n → ℤ) → ℂ} (hp : ∃ m', IsSymbolOfOrder p m') (m r : ℝ) :
    IsGH p hp m r ↔
      ({ξ : Fin n → ℤ | p ξ = 0}.Finite ∧
        ∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 →
          K * (l1Norm ξ) ^ (m - r) ≤ ‖p ξ‖) := by
  classical
  constructor
  · intro hgh
    rw [isGH_iff] at hgh
    have hfin : {ξ : Fin n → ℤ | p ξ = 0}.Finite := by
      by_contra hinf
      obtain ⟨ξ, hinj, hξmem⟩ := exists_injective_of_infinite hinf
      obtain ⟨u, hu⟩ := exists_indicator_dist ξ
      have hpu0 : fourierMultiplier p hp u = 0 := TorusDistribution.ext_fourierCoeff fun η ↦ by
        rw [fourierCoeff_fourierMultiplier, TorusDistribution.fourierCoeff_zero, hu η]
        by_cases hη : η ∈ Set.range ξ
        · obtain ⟨j, rfl⟩ := hη
          have hp0 : p (ξ j) = 0 := hξmem j
          simp [hp0]
        · simp [hη]
      have hsob : MemSobolev (-m + r) (fourierMultiplier p hp u) := by
        rw [hpu0]; exact memSobolev_zero _
      have hu0 : MemSobolev 0 u := by
        have h := hgh (-m + r) u hsob
        rwa [show -m + r + m - r = 0 by ring] at h
      exact not_memSobolev_zero_of_indicator hinj hu hu0
    refine ⟨hfin, ?_⟩
    by_contra hnobd
    have hex : ∀ c > (0 : ℝ), ∃ ξ : Fin n → ℤ, ξ ≠ 0 ∧ p ξ ≠ 0 ∧
        ‖p ξ‖ / (l1Norm ξ) ^ (m - r) < c := by
      intro c hc
      by_contra hall
      push Not at hall
      refine hnobd ⟨c, hc, fun ξ hξ hpξ ↦ ?_⟩
      exact (le_div_iff₀ (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hξ) _)).1 (hall ξ hξ hpξ)
    let ratio : (Fin n → ℤ) → ℝ := fun ξ ↦ ‖p ξ‖ / (l1Norm ξ) ^ (m - r)
    let pick : ∀ c : ℝ, 0 < c → {ξ : Fin n → ℤ // ξ ≠ 0 ∧ p ξ ≠ 0 ∧ ratio ξ < c} :=
      fun c hc ↦ ⟨(hex c hc).choose, (hex c hc).choose_spec.1,
        (hex c hc).choose_spec.2.1, (hex c hc).choose_spec.2.2⟩
    let next : ℕ → {ξ : Fin n → ℤ // ξ ≠ 0 ∧ p ξ ≠ 0} → {ξ : Fin n → ℤ // ξ ≠ 0 ∧ p ξ ≠ 0} :=
      fun j prev ↦
        let c : ℝ := min (1 / (((j + 1 : ℕ) : ℝ) + 1)) (ratio prev.1)
        have hc : 0 < c := lt_min (by positivity)
          (div_pos (norm_pos_iff.2 prev.2.2)
            (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero prev.2.1) _))
        ⟨(pick c hc).1, (pick c hc).2.1, (pick c hc).2.2.1⟩
    let step : ℕ → {ξ : Fin n → ℤ // ξ ≠ 0 ∧ p ξ ≠ 0} :=
      Nat.rec ⟨(pick 1 zero_lt_one).1, (pick 1 zero_lt_one).2.1, (pick 1 zero_lt_one).2.2.1⟩ next
    have hnext_lt : ∀ j prev,
        ratio (next j prev).1 < min (1 / (((j + 1 : ℕ) : ℝ) + 1)) (ratio prev.1) := by
      intro j prev
      have hc : 0 < min (1 / (((j + 1 : ℕ) : ℝ) + 1)) (ratio prev.1) :=
        lt_min (by positivity)
          (div_pos (norm_pos_iff.2 prev.2.2)
            (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero prev.2.1) _))
      exact (pick _ hc).2.2.2
    have hstep_dec : ∀ j : ℕ, ratio (step (j + 1)).1 < ratio (step j).1 := fun j ↦
      lt_of_lt_of_le (hnext_lt j (step j)) (min_le_right _ _)
    have hstep_bd : ∀ j : ℕ, ratio (step j).1 < 1 / ((j : ℝ) + 1) := by
      intro j
      cases j with
      | zero =>
        have h0 : (step 0).1 = (pick 1 zero_lt_one).1 := rfl
        rw [h0]
        simpa using (pick 1 zero_lt_one).2.2.2
      | succ j => exact lt_of_lt_of_le (hnext_lt j (step j)) (min_le_left _ _)
    have hratio_anti : StrictAnti (fun j ↦ ratio (step j).1) :=
      strictAnti_nat_of_succ_lt hstep_dec
    let ξ : ℕ → Fin n → ℤ := fun j ↦ (step j).1
    have hinj : Function.Injective ξ := fun _ _ h ↦ hratio_anti.injective (congrArg ratio h)
    obtain ⟨u, hu⟩ := exists_indicator_dist ξ
    have hpu : MemSobolev (-m + r) (fourierMultiplier p hp u) := by
      rw [memSobolev_iff]
      let g : (Fin n → ℤ) → ℝ := fun η ↦
        (1 + l2NormSq η) ^ (-m + r) * ‖(fourierMultiplier p hp u).fourierCoeff η‖ ^ 2
      have hsupp : ∀ η, η ∉ Set.range ξ → g η = 0 := fun η hnot ↦ by
        simp [g, fourierCoeff_fourierMultiplier, hu η, hnot]
      rw [← hinj.summable_iff hsupp]
      have hsum_inv : Summable (fun j : ℕ ↦ (1 + (n : ℝ)) ^ |m - r| *
          (1 / (((j : ℝ) + 1) ^ 2))) := by
        have h2 : Summable fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) ^ 2) := by
          simp
        have hshift : Summable fun j : ℕ ↦ (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) :=
          (summable_nat_add_iff 1).2 h2
        simpa [Nat.cast_add, Nat.cast_one] using hshift.mul_left ((1 + (n : ℝ)) ^ |m - r|)
      refine hsum_inv.of_nonneg_of_le
        (fun j ↦ mul_nonneg (Real.rpow_nonneg (one_add_l2NormSq_pos _).le _) (sq_nonneg _))
        fun j ↦ ?_
      dsimp only [Function.comp_apply, g]
      rw [fourierCoeff_fourierMultiplier, hu (ξ j), Set.indicator_of_mem (Set.mem_range_self j),
        mul_one]
      have hξne : ξ j ≠ 0 := (step j).2.1
      have hlt : ‖p (ξ j)‖ ≤ (1 / ((j : ℝ) + 1)) * (l1Norm (ξ j)) ^ (m - r) :=
        ((div_lt_iff₀ (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hξne) _)).1 (hstep_bd j)).le
      have hsq : ‖p (ξ j)‖ ^ 2 ≤ (1 / (((j : ℝ) + 1) ^ 2)) * (l1Norm (ξ j)) ^ (2 * (m - r)) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hlt 2
        rw [mul_pow, one_div_pow, ← Real.rpow_natCast ((l1Norm (ξ j)) ^ (m - r)) 2,
          ← Real.rpow_mul (l1Norm_nonneg (ξ j))] at h1
        simpa [mul_comm] using h1
      have hwt := one_add_l2NormSq_rpow_le_l1Norm hξne (m - r)
      rw [show -(m - r) = -m + r by ring] at hwt
      have hcancel : (l1Norm (ξ j)) ^ (-(2 * (m - r))) * (l1Norm (ξ j)) ^ (2 * (m - r)) = 1 := by
        rw [← Real.rpow_add (l1Norm_pos_of_ne_zero hξne), neg_add_cancel, Real.rpow_zero]
      have hwt_nn : 0 ≤ (1 + (n : ℝ)) ^ |m - r| * (l1Norm (ξ j)) ^ (-(2 * (m - r))) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (l1Norm_nonneg _) _)
      calc
        (1 + l2NormSq (ξ j)) ^ (-m + r) * ‖p (ξ j)‖ ^ 2
            ≤ ((1 + (n : ℝ)) ^ |m - r| * (l1Norm (ξ j)) ^ (-(2 * (m - r)))) *
              ((1 / (((j : ℝ) + 1) ^ 2)) * (l1Norm (ξ j)) ^ (2 * (m - r))) :=
              mul_le_mul hwt hsq (sq_nonneg _) hwt_nn
        _ = (1 + (n : ℝ)) ^ |m - r| * (1 / (((j : ℝ) + 1) ^ 2)) *
              ((l1Norm (ξ j)) ^ (-(2 * (m - r))) * (l1Norm (ξ j)) ^ (2 * (m - r))) := by ring
        _ = (1 + (n : ℝ)) ^ |m - r| * (1 / (((j : ℝ) + 1) ^ 2)) := by rw [hcancel, mul_one]
    have hu0 : MemSobolev 0 u := by
      have h := hgh (-m + r) u hpu
      rwa [show -m + r + m - r = 0 by ring] at h
    exact not_memSobolev_zero_of_indicator hinj hu hu0
  · rintro ⟨hfin, K, hK, hbd⟩
    rw [isGH_iff]
    intro k u hu
    rw [memSobolev_iff] at hu ⊢
    let S : Set (Fin n → ℤ) := {ξ | ξ = 0 ∨ p ξ = 0}
    have hSfin : S.Finite := (Set.finite_singleton (0 : Fin n → ℤ)).union hfin
    let C : ℝ := (1 + (n : ℝ)) ^ |m - r| / K ^ 2
    let f : (Fin n → ℤ) → ℝ := fun ξ ↦ (1 + l2NormSq ξ) ^ (k + m - r) * ‖u.fourierCoeff ξ‖ ^ 2
    let g : (Fin n → ℤ) → ℝ := fun ξ ↦
      C * ((1 + l2NormSq ξ) ^ k * ‖(fourierMultiplier p hp u).fourierCoeff ξ‖ ^ 2)
    have hbound : ∀ ξ ∉ S, f ξ ≤ g ξ := by
      intro ξ hξS
      have hξ : ξ ≠ 0 := fun h ↦ hξS (Or.inl h)
      have hpξ : p ξ ≠ 0 := fun h ↦ hξS (Or.inr h)
      have h2 : K ^ 2 * (l1Norm ξ) ^ (2 * (m - r)) ≤ ‖p ξ‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (mul_nonneg hK.le (Real.rpow_nonneg (l1Norm_nonneg ξ) _))
          (hbd ξ hξ hpξ) 2
        rw [mul_pow, ← Real.rpow_natCast ((l1Norm ξ) ^ (m - r)) 2,
          ← Real.rpow_mul (l1Norm_nonneg ξ)] at hsq
        simpa [mul_comm] using hsq
      have hwt := one_add_l2NormSq_rpow_le_l1Norm hξ (-(m - r))
      simp only [neg_neg, abs_neg, mul_neg] at hwt
      have h3 : (1 + l2NormSq ξ) ^ (m - r) ≤ C * ‖p ξ‖ ^ 2 := by
        dsimp only [C]
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hK)]
        calc
          (1 + l2NormSq ξ) ^ (m - r) * K ^ 2
              ≤ ((1 + (n : ℝ)) ^ |m - r| * (l1Norm ξ) ^ (2 * (m - r))) * K ^ 2 :=
                mul_le_mul_of_nonneg_right hwt (sq_nonneg K)
          _ = (1 + (n : ℝ)) ^ |m - r| * (K ^ 2 * (l1Norm ξ) ^ (2 * (m - r))) := by ring
          _ ≤ (1 + (n : ℝ)) ^ |m - r| * ‖p ξ‖ ^ 2 :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
      dsimp only [f, g]
      rw [fourierCoeff_fourierMultiplier, norm_mul, mul_pow,
        show k + m - r = k + (m - r) by ring, Real.rpow_add (one_add_l2NormSq_pos ξ)]
      have hkn : 0 ≤ (1 + l2NormSq ξ) ^ k := Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le k
      calc
        (1 + l2NormSq ξ) ^ k * (1 + l2NormSq ξ) ^ (m - r) * ‖u.fourierCoeff ξ‖ ^ 2
            ≤ (1 + l2NormSq ξ) ^ k * (C * ‖p ξ‖ ^ 2) * ‖u.fourierCoeff ξ‖ ^ 2 := by gcongr
        _ = C * ((1 + l2NormSq ξ) ^ k * (‖p ξ‖ ^ 2 * ‖u.fourierCoeff ξ‖ ^ 2)) := by ring
    have hsum_compl : Summable (Set.indicator Sᶜ f) := by
      refine (hu.mul_left C).of_nonneg_of_le (fun ξ ↦ ?_) (fun ξ ↦ ?_)
      · by_cases hξ : ξ ∈ Sᶜ
        · rw [Set.indicator_of_mem hξ]
          exact mul_nonneg (Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le _) (sq_nonneg _)
        · rw [Set.indicator_of_notMem hξ]
      · by_cases hξ : ξ ∈ Sᶜ
        · rw [Set.indicator_of_mem hξ]; exact hbound ξ hξ
        · rw [Set.indicator_of_notMem hξ]
          exact mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le _) (sq_nonneg _))
    have hsum_S : Summable (Set.indicator S f) :=
      summable_of_ne_finset_zero (s := hSfin.toFinset) fun ξ hξ ↦ by
        rw [Set.indicator_of_notMem]; rwa [hSfin.mem_toFinset] at hξ
    have hadd : Set.indicator S f + Set.indicator Sᶜ f = f := by
      ext ξ; by_cases hξ : ξ ∈ S <;> simp [hξ]
    change Summable f
    rw [← hadd]
    exact hsum_S.add hsum_compl

/-- Symbol characterization of GH-$r$ for a symbol of intrinsic order $m$. -/
theorem isGH_iff_finite_zeros_and_lower_bound {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r : ℝ}
    (_hr : 0 ≤ r) (hp : HasIntrinsicOrder p m) :
    IsGH p hp.exists_order m r ↔
      ({ξ : Fin n → ℤ | p ξ = 0}.Finite ∧
        ∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 →
          K * (l1Norm ξ) ^ (m - r) ≤ ‖p ξ‖) :=
  isGH_iff_finite_zeros_and_lower_bound_of_exists_order hp.exists_order m r

/-- If $|p(\xi)| \le K' |\xi|^{m - r'}$ for infinitely many nonzero $\xi \in \mathbb{Z}^n$, then
$p(D)$ fails to be GH-$r$ for every $0 \le r < r'$. -/
theorem not_isGH_of_infinite_upper_bound {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r' : ℝ}
    (_hr' : 0 < r') (hp : HasIntrinsicOrder p m)
    (hinf : ∃ K' > (0 : ℝ),
      {ξ : Fin n → ℤ | ξ ≠ 0 ∧ ‖p ξ‖ ≤ K' * (l1Norm ξ) ^ (m - r')}.Infinite) :
    ∀ r : ℝ, 0 ≤ r → r < r' → ¬ IsGH p hp.exists_order m r := by
  intro r hr hrr' hgh
  obtain ⟨hfin, K, hK, hbd⟩ := (isGH_iff_finite_zeros_and_lower_bound hr hp).1 hgh
  obtain ⟨K', hK', hSinf⟩ := hinf
  let S : Set (Fin n → ℤ) := {ξ | ξ ≠ 0 ∧ ‖p ξ‖ ≤ K' * (l1Norm ξ) ^ (m - r')}
  have hdiff_inf : (S \ {ξ | p ξ = 0}).Infinite := hSinf.sdiff hfin
  let R : ℝ := (K' / K) ^ (1 / (r' - r))
  have hsub : S \ {ξ | p ξ = 0} ⊆ {ξ : Fin n → ℤ | l1Norm ξ ≤ R} := by
    rintro ξ ⟨⟨hξ, hup⟩, hpξ⟩
    have hpos : 0 < l1Norm ξ := l1Norm_pos_of_ne_zero hξ
    have hdiff_pos : 0 < r' - r := sub_pos.2 hrr'
    have h1 : (l1Norm ξ) ^ (r' - r) ≤ K' / K := by
      rw [le_div_iff₀ hK]
      have hpow : (l1Norm ξ) ^ (m - r) = (l1Norm ξ) ^ (r' - r) * (l1Norm ξ) ^ (m - r') := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      have h2 := (hbd ξ hξ hpξ).trans hup
      rw [hpow] at h2
      have hpos' : 0 < (l1Norm ξ) ^ (m - r') := Real.rpow_pos_of_pos hpos _
      nlinarith
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) h1
      (by positivity : 0 ≤ 1 / (r' - r))
    rwa [← Real.rpow_mul hpos.le, mul_one_div_cancel hdiff_pos.ne', Real.rpow_one] at h2
  exact hdiff_inf ((finite_l1Norm_le R).subset hsub)

/-- Lower bound on the global hypoellipticity index from infinitely many small symbol values. -/
theorem le_indGH_of_infinite_upper_bound {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r' : ℝ}
    (hr' : 0 < r') (hp : HasIntrinsicOrder p m)
    (hinf : ∃ K' > (0 : ℝ),
      {ξ : Fin n → ℤ | ξ ≠ 0 ∧ ‖p ξ‖ ≤ K' * (l1Norm ξ) ^ (m - r')}.Infinite) :
    ENNReal.ofReal r' ≤ indGH p hp.exists_order m := by
  rw [le_indGH_iff]
  intro r hr hgh
  have hle : r' ≤ r := by
    by_contra hlt
    push Not at hlt
    exact not_isGH_of_infinite_upper_bound hr' hp hinf r hr hlt hgh
  exact ENNReal.ofReal_le_ofReal hle

/-- Exact symbol characterization of $\mathrm{ind}_{GH}(p(D)) = r$ for $r \ge 0$. -/
theorem indGH_eq_iff {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m r : ℝ} (hr : 0 ≤ r)
    (hp : HasIntrinsicOrder p m) :
    indGH p hp.exists_order m = ENNReal.ofReal r ↔
      {ξ : Fin n → ℤ | p ξ = 0}.Finite ∧
      (∀ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 →
        K * (l1Norm ξ) ^ (m - (r + ε)) ≤ ‖p ξ‖) ∧
      (0 < r → ∀ ε > (0 : ℝ), ∃ K' > (0 : ℝ),
        {ξ : Fin n → ℤ | ξ ≠ 0 ∧ 0 < ‖p ξ‖ ∧
          ‖p ξ‖ ≤ K' * (l1Norm ξ) ^ (m - (r - ε))}.Infinite) := by
  constructor
  · intro hind
    have hgh_eps : ∀ ε > (0 : ℝ), IsGH p hp.exists_order m (r + ε) := by
      intro ε hε
      have hlt : indGH p hp.exists_order m < ENNReal.ofReal (r + ε) := by
        rw [hind]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      rw [indGH_def, sInf_lt_iff] at hlt
      rcases hlt with ⟨_, ⟨s, _, rfl, hghs⟩, hslt⟩
      exact hghs.mono ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hslt).le
    have hfin : {ξ : Fin n → ℤ | p ξ = 0}.Finite :=
      ((isGH_iff_finite_zeros_and_lower_bound (by linarith : 0 ≤ r + 1) hp).1
        (hgh_eps 1 zero_lt_one)).1
    refine ⟨hfin, fun ε hε ↦ ((isGH_iff_finite_zeros_and_lower_bound (by linarith) hp).1
        (hgh_eps ε hε)).2, fun hrpos ε hε ↦ ?_⟩
    let ε' : ℝ := min ε (r / 2)
    have hε'pos : 0 < ε' := lt_min hε (by linarith)
    have hre'nonneg : 0 ≤ r - ε' := by linarith [min_le_right ε (r / 2)]
    have hnotgh : ¬ IsGH p hp.exists_order m (r - ε') := by
      intro hgh
      have hle := indGH_le_of_isGH hre'nonneg hgh
      rw [hind] at hle
      linarith [(ENNReal.ofReal_le_ofReal_iff hre'nonneg).1 hle]
    refine ⟨1, zero_lt_one, ?_⟩
    by_contra hbadfin
    rw [Set.not_infinite] at hbadfin
    have hsubfin : {ξ : Fin n → ℤ | ξ ≠ 0 ∧ p ξ ≠ 0 ∧
        ‖p ξ‖ ≤ (l1Norm ξ) ^ (m - (r - ε'))}.Finite :=
      hbadfin.subset fun ξ hξ ↦ ⟨hξ.1, norm_pos_iff.2 hξ.2.1, by
        rw [one_mul]
        exact hξ.2.2.trans (Real.rpow_le_rpow_of_exponent_le (one_le_l1Norm_of_ne_zero hξ.1)
          (by linarith [min_le_left ε (r / 2)]))⟩
    exact hnotgh ((isGH_iff_finite_zeros_and_lower_bound hre'nonneg hp).2
      ⟨hfin, exists_lower_bound_of_finite_bad hsubfin⟩)
  · rintro ⟨hfin, hlow, hup⟩
    have hle : indGH p hp.exists_order m ≤ ENNReal.ofReal r := by
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.2 hδ
      have hgh : IsGH p hp.exists_order m (r + (δ : ℝ)) :=
        (isGH_iff_finite_zeros_and_lower_bound (by linarith) hp).2 ⟨hfin, hlow (δ : ℝ) hδpos⟩
      calc
        indGH p hp.exists_order m ≤ ENNReal.ofReal (r + (δ : ℝ)) :=
          indGH_le_of_isGH (by linarith) hgh
        _ = ENNReal.ofReal r + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hr hδpos.le, ENNReal.ofReal_coe_nnreal]
    have hge : ENNReal.ofReal r ≤ indGH p hp.exists_order m := by
      rcases eq_or_lt_of_le hr with rfl | hrpos
      · simp
      · rw [le_indGH_iff]
        intro s hs hghs
        have hrs : r ≤ s := by
          by_contra hlt
          push Not at hlt
          obtain ⟨K', hK', hSinf⟩ := hup hrpos ((r - s) / 2) (by linarith)
          have hsub : {ξ : Fin n → ℤ | ξ ≠ 0 ∧ 0 < ‖p ξ‖ ∧
              ‖p ξ‖ ≤ K' * (l1Norm ξ) ^ (m - (r - (r - s) / 2))} ⊆
              {ξ : Fin n → ℤ | ξ ≠ 0 ∧ ‖p ξ‖ ≤ K' * (l1Norm ξ) ^ (m - (r - (r - s) / 2))} :=
            fun _ h ↦ ⟨h.1, h.2.2⟩
          exact not_isGH_of_infinite_upper_bound (by linarith : 0 < r - (r - s) / 2) hp
            ⟨K', hK', hSinf.mono hsub⟩ s hs (by linarith) hghs
        exact ENNReal.ofReal_le_ofReal hrs
    exact le_antisymm hle hge

/-! ### 3. Elliptic Multipliers and Canonical Examples -/

/-- Every elliptic Fourier multiplier of intrinsic order $m$ is GH-$0$. -/
theorem isGH_zero_of_isEllipticSymbol {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m : ℝ}
    (hell : IsEllipticSymbol p m) (hp : HasIntrinsicOrder p m) :
    IsGH p hp.exists_order m 0 := by
  rw [isEllipticSymbol_def] at hell
  obtain ⟨_, c, R, hc, hbd⟩ := hell
  rw [isGH_iff_finite_zeros_and_lower_bound le_rfl hp]
  refine ⟨?_, ?_⟩
  · refine (finite_l1Norm_le R).subset fun ξ hξ ↦ ?_
    by_contra hgt
    have hgt' : R < l1Norm ξ := lt_of_not_ge hgt
    have h1 := hbd ξ hgt'.le
    rw [Set.mem_ofPred_eq] at hξ
    rw [hξ, norm_zero] at h1
    have hpos : 0 < c * (1 + l2NormSq ξ) ^ (m / 2) :=
      mul_pos hc (Real.rpow_pos_of_pos (one_add_l2NormSq_pos ξ) _)
    linarith
  · refine exists_lower_bound_of_eventually_lower_bound
      ⟨c * (1 + (n : ℝ)) ^ (-|m / 2|), by positivity, R, fun ξ hξ _ hge ↦ ?_⟩
    have hcomp := l1Norm_rpow_le_one_add_l2NormSq hξ (-m / 2)
    rw [show -(2 * (-m / 2)) = m by ring, show -(-m / 2) = m / 2 by ring,
      neg_div, abs_neg] at hcomp
    have hinv : (1 + (n : ℝ)) ^ (-|m / 2|) * (l1Norm ξ) ^ m ≤ (1 + l2NormSq ξ) ^ (m / 2) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul,
        div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
      simpa [mul_comm] using hcomp
    calc
      c * (1 + (n : ℝ)) ^ (-|m / 2|) * (l1Norm ξ) ^ (m - 0)
          = c * ((1 + (n : ℝ)) ^ (-|m / 2|) * (l1Norm ξ) ^ m) := by rw [sub_zero]; ring
      _ ≤ c * (1 + l2NormSq ξ) ^ (m / 2) := mul_le_mul_of_nonneg_left hinv hc.le
      _ ≤ ‖p ξ‖ := hbd ξ hge

/-- Every elliptic Fourier multiplier of intrinsic order $m$ has global hypoellipticity
index $0$. -/
theorem indGH_eq_zero_of_isEllipticSymbol {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m : ℝ}
    (hell : IsEllipticSymbol p m) (hp : HasIntrinsicOrder p m) :
    indGH p hp.exists_order m = 0 := by
  have hle := indGH_le_of_isGH le_rfl (isGH_zero_of_isEllipticSymbol hell hp)
  simp only [ENNReal.ofReal_zero] at hle
  exact nonpos_iff_eq_zero.1 hle

/-- Non-elliptic Fourier multiplier symbol $p(\xi) = \xi / \log(e + |\xi|)$ on $\mathbb{T}^1$
with intrinsic order $1$ and global hypoellipticity index $0$. -/
def logMultiplierSymbol : (Fin 1 → ℤ) → ℂ :=
  fun ξ ↦ (ξ 0 : ℂ) / ((Real.log (Real.exp 1 + |(ξ 0 : ℝ)|) : ℝ) : ℂ)

theorem logMultiplierSymbol_def :
    logMultiplierSymbol = fun ξ ↦ (ξ 0 : ℂ) / ((Real.log (Real.exp 1 + |(ξ 0 : ℝ)|) : ℝ) : ℂ) :=
  by rfl

@[simp]
theorem logMultiplierSymbol_apply (ξ : Fin 1 → ℤ) :
    logMultiplierSymbol ξ = (ξ 0 : ℂ) / ((Real.log (Real.exp 1 + |(ξ 0 : ℝ)|) : ℝ) : ℂ) :=
  by rfl

private lemma one_le_log_exp_add_abs (x : ℝ) : 1 ≤ Real.log (Real.exp 1 + |x|) :=
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + |x|) :=
      Real.log_le_log (Real.exp_pos 1) (by linarith [abs_nonneg x])

private lemma log_le_rpow_div {y α : ℝ} (hy : 0 < y) (hα : 0 < α) :
    Real.log y ≤ y ^ α / α := by
  rw [le_div_iff₀ hα, mul_comm, ← Real.log_rpow hy]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy α)]

/-- The logarithmic multiplier symbol has intrinsic order $1$. -/
theorem hasIntrinsicOrder_logMultiplierSymbol : HasIntrinsicOrder logMultiplierSymbol 1 := by
  refine hasIntrinsicOrder_of_isSymbolOfOrder_and_lower ?_ ?_
  · rw [isSymbolOfOrder_iff]
    refine ⟨1, zero_lt_one, fun ξ ↦ ?_⟩
    rw [one_mul, logMultiplierSymbol_apply, norm_div, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_abs _))]
    have h1 : |(ξ 0 : ℝ)| / Real.log (Real.exp 1 + |(ξ 0 : ℝ)|) ≤ |(ξ 0 : ℝ)| :=
      div_le_self (abs_nonneg _) (one_le_log_exp_add_abs _)
    have h2 : |(ξ 0 : ℝ)| ≤ (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2) := by
      have hl2 : l2NormSq ξ = (ξ 0 : ℝ) ^ 2 := by simp [l2NormSq_def]
      rw [hl2, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    exact h1.trans h2
  · intro m' hm' hord
    let m'' : ℝ := max m' (1 / 2)
    have hm''_pos : 0 < m'' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hm''_lt : m'' < 1 := max_lt hm' (by norm_num)
    have hord'' : IsSymbolOfOrder logMultiplierSymbol m'' := hord.mono (le_max_left m' (1 / 2))
    rw [isSymbolOfOrder_iff] at hord''
    obtain ⟨C, hC, hbd⟩ := hord''
    let α : ℝ := (1 - m'') / 2
    have hα : 0 < α := by dsimp only [α]; linarith
    let E : ℝ := Real.exp 1 + 1
    have hE : 0 < E := by positivity
    let B : ℝ := C * (2 : ℝ) ^ (m'' / 2) * (E ^ α / α)
    obtain ⟨k, hk⟩ := exists_nat_gt (max (B ^ (1 / α)) 1)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := (le_max_right _ _).trans hk.le
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    let ξ : Fin 1 → ℤ := fun _ ↦ (k : ℤ)
    have hξ := hbd ξ
    rw [logMultiplierSymbol_apply, norm_div] at hξ
    have hlog_pos : 0 < Real.log (Real.exp 1 + (k : ℝ)) := by
      simpa [abs_of_pos hkpos] using lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_abs (k : ℝ))
    have hl2 : l2NormSq ξ = (k : ℝ) ^ 2 := by simp [l2NormSq_def, ξ]
    have hden : Real.log (Real.exp 1 + (k : ℝ)) ≤ (E ^ α / α) * (k : ℝ) ^ α := by
      have h1 := Real.log_le_log (by positivity) (by dsimp only [E]; nlinarith [Real.exp_pos 1] :
        Real.exp 1 + (k : ℝ) ≤ E * (k : ℝ))
      have h2 := log_le_rpow_div (by positivity : 0 < E * (k : ℝ)) hα
      rw [Real.mul_rpow hE.le hkpos.le, mul_div_right_comm] at h2
      exact h1.trans h2
    have hupper : (1 + (k : ℝ) ^ 2) ^ (m'' / 2) ≤ (2 : ℝ) ^ (m'' / 2) * (k : ℝ) ^ m'' := by
      have hsq_rpow : ((k : ℝ) ^ 2) ^ (m'' / 2) = (k : ℝ) ^ m'' := by
        rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hkpos.le,
          show ((2 : ℕ) : ℝ) * (m'' / 2) = m'' by push_cast; ring]
      have hr := Real.rpow_le_rpow (by positivity)
        (by nlinarith : 1 + (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2) (by positivity : 0 ≤ m'' / 2)
      rwa [Real.mul_rpow (by positivity) (sq_nonneg _), hsq_rpow] at hr
    have hstep : (k : ℝ) / Real.log (Real.exp 1 + (k : ℝ)) ≤
        C * ((2 : ℝ) ^ (m'' / 2) * (k : ℝ) ^ m'') := by
      have hξ' :
          (k : ℝ) / Real.log (Real.exp 1 + (k : ℝ)) ≤ C * (1 + (k : ℝ) ^ 2) ^ (m'' / 2) := by
        rw [hl2] at hξ
        simpa only [ξ, Complex.norm_intCast, Int.cast_natCast, Complex.norm_natCast,
          abs_of_pos hkpos, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog_pos] using hξ
      exact hξ'.trans (mul_le_mul_of_nonneg_left hupper hC.le)
    have hstep2 : (k : ℝ) ≤ B * (k : ℝ) ^ (m'' + α) := by
      calc
        (k : ℝ) ≤ C * ((2 : ℝ) ^ (m'' / 2) * (k : ℝ) ^ m'') * Real.log (Real.exp 1 + (k : ℝ)) :=
          (div_le_iff₀ hlog_pos).1 hstep
        _ ≤ C * ((2 : ℝ) ^ (m'' / 2) * (k : ℝ) ^ m'') * ((E ^ α / α) * (k : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        _ = B * ((k : ℝ) ^ m'' * (k : ℝ) ^ α) := by dsimp only [B]; ring
        _ = B * (k : ℝ) ^ (m'' + α) := by rw [Real.rpow_add hkpos]
    have hstep3 : (k : ℝ) ^ α ≤ B := by
      have hprod : (k : ℝ) ^ (m'' + α) * (k : ℝ) ^ α = (k : ℝ) := by
        rw [← Real.rpow_add hkpos, show m'' + α + α = 1 by dsimp only [α]; ring, Real.rpow_one]
      have hpos' : 0 < (k : ℝ) ^ (m'' + α) := Real.rpow_pos_of_pos hkpos _
      nlinarith
    have hstep4 : (k : ℝ) ≤ B ^ (1 / α) := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hkpos.le _) hstep3
        (by positivity : 0 ≤ 1 / α)
      rwa [← Real.rpow_mul hkpos.le, mul_one_div_cancel hα.ne', Real.rpow_one] at hr
    linarith [lt_of_le_of_lt (le_max_left _ _) hk]

/-- The logarithmic multiplier on $\mathbb{T}^1$ has global hypoellipticity index $0$. -/
theorem indGH_logMultiplierSymbol :
    indGH logMultiplierSymbol hasIntrinsicOrder_logMultiplierSymbol.exists_order 1 = 0 := by
  rw [← ENNReal.ofReal_zero, indGH_eq_iff le_rfl hasIntrinsicOrder_logMultiplierSymbol]
  refine ⟨?_, fun ε hε ↦ ?_, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
  · refine (Set.finite_singleton (0 : Fin 1 → ℤ)).subset fun ξ hξ ↦ ?_
    rw [Set.mem_ofPred_eq, logMultiplierSymbol_apply, div_eq_zero_iff] at hξ
    have hlogne : ((Real.log (Real.exp 1 + |(ξ 0 : ℝ)|) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_abs _)).ne'
    have h0 : ξ 0 = 0 := by
      rcases hξ with h | h
      · exact_mod_cast h
      · exact absurd h hlogne
    rw [Set.mem_singleton_iff]
    ext j; fin_cases j; exact h0
  · let E : ℝ := Real.exp 1 + 1
    have hE : 0 < E := by positivity
    refine ⟨ε / E ^ ε, by positivity, fun ξ hξ _ ↦ ?_⟩
    have hl1 : l1Norm ξ = |(ξ 0 : ℝ)| := by simp [l1Norm_def]
    have hpos : 0 < |(ξ 0 : ℝ)| := by rw [← hl1]; exact l1Norm_pos_of_ne_zero hξ
    have hge1 : 1 ≤ |(ξ 0 : ℝ)| := by rw [← hl1]; exact one_le_l1Norm_of_ne_zero hξ
    have hlog_pos : 0 < Real.log (Real.exp 1 + |(ξ 0 : ℝ)|) :=
      lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_abs _)
    have hlog_le : Real.log (Real.exp 1 + |(ξ 0 : ℝ)|) ≤ (E ^ ε / ε) * |(ξ 0 : ℝ)| ^ ε := by
      have h1 := Real.log_le_log (by positivity) (by dsimp only [E]; nlinarith [Real.exp_pos 1] :
        Real.exp 1 + |(ξ 0 : ℝ)| ≤ E * |(ξ 0 : ℝ)|)
      have h2 := log_le_rpow_div (by positivity : 0 < E * |(ξ 0 : ℝ)|) hε
      rw [Real.mul_rpow hE.le hpos.le, mul_div_right_comm] at h2
      exact h1.trans h2
    rw [logMultiplierSymbol_apply, norm_div, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hlog_pos, hl1, zero_add, le_div_iff₀ hlog_pos]
    calc
      ε / E ^ ε * |(ξ 0 : ℝ)| ^ (1 - ε) * Real.log (Real.exp 1 + |(ξ 0 : ℝ)|)
          ≤ ε / E ^ ε * |(ξ 0 : ℝ)| ^ (1 - ε) * ((E ^ ε / ε) * |(ξ 0 : ℝ)| ^ ε) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (ε / E ^ ε * (E ^ ε / ε)) * (|(ξ 0 : ℝ)| ^ (1 - ε) * |(ξ 0 : ℝ)| ^ ε) := by ring
      _ = |(ξ 0 : ℝ)| := by
            rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
            field_simp [hε.ne', (Real.rpow_pos_of_pos hE ε).ne']

/-- The logarithmic multiplier symbol is not elliptic of order $1$, showing that the converse
of ellipticity implying $\mathrm{ind}_{GH} = 0$ fails. -/
theorem not_isEllipticSymbol_logMultiplierSymbol :
    ¬ IsEllipticSymbol logMultiplierSymbol 1 := by
  rw [isEllipticSymbol_def]
  rintro ⟨_, c, R, hc, hbd⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max R 1) (Real.exp (1 / c)))
  have hkR : R ≤ (k : ℝ) := ((le_max_left R 1).trans (le_max_left _ _)).trans hk.le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := ((le_max_right R 1).trans (le_max_left _ _)).trans hk.le
  have hkexp : Real.exp (1 / c) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  let ξ : Fin 1 → ℤ := fun _ ↦ (k : ℤ)
  have h1 := hbd ξ (by simpa [l1Norm_def, ξ, abs_of_pos hkpos] using hkR)
  have hl2 : (k : ℝ) ≤ (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2) := by
    have hsq : l2NormSq ξ = (k : ℝ) ^ 2 := by simp [l2NormSq_def, ξ]
    calc
      (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) := (Real.sqrt_sq hkpos.le).symm
      _ ≤ Real.sqrt (1 + (k : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = (1 + l2NormSq ξ) ^ ((1 : ℝ) / 2) := by rw [hsq, Real.sqrt_eq_rpow]
  have hlog_pos : 0 < Real.log (Real.exp 1 + (k : ℝ)) := by
    simpa [abs_of_pos hkpos] using lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_abs (k : ℝ))
  have h2 : c * (k : ℝ) ≤ (k : ℝ) / Real.log (Real.exp 1 + (k : ℝ)) := by
    have hnorm : ‖logMultiplierSymbol ξ‖ = (k : ℝ) / Real.log (Real.exp 1 + (k : ℝ)) := by
      rw [logMultiplierSymbol_apply, norm_div]
      simp [ξ, abs_of_pos hkpos, abs_of_pos hlog_pos]
    rw [← hnorm]
    exact (mul_le_mul_of_nonneg_left hl2 hc.le).trans h1
  have h3 : Real.log (Real.exp 1 + (k : ℝ)) ≤ 1 / c := by
    rw [le_div_iff₀ hc]
    have h2' := (le_div_iff₀ hlog_pos).1 h2
    nlinarith
  have h4 : 1 / c < Real.log (Real.exp 1 + (k : ℝ)) := by
    rw [← Real.log_exp (1 / c)]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_pos 1])
  linarith

private lemma norm_laplacianSymbol (n : ℕ) (ξ : Fin n → ℤ) :
    ‖laplacianSymbol n ξ‖ = l2NormSq ξ := by
  rw [laplacianSymbol_apply, norm_neg]
  have heq : (∑ j : Fin n, (ξ j : ℂ) ^ 2) = ((l2NormSq ξ : ℝ) : ℂ) := by
    rw [l2NormSq_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (l2NormSq_nonneg ξ)]

/-- The torus Laplacian $\Delta_{\mathbb{T}^n}$ ($n \ge 1$) has intrinsic order $2$. -/
theorem hasIntrinsicOrder_laplacianSymbol {n : ℕ} (hn : 1 ≤ n) :
    HasIntrinsicOrder (laplacianSymbol n) 2 := by
  refine hasIntrinsicOrder_of_isSymbolOfOrder_and_lower ?_ ?_
  · rw [isSymbolOfOrder_iff]
    refine ⟨1, zero_lt_one, fun ξ ↦ ?_⟩
    rw [norm_laplacianSymbol, one_mul, div_self two_ne_zero, Real.rpow_one]
    linarith
  · intro m' hm'
    let j₀ : Fin n := ⟨0, hn⟩
    refine not_isSymbolOfOrder_of_seq_growth hm' (fun k ↦ Pi.single j₀ (k : ℤ))
      (fun k _ ↦ by simp [l2NormSq_def, Pi.single_apply])
      (fun k _ ↦ by
        rw [norm_laplacianSymbol, l2NormSq_def, Real.rpow_two]
        simp [Pi.single_apply])

/-- The torus Laplacian symbol is elliptic of order $2$. -/
theorem isEllipticSymbol_laplacianSymbol (n : ℕ) :
    IsEllipticSymbol (laplacianSymbol n) 2 := by
  rw [isEllipticSymbol_def, isSymbolOfOrder_iff]
  refine ⟨⟨1, zero_lt_one, fun ξ ↦ by
      rw [norm_laplacianSymbol, one_mul, div_self two_ne_zero, Real.rpow_one]; linarith⟩,
    1 / 2, 1, by positivity, fun ξ hge ↦ ?_⟩
  rw [norm_laplacianSymbol, div_self two_ne_zero, Real.rpow_one]
  have hne : ξ ≠ 0 := fun h0 ↦ by rw [h0, l1Norm_zero] at hge; linarith
  have hex : ∃ j : Fin n, ξ j ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j, hj⟩ := hex
  have h1 : (1 : ℝ) ≤ (ξ j : ℝ) ^ 2 := by
    have hreal : (1 : ℝ) ≤ |(ξ j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    nlinarith [sq_abs (ξ j : ℝ)]
  have hl2 : 1 ≤ l2NormSq ξ := by
    rw [l2NormSq_def]
    exact h1.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i : ℝ)) (Finset.mem_univ j))
  linarith

/-- The torus Laplacian $\Delta_{\mathbb{T}^n}$ ($n \ge 1$) is GH-$0$. -/
theorem isGH_zero_laplacian {n : ℕ} (hn : 1 ≤ n) :
    IsGH (laplacianSymbol n) (hasIntrinsicOrder_laplacianSymbol hn).exists_order 2 0 :=
  isGH_zero_of_isEllipticSymbol (isEllipticSymbol_laplacianSymbol n)
    (hasIntrinsicOrder_laplacianSymbol hn)

/-- The torus Laplacian $\Delta_{\mathbb{T}^n}$ ($n \ge 1$) has global hypoellipticity
index $0$. -/
theorem indGH_laplacian_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    indGH (laplacianSymbol n) (hasIntrinsicOrder_laplacianSymbol hn).exists_order 2 = 0 :=
  indGH_eq_zero_of_isEllipticSymbol (isEllipticSymbol_laplacianSymbol n)
    (hasIntrinsicOrder_laplacianSymbol hn)

/-- The first-order derivative operator $\partial_x$ on $\mathbb{T}^1$ (with symbol
$p(\xi) = i\xi$) has intrinsic order $1$. -/
theorem hasIntrinsicOrder_partialDeriv1DSymbol :
    HasIntrinsicOrder (fun ξ : Fin 1 → ℤ ↦ Complex.I * (ξ 0 : ℂ)) 1 := by
  refine hasIntrinsicOrder_of_isSymbolOfOrder_and_lower ?_ ?_
  · rw [isSymbolOfOrder_iff]
    refine ⟨1, zero_lt_one, fun ξ ↦ ?_⟩
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    have hl2 : l2NormSq ξ = (ξ 0 : ℝ) ^ 2 := by simp [l2NormSq_def]
    rw [hl2, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  · intro m' hm'
    refine not_isSymbolOfOrder_of_seq_growth hm' (fun k _ ↦ (k : ℤ))
      (fun k _ ↦ by simp [l2NormSq_def])
      (fun k _ ↦ by simp [Real.rpow_one])

/-- The operator $\partial_x$ on $\mathbb{T}^1$ is GH-$0$. -/
theorem isGH_zero_partialDeriv1D :
    IsGH (fun ξ : Fin 1 → ℤ ↦ Complex.I * (ξ 0 : ℂ))
      hasIntrinsicOrder_partialDeriv1DSymbol.exists_order 1 0 := by
  have hell : IsEllipticSymbol (fun ξ : Fin 1 → ℤ ↦ Complex.I * (ξ 0 : ℂ)) 1 := by
    rw [isEllipticSymbol_def, isSymbolOfOrder_iff]
    refine ⟨⟨1, zero_lt_one, fun ξ ↦ by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        have hl2 : l2NormSq ξ = (ξ 0 : ℝ) ^ 2 := by simp [l2NormSq_def]
        rw [hl2, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)⟩,
      1 / Real.sqrt 2, 1, by positivity, fun ξ hge ↦ ?_⟩
    have hl1 : l1Norm ξ = |(ξ 0 : ℝ)| := by simp [l1Norm_def]
    have hl2 : l2NormSq ξ = (ξ 0 : ℝ) ^ 2 := by simp [l2NormSq_def]
    have h1 : 1 ≤ |(ξ 0 : ℝ)| := by rwa [← hl1]
    have hrt : Real.sqrt (1 + (ξ 0 : ℝ) ^ 2) ≤ Real.sqrt 2 * |(ξ 0 : ℝ)| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (ξ 0 : ℝ)])
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    rw [hl2, ← Real.sqrt_eq_rpow, one_div, inv_mul_le_iff₀ (Real.sqrt_pos.2 two_pos)]
    exact hrt
  exact isGH_zero_of_isEllipticSymbol hell hasIntrinsicOrder_partialDeriv1DSymbol

/-- The operator $\partial_x$ on $\mathbb{T}^1$ has global hypoellipticity index $0$. -/
theorem indGH_partialDeriv1D_eq_zero :
    indGH (fun ξ : Fin 1 → ℤ ↦ Complex.I * (ξ 0 : ℂ))
      hasIntrinsicOrder_partialDeriv1DSymbol.exists_order 1 = 0 := by
  have hle := indGH_le_of_isGH le_rfl isGH_zero_partialDeriv1D
  simp only [ENNReal.ofReal_zero] at hle
  exact nonpos_iff_eq_zero.1 hle

/-! ### 4. The Heat Operator and $C^k \to C^{k'}$ Sobolev Regularity -/

private lemma norm_sq_heatSymbol (n : ℕ) (ξ : Fin (n + 1) → ℤ) :
    ‖heatSymbol n ξ‖ ^ 2 = (ξ 0 : ℝ) ^ 2 + (∑ j : Fin n, (ξ j.succ : ℝ) ^ 2) ^ 2 := by
  have hsum : (∑ j : Fin n, (ξ j.succ : ℂ) ^ 2) =
      (((∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hre : (heatSymbol n ξ).re = ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 := by
    rw [heatSymbol_apply, hsum, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    simp
  have him : (heatSymbol n ξ).im = (ξ 0 : ℝ) := by
    rw [heatSymbol_apply, hsum, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    simp
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  ring

/-- The heat operator $\partial_{x_1} - \Delta_{\mathbb{T}^n}$ on $\mathbb{T}^{n+1}$ ($n \ge 1$)
has intrinsic order $2$. -/
theorem hasIntrinsicOrder_heatSymbol {n : ℕ} (hn : 1 ≤ n) :
    HasIntrinsicOrder (heatSymbol n) 2 := by
  refine hasIntrinsicOrder_of_isSymbolOfOrder_and_lower ?_ ?_
  · rw [isSymbolOfOrder_iff]
    refine ⟨1, zero_lt_one, fun ξ ↦ ?_⟩
    rw [one_mul, div_self two_ne_zero, Real.rpow_one]
    have hsplit : l2NormSq ξ = (ξ 0 : ℝ) ^ 2 + ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 := by
      rw [l2NormSq_def, Fin.sum_univ_succ]
    have hnonneg : 0 ≤ ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : ‖heatSymbol n ξ‖ ^ 2 ≤ (1 + l2NormSq ξ) ^ 2 := by
      rw [norm_sq_heatSymbol, hsplit]
      nlinarith [sq_nonneg (ξ 0 : ℝ)]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (one_add_l2NormSq_pos ξ).le] at h1
  · intro m' hm'
    let j₀ : Fin n := ⟨0, hn⟩
    refine not_isSymbolOfOrder_of_seq_growth hm' (fun k ↦ Pi.single j₀.succ (k : ℤ))
      (fun k _ ↦ by simp [l2NormSq_def, Pi.single_apply])
      (fun k _ ↦ by
        have hsq : ‖heatSymbol n (Pi.single j₀.succ (k : ℤ))‖ ^ 2 = ((k : ℝ) ^ 2) ^ 2 := by
          rw [norm_sq_heatSymbol]
          have h0 : (Pi.single j₀.succ (k : ℤ) : Fin (n + 1) → ℤ) 0 = 0 :=
            Pi.single_eq_of_ne (Fin.succ_ne_zero j₀).symm _
          have hsum :
              ∑ j : Fin n, ((Pi.single j₀.succ (k : ℤ) : Fin (n + 1) → ℤ) j.succ : ℝ) ^ 2 =
              (k : ℝ) ^ 2 := by
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hj
              have hne : j.succ ≠ j₀.succ := fun h ↦ hj (Fin.succ_injective _ h)
              simp [Pi.single_eq_of_ne hne]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          rw [h0, hsum]; simp
        have hrt := congrArg Real.sqrt hsq
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (sq_nonneg _)] at hrt
        rw [hrt, Real.rpow_two])

/-- The heat operator $\partial_{x_1} - \Delta_{\mathbb{T}^n}$ on $\mathbb{T}^{n+1}$
is not elliptic of order $2$. -/
theorem not_isEllipticSymbol_heatSymbol (n : ℕ) :
    ¬ IsEllipticSymbol (heatSymbol n) 2 := by
  rw [isEllipticSymbol_def]
  rintro ⟨_, c, R, hc, hbd⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max R 1) (1 / c))
  have hkR : R ≤ (k : ℝ) := ((le_max_left R 1).trans (le_max_left _ _)).trans hk.le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := ((le_max_right R 1).trans (le_max_left _ _)).trans hk.le
  have hkc : 1 / c < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  let ξ : Fin (n + 1) → ℤ := Pi.single 0 (k : ℤ)
  have hl1 : l1Norm ξ = (k : ℝ) := by
    rw [l1Norm_def, Finset.sum_eq_single 0]
    · simp [ξ]
    · intro j _ hj; simp [ξ, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hl2 : l2NormSq ξ = (k : ℝ) ^ 2 := by simp [l2NormSq_def, ξ, Pi.single_apply]
  have hnorm : ‖heatSymbol n ξ‖ = (k : ℝ) := by
    have hsq : ‖heatSymbol n ξ‖ ^ 2 = (k : ℝ) ^ 2 := by
      rw [norm_sq_heatSymbol]
      have h0 : ξ 0 = (k : ℤ) := by simp [ξ]
      have hs : ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [ξ]
      rw [h0, hs]; simp
    have hrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (k : ℝ))] at hrt
  have h1 := hbd ξ (by rw [hl1]; exact hkR)
  rw [hl2, hnorm, div_self two_ne_zero, Real.rpow_one] at h1
  have hck : 1 < c * (k : ℝ) := by rwa [div_lt_iff₀ hc, mul_comm] at hkc
  have h2 : (k : ℝ) < c * (k : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- The heat operator $\partial_{x_1} - \Delta_{\mathbb{T}^n}$ on $\mathbb{T}^{n+1}$ ($n \ge 1$)
is GH-$1$. -/
theorem isGH_one_heat {n : ℕ} (hn : 1 ≤ n) :
    IsGH (heatSymbol n) (hasIntrinsicOrder_heatSymbol hn).exists_order 2 1 := by
  have hlower_sq : ∀ ξ : Fin (n + 1) → ℤ, l2NormSq ξ ≤ ‖heatSymbol n ξ‖ ^ 2 := fun ξ ↦ by
    rw [norm_sq_heatSymbol, l2NormSq_def, Fin.sum_univ_succ]
    have hnat : ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 =
        ((∑ j : Fin n, (ξ j.succ).natAbs ^ 2 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Int.cast_pow, ← Int.natAbs_sq (ξ j.succ)]
      norm_cast
    have hsq : ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 ≤ (∑ j : Fin n, (ξ j.succ : ℝ) ^ 2) ^ 2 := by
      rw [hnat]
      exact_mod_cast Nat.le_self_pow two_ne_zero (∑ j : Fin n, (ξ j.succ).natAbs ^ 2)
    linarith
  rw [isGH_iff_finite_zeros_and_lower_bound zero_le_one (hasIntrinsicOrder_heatSymbol hn)]
  refine ⟨?_, 1 / Real.sqrt ((n + 1 : ℕ) : ℝ), by positivity, fun ξ _ _ ↦ ?_⟩
  · refine (Set.finite_singleton (0 : Fin (n + 1) → ℤ)).subset fun ξ hξ ↦ ?_
    rw [Set.mem_ofPred_eq] at hξ
    have hle := hlower_sq ξ
    rw [hξ, norm_zero, zero_pow two_ne_zero] at hle
    have h0 : l2NormSq ξ = 0 := le_antisymm hle (l2NormSq_nonneg ξ)
    rw [Set.mem_singleton_iff]
    ext j
    have hj : (ξ j : ℝ) ^ 2 ≤ l2NormSq ξ := by
      rw [l2NormSq_def]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i : ℝ)) (Finset.mem_univ j)
    have hr0 : (ξ j : ℝ) = 0 := sq_eq_zero_iff.1 (le_antisymm (hj.trans h0.le) (sq_nonneg _))
    exact_mod_cast hr0
  · rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, one_div,
      inv_mul_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
    have hsq : (l1Norm ξ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * ‖heatSymbol n ξ‖ ^ 2 :=
      (l1Norm_sq_le_card_mul_l2NormSq ξ).trans
        (mul_le_mul_of_nonneg_left (hlower_sq ξ) (by positivity))
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (l1Norm_nonneg ξ), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at hrt

/-- The heat operator $\partial_{x_1} - \Delta_{\mathbb{T}^n}$ on $\mathbb{T}^{n+1}$ ($n \ge 1$)
has global hypoellipticity index $1$. -/
theorem indGH_heat_eq_one {n : ℕ} (hn : 1 ≤ n) :
    indGH (heatSymbol n) (hasIntrinsicOrder_heatSymbol hn).exists_order 2 = 1 := by
  have hle : indGH (heatSymbol n) (hasIntrinsicOrder_heatSymbol hn).exists_order 2 ≤ 1 := by
    simpa [ENNReal.ofReal_one] using indGH_le_of_isGH zero_le_one (isGH_one_heat hn)
  have hge : 1 ≤ indGH (heatSymbol n) (hasIntrinsicOrder_heatSymbol hn).exists_order 2 := by
    rw [← ENNReal.ofReal_one]
    refine le_indGH_of_infinite_upper_bound zero_lt_one (hasIntrinsicOrder_heatSymbol hn)
      ⟨1, zero_lt_one, ?_⟩
    let f : ℕ → Fin (n + 1) → ℤ := fun k ↦ Pi.single 0 ((k + 1 : ℕ) : ℤ)
    have hinj : Function.Injective f := fun a b h ↦ by
      have h0 := congrFun h 0
      simp only [f, Pi.single_eq_same] at h0
      have hnat : a + 1 = b + 1 := by exact_mod_cast h0
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    have hne : f k ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      simp only [f, Pi.single_eq_same, Pi.zero_apply] at h0
      omega
    have hl1 : l1Norm (f k) = ((k + 1 : ℕ) : ℝ) := by
      rw [l1Norm_def, Finset.sum_eq_single 0]
      · simp only [f, Pi.single_eq_same, Int.cast_natCast]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      · intro j _ hj; simp [f, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hnorm : ‖heatSymbol n (f k)‖ = ((k + 1 : ℕ) : ℝ) := by
      have hsq : ‖heatSymbol n (f k)‖ ^ 2 = (((k + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [norm_sq_heatSymbol]
        have h0 : f k 0 = ((k + 1 : ℕ) : ℤ) := by simp [f]
        have hs : ∑ j : Fin n, (f k j.succ : ℝ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [f]
        rw [h0, hs]; simp
      have hrt := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    refine ⟨hne, ?_⟩
    rw [hnorm, hl1, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, one_mul]
  exact le_antisymm hle hge

private lemma summable_norm_sq_torusFourierCoeff_of_continuous {N : ℕ} {g : (Fin N → ℝ) → ℂ}
    (hg : Continuous g) (hper : TorusElliptic.IsTwoPiPeriodic g) :
    Summable fun ξ : Fin N → ℤ ↦ ‖TorusElliptic.torusFourierCoeff g ξ‖ ^ 2 := by
  have hmem : MemLp g 2 (volume.restrict (TorusElliptic.torusBox N)) := by
    have hfin : volume.restrict (TorusElliptic.torusBox N) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ, TorusElliptic.volume_torusBox]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (TorusElliptic.torusBox N)) := ⟨hfin⟩
    exact MemLp.of_bound hg.aestronglyMeasurable ‖TorusElliptic.toCTorus g hg hper‖
      (Filter.Eventually.of_forall fun x ↦ TorusElliptic.norm_apply_le_norm_toCTorus g hg hper x)
  have hsum := TorusElliptic.summable_norm_sq_torusFourierCoeff (hmem.toLp g)
  refine hsum.congr fun ξ ↦ ?_
  rw [TorusElliptic.torusFourierCoeff_congr_ae hmem.coeFn_toLp]

private lemma one_add_sum_pow_le {N : ℕ} (k : ℕ) (a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (1 + ∑ j : Fin N, a j) ^ k ≤ ((N + 1 : ℕ) : ℝ) ^ k * (1 + ∑ j : Fin N, a j ^ k) := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    let M : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩ a)
    have h1M : 1 ≤ M := le_max_left _ _
    have hsum_le : 1 + ∑ j : Fin N, a j ≤ ((N + 1 : ℕ) : ℝ) * M := by
      have h1 : ∑ j : Fin N, a j ≤ ∑ _j : Fin N, M := Finset.sum_le_sum fun j _ ↦
        (Finset.le_sup' a (Finset.mem_univ j)).trans (le_max_right _ _)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      push_cast; linarith
    have hMpow : M ^ k ≤ 1 + ∑ j : Fin N, a j ^ k := by
      rcases le_total (Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩ a) 1 with hle | hge
      · rw [show M = 1 from max_eq_left hle, one_pow]
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ pow_nonneg (ha j) k]
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩ a
        have hMeq : M = a j₀ := (max_eq_right hge).trans hj₀
        rw [hMeq]
        have hsingle : a j₀ ^ k ≤ ∑ j : Fin N, a j ^ k :=
          Finset.single_le_sum (fun j _ ↦ pow_nonneg (ha j) k) (Finset.mem_univ j₀)
        linarith
    have hnn : 0 ≤ 1 + ∑ j : Fin N, a j := by
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ ha j]
    calc
      (1 + ∑ j : Fin N, a j) ^ k ≤ (((N + 1 : ℕ) : ℝ) * M) ^ k := pow_le_pow_left₀ hnn hsum_le k
      _ = ((N + 1 : ℕ) : ℝ) ^ k * M ^ k := mul_pow _ _ _
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ k * (1 + ∑ j : Fin N, a j ^ k) :=
        mul_le_mul_of_nonneg_left hMpow (by positivity)

/-- Every $2\pi$-periodic $C^k$ function on $\mathbb{R}^N$ defines a distribution in
$H^k(\mathbb{T}^N)$. -/
theorem memSobolev_of_contDiff_isTwoPiPeriodic {N k : ℕ} {f : (Fin N → ℝ) → ℂ}
    (hf : ContDiff ℝ k f) (hper : TorusElliptic.IsTwoPiPeriodic f) {v : TorusDist N}
    (hv : ∀ ξ : Fin N → ℤ, v.fourierCoeff ξ = TorusElliptic.torusFourierCoeff f ξ) :
    MemSobolev (k : ℝ) v := by
  rw [memSobolev_iff]
  have hsum0 : Summable fun ξ : Fin N → ℤ ↦ ‖TorusElliptic.torusFourierCoeff f ξ‖ ^ 2 :=
    summable_norm_sq_torusFourierCoeff_of_continuous hf.continuous hper
  have hsumj : ∀ j : Fin N,
      Summable fun ξ : Fin N → ℤ ↦ ((ξ j : ℝ) ^ 2) ^ k *
        ‖TorusElliptic.torusFourierCoeff f ξ‖ ^ 2 := fun j ↦ by
    let α : Fin N → ℕ := Pi.single j k
    have hαord : TorusElliptic.multiOrder α = k := TorusElliptic.multiOrder_single j k
    have hDcont : Continuous (TorusElliptic.multiPartialOp α f) :=
      (TorusElliptic.contDiff_multiPartialOp α (by rw [hαord, add_zero]) hf).continuous
    have hsumD := summable_norm_sq_torusFourierCoeff_of_continuous hDcont (hper.multiPartialOp α)
    refine hsumD.congr fun ξ ↦ ?_
    have hibp := TorusElliptic.integral_multiPartialOp_mul_torusChar α (by rwa [hαord]) hper ξ
    have hcoeff : TorusElliptic.torusFourierCoeff (TorusElliptic.multiPartialOp α f) ξ =
        ((ξ j : ℝ) ^ k : ℂ) * TorusElliptic.torusFourierCoeff f ξ := by
      rw [TorusElliptic.torusFourierCoeff_def, TorusElliptic.torusFourierCoeff_def, hibp,
        TorusElliptic.multiPow_single]
      push_cast; ring
    rw [hcoeff, norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul,
      mul_comm k 2, pow_mul, sq_abs]
  have hsum_all : Summable fun ξ : Fin N → ℤ ↦ ((N + 1 : ℕ) : ℝ) ^ k *
      (1 + ∑ j : Fin N, ((ξ j : ℝ) ^ 2) ^ k) * ‖TorusElliptic.torusFourierCoeff f ξ‖ ^ 2 := by
    have h1 : Summable fun ξ : Fin N → ℤ ↦
        (1 + ∑ j : Fin N, ((ξ j : ℝ) ^ 2) ^ k) * ‖TorusElliptic.torusFourierCoeff f ξ‖ ^ 2 := by
      refine (hsum0.add (summable_sum fun j (_ : j ∈ Finset.univ) ↦ hsumj j)).congr fun ξ ↦ ?_
      rw [add_mul, one_mul, Finset.sum_mul]
    simpa [mul_assoc] using h1.mul_left (((N + 1 : ℕ) : ℝ) ^ k)
  refine hsum_all.of_nonneg_of_le
    (fun ξ ↦ mul_nonneg (Real.rpow_nonneg (one_add_l2NormSq_pos ξ).le _) (sq_nonneg _)) fun ξ ↦ ?_
  rw [hv ξ, Real.rpow_natCast]
  have hle := one_add_sum_pow_le k (fun j : Fin N ↦ (ξ j : ℝ) ^ 2) fun j ↦ sq_nonneg _
  rw [← l2NormSq_def] at hle
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Sobolev embedding consequence for GH-$r$ operators: if $p(D)$ is GH-$r$ and
$p(D) u = f \in C^k(\mathbb{T}^n)$ with $k' + n / 2 < k + m - r$, then $u$ is represented by a
$2\pi$-periodic $C^{k'}$ function. -/
theorem contDiff_evalTorus_of_isGH_contDiff {n k k' : ℕ} {p : (Fin n → ℤ) → ℂ}
    {hp : ∃ m', IsSymbolOfOrder p m'} {m r : ℝ} (hgh : IsGH p hp m r)
    (hk' : (k' : ℝ) + (n : ℝ) / 2 < (k : ℝ) + m - r)
    {f : (Fin n → ℝ) → ℂ} (hf : ContDiff ℝ k f) (hper : TorusElliptic.IsTwoPiPeriodic f)
    {u : TorusDist n}
    (heq : ∀ ξ : Fin n → ℤ,
      (fourierMultiplier p hp u).fourierCoeff ξ = TorusElliptic.torusFourierCoeff f ξ) :
    ∃ hu : MemSobolev ((k : ℝ) + m - r) u,
      ContDiff ℝ k' (TorusElliptic.evalTorus (ofMemSobolev u hu)) ∧
      TorusElliptic.IsTwoPiPeriodic (TorusElliptic.evalTorus (ofMemSobolev u hu)) := by
  have hfsob : MemSobolev (k : ℝ) (fourierMultiplier p hp u) :=
    memSobolev_of_contDiff_isTwoPiPeriodic hf hper heq
  have hu : MemSobolev ((k : ℝ) + m - r) u := (isGH_iff p hp m r).1 hgh (k : ℝ) u hfsob
  exact ⟨hu, TorusElliptic.contDiff_evalTorus_of_lt hk' (ofMemSobolev u hu),
    TorusElliptic.isTwoPiPeriodic_evalTorus (ofMemSobolev u hu)⟩

/-- $C^k \to C^{k'}$ regularity for the heat operator $\partial_{x_1} - \Delta_{\mathbb{T}^n}$ on
$\mathbb{T}^{n+1}$ ($n \ge 1$): if $k > (n + 1)/2 - 1$ and
$\partial_{x_1} u - \Delta_{\mathbb{T}^n} u = f \in C^k(\mathbb{T}^{n+1})$, then
$u \in C^{k'}(\mathbb{T}^{n+1})$ where $k' = k - (n + 1)/2$ when $n$ is odd and
$k' = k - n/2$ when $n$ is even. -/
theorem contDiff_evalTorus_heatOp {n k : ℕ} (hn : 1 ≤ n)
    (hk : ((n + 1 : ℕ) : ℝ) / 2 - 1 < (k : ℝ))
    {f : (Fin (n + 1) → ℝ) → ℂ} (hf : ContDiff ℝ k f) (hper : TorusElliptic.IsTwoPiPeriodic f)
    {u : TorusDist (n + 1)}
    (heq : ∀ ξ : Fin (n + 1) → ℤ,
      (heatOp n u).fourierCoeff ξ = TorusElliptic.torusFourierCoeff f ξ) :
    let k' : ℕ := if Odd n then k - (n + 1) / 2 else k - n / 2
    ∃ hu : MemSobolev ((k : ℝ) + 1) u,
      ContDiff ℝ k' (TorusElliptic.evalTorus (ofMemSobolev u hu)) ∧
      TorusElliptic.IsTwoPiPeriodic (TorusElliptic.evalTorus (ofMemSobolev u hu)) := by
  intro k'
  let hord := (hasIntrinsicOrder_heatSymbol hn).exists_order
  have heq' : ∀ ξ : Fin (n + 1) → ℤ,
      (fourierMultiplier (heatSymbol n) hord u).fourierCoeff ξ =
        TorusElliptic.torusFourierCoeff f ξ := fun ξ ↦ by
    rw [fourierCoeff_fourierMultiplier, ← fourierCoeff_heatOp, heq ξ]
  have hfsob := memSobolev_of_contDiff_isTwoPiPeriodic hf hper heq'
  have hu : MemSobolev ((k : ℝ) + 1) u := by
    have h := (isGH_iff _ _ _ _).1 (isGH_one_heat hn) (k : ℝ) u hfsob
    rwa [show (k : ℝ) + 2 - 1 = (k : ℝ) + 1 by ring] at h
  have hk'_lt : (k' : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 < (k : ℝ) + 1 := by
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hnotodd : ¬ Odd n := by rw [ht]; exact Nat.not_odd_iff_even.2 ⟨t, rfl⟩
      have hk'_eq : k' = k - t := by
        dsimp only [k']
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hnotodd, ht]
        congr 1; omega
      have hkt : t ≤ k := by
        have hlt : (t : ℝ) < (k : ℝ) + 1 := by rw [ht] at hk; push_cast at hk; linarith
        have hnat : t < k + 1 := by exact_mod_cast hlt
        omega
      rw [hk'_eq, Nat.cast_sub hkt, ht]; push_cast; linarith
    · have hodd : Odd n := ⟨t, ht⟩
      have hk'_eq : k' = k - (t + 1) := by
        dsimp only [k']
        rw [ite_eq_left_iff.2 fun h ↦ absurd hodd h, ht]
        congr 1; omega
      have hkt : t + 1 ≤ k := by
        have hlt : (t : ℝ) < (k : ℝ) := by rw [ht] at hk; push_cast at hk; linarith
        have hnat : t < k := by exact_mod_cast hlt
        omega
      rw [hk'_eq, Nat.cast_sub hkt, ht]; push_cast; linarith
  exact ⟨hu, TorusElliptic.contDiff_evalTorus_of_lt hk'_lt (ofMemSobolev u hu),
    TorusElliptic.isTwoPiPeriodic_evalTorus (ofMemSobolev u hu)⟩

/-! ### 5. The Rational-Speed Wave Operator -/

/-- The wave operator $\partial_{x_1}^2 - \eta^2 \Delta_{\mathbb{T}^n}$ on $\mathbb{T}^{n+1}$
($n \ge 1$, $\eta \neq 0$) has intrinsic order $2$. -/
theorem hasIntrinsicOrder_waveSymbol {n : ℕ} (_hn : 1 ≤ n) {η : ℝ} (_hη : η ≠ 0) :
    HasIntrinsicOrder (waveSymbol n η) 2 := by
  refine hasIntrinsicOrder_of_isSymbolOfOrder_and_lower ?_ ?_
  · rw [isSymbolOfOrder_iff]
    refine ⟨max 1 (η ^ 2), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ ↦ ?_⟩
    rw [div_self two_ne_zero, Real.rpow_one, waveSymbol_apply]
    have h1 : ‖-((ξ 0 : ℂ) ^ 2) + (η : ℂ) ^ 2 * ∑ j : Fin n, (ξ j.succ : ℂ) ^ 2‖ ≤
        (ξ 0 : ℝ) ^ 2 + η ^ 2 * ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 := by
      calc
        ‖-((ξ 0 : ℂ) ^ 2) + (η : ℂ) ^ 2 * ∑ j : Fin n, (ξ j.succ : ℂ) ^ 2‖
            ≤ ‖-((ξ 0 : ℂ) ^ 2)‖ + ‖(η : ℂ) ^ 2 * ∑ j : Fin n, (ξ j.succ : ℂ) ^ 2‖ :=
              norm_add_le _ _
        _ = (ξ 0 : ℝ) ^ 2 + η ^ 2 * ‖∑ j : Fin n, (ξ j.succ : ℂ) ^ 2‖ := by
              simp [norm_neg, norm_pow, sq_abs]
        _ ≤ (ξ 0 : ℝ) ^ 2 + η ^ 2 * ∑ j : Fin n, ‖(ξ j.succ : ℂ) ^ 2‖ := by
              gcongr; exact norm_sum_le _ _
        _ = (ξ 0 : ℝ) ^ 2 + η ^ 2 * ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 := by
              congr 2; exact Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]
    have hsplit : l2NormSq ξ = (ξ 0 : ℝ) ^ 2 + ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 := by
      rw [l2NormSq_def, Fin.sum_univ_succ]
    have hnonneg : 0 ≤ ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hM1 : 1 ≤ max 1 (η ^ 2) := le_max_left _ _
    have hM2 : η ^ 2 ≤ max 1 (η ^ 2) := le_max_right _ _
    calc
      ‖-((ξ 0 : ℂ) ^ 2) + (η : ℂ) ^ 2 * ∑ j : Fin n, (ξ j.succ : ℂ) ^ 2‖
          ≤ (ξ 0 : ℝ) ^ 2 + η ^ 2 * ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 := h1
      _ ≤ max 1 (η ^ 2) * (ξ 0 : ℝ) ^ 2 +
            max 1 (η ^ 2) * ∑ j : Fin n, (ξ j.succ : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (ξ 0 : ℝ)]
      _ = max 1 (η ^ 2) * l2NormSq ξ := by rw [hsplit]; ring
      _ ≤ max 1 (η ^ 2) * (1 + l2NormSq ξ) := by
            nlinarith [lt_of_lt_of_le zero_lt_one hM1]
  · intro m' hm'
    refine not_isSymbolOfOrder_of_seq_growth hm' (fun k ↦ Pi.single (0 : Fin (n + 1)) (k : ℤ))
      (fun k _ ↦ by simp [l2NormSq_def, Pi.single_apply])
      (fun k _ ↦ by
        rw [waveSymbol_apply]
        have hs : ∑ j : Fin n,
            ((Pi.single (0 : Fin (n + 1)) (k : ℤ) : Fin (n + 1) → ℤ) j.succ : ℂ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp
        rw [hs, mul_zero, add_zero, Pi.single_eq_same, norm_neg, norm_pow, Real.rpow_two]
        simp)

private lemma infinite_zeros_waveSymbol_rat {n a b : ℕ} (hn : 1 ≤ n) (ha : 0 < a) (hb : 0 < b) :
    {ξ : Fin (n + 1) → ℤ | waveSymbol n ((a : ℝ) / (b : ℝ)) ξ = 0}.Infinite := by
  let j₀ : Fin n := ⟨0, hn⟩
  let f : ℕ → Fin (n + 1) → ℤ := fun k ↦
    Pi.single (0 : Fin (n + 1)) ((a * k : ℕ) : ℤ) + Pi.single j₀.succ ((b * k : ℕ) : ℤ)
  have hinj : Function.Injective f := fun k₁ k₂ h ↦ by
    have h0 := congrFun h 0
    simp only [f, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.succ_ne_zero j₀).symm, add_zero] at h0
    exact Nat.eq_of_mul_eq_mul_left ha (by exact_mod_cast h0)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  rw [Set.mem_ofPred_eq, waveSymbol_apply]
  have h0 : f k 0 = ((a * k : ℕ) : ℤ) := by simp [f]
  have hsum : ∑ j : Fin n, (f k j.succ : ℂ) ^ 2 = (((b * k : ℕ) : ℂ)) ^ 2 := by
    rw [Finset.sum_eq_single j₀]
    · simp [f]
    · intro j _ hj
      have hne : j.succ ≠ j₀.succ := fun h ↦ hj (Fin.succ_injective _ h)
      simp [f, Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  rw [h0, hsum]
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  push_cast
  field_simp [hb0]
  ring

/-- The rational-speed wave operator $\partial_{x_1}^2 - (a/b)^2 \Delta_{\mathbb{T}^n}$ on
$\mathbb{T}^{n+1}$ ($n \ge 1$, $a, b > 0$) fails to be GH-$r$ for every $r \ge 0$. -/
theorem not_isGH_wave_rat {n a b : ℕ} (hn : 1 ≤ n) (ha : 0 < a) (hb : 0 < b) (r : ℝ)
    (hr : 0 ≤ r) :
    ¬ IsGH (waveSymbol n ((a : ℝ) / (b : ℝ)))
      (hasIntrinsicOrder_waveSymbol hn (div_ne_zero (Nat.cast_ne_zero.2 ha.ne')
        (Nat.cast_ne_zero.2 hb.ne'))).exists_order 2 r := by
  intro hgh
  have hfin := ((isGH_iff_finite_zeros_and_lower_bound hr
    (hasIntrinsicOrder_waveSymbol hn (div_ne_zero (Nat.cast_ne_zero.2 ha.ne')
      (Nat.cast_ne_zero.2 hb.ne')))).1 hgh).1
  exact infinite_zeros_waveSymbol_rat hn ha hb hfin

/-- The rational-speed wave operator $\partial_{x_1}^2 - (a/b)^2 \Delta_{\mathbb{T}^n}$ on
$\mathbb{T}^{n+1}$ ($n \ge 1$, $a, b > 0$) has infinite global hypoellipticity index. -/
theorem indGH_wave_rat_eq_top {n a b : ℕ} (hn : 1 ≤ n) (ha : 0 < a) (hb : 0 < b) :
    indGH (waveSymbol n ((a : ℝ) / (b : ℝ)))
      (hasIntrinsicOrder_waveSymbol hn (div_ne_zero (Nat.cast_ne_zero.2 ha.ne')
        (Nat.cast_ne_zero.2 hb.ne'))).exists_order 2 = ⊤ := by
  rw [indGH_eq_top_iff]
  exact fun r hr ↦ not_isGH_wave_rat hn ha hb r hr

/-! ### 6. Greenfield–Wallach Criterion and Equivalence with Classical GH -/

/-- Greenfield–Wallach characterization of classical global hypoellipticity for a Fourier
multiplier $p(D)$ on $\mathbb{T}^n$. -/
theorem isGloballyHypoelliptic_fourierMultiplier_iff {n : ℕ} {p : (Fin n → ℤ) → ℂ}
    (hp : ∃ m : ℝ, IsSymbolOfOrder p m) :
    TorusDistribution.IsGloballyHypoelliptic (fourierMultiplier p hp) ↔
      {ξ : Fin n → ℤ | p ξ = 0}.Finite ∧
        ∃ K > (0 : ℝ), ∃ L > (0 : ℝ), ∀ ξ : Fin n → ℤ, ξ ≠ 0 → p ξ ≠ 0 →
          K * (l1Norm ξ) ^ (-L) ≤ ‖p ξ‖ := by
  rw [TorusDistribution.isGloballyHypoelliptic_iff_sumAbs_lower_bound
    (fourierMultiplier p hp) p (fourierCoeff_fourierMultiplier p hp)]
  simp_rw [← l1Norm_def]
  constructor
  · rintro ⟨C, hC, M, R, hR, hMpos, hbd⟩
    have hfin : {ξ : Fin n → ℤ | p ξ = 0}.Finite := by
      refine (finite_l1Norm_le R).subset fun ξ hξ ↦ ?_
      by_contra hgt
      have hgt' : R < l1Norm ξ := lt_of_not_ge hgt
      have h1 := hbd ξ hgt'.le
      rw [Set.mem_ofPred_eq] at hξ
      rw [hξ, norm_zero] at h1
      have hpos : 0 < C * (l1Norm ξ) ^ (-(M : ℝ)) :=
        mul_pos hC (Real.rpow_pos_of_pos (lt_trans hR hgt') _)
      linarith
    obtain ⟨K, hK, hKbd⟩ := exists_lower_bound_of_eventually_lower_bound
      ⟨C, hC, R, fun ξ _ _ hge ↦ hbd ξ hge⟩
    exact ⟨hfin, K, hK, (M : ℝ), by exact_mod_cast hMpos, hKbd⟩
  · rintro ⟨hfin, K, hK, L, hL, hbd⟩
    classical
    let M : ℕ := max 1 (Int.toNat ⌈L⌉)
    have hMpos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    have hLM : L ≤ (M : ℝ) := by
      have h1 : L ≤ (⌈L⌉ : ℝ) := Int.le_ceil L
      have h2 : (0 : ℤ) ≤ ⌈L⌉ := by exact_mod_cast (hL.le.trans h1)
      have h3 : (Int.toNat ⌈L⌉ : ℝ) = (⌈L⌉ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h2
      have h4 : (Int.toNat ⌈L⌉ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith
    let R : ℝ := 1 + ∑ ξ ∈ hfin.toFinset, l1Norm ξ
    have hR : 0 < R := by
      dsimp only [R]
      linarith [Finset.sum_nonneg fun ξ (_ : ξ ∈ hfin.toFinset) ↦ l1Norm_nonneg ξ]
    refine ⟨K, hK, M, R, hR, hMpos, fun ξ hge ↦ ?_⟩
    have h1 : 1 ≤ l1Norm ξ := by
      linarith [Finset.sum_nonneg fun η (_ : η ∈ hfin.toFinset) ↦ l1Norm_nonneg η]
    have hξne : ξ ≠ 0 := fun h0 ↦ by rw [h0, l1Norm_zero] at h1; linarith
    have hpξ : p ξ ≠ 0 := fun hp0 ↦ by
      have hle : l1Norm ξ ≤ ∑ η ∈ hfin.toFinset, l1Norm η :=
        Finset.single_le_sum (fun η _ ↦ l1Norm_nonneg η) (hfin.mem_toFinset.2 hp0)
      linarith
    have hpow : (l1Norm ξ) ^ (-(M : ℝ)) ≤ (l1Norm ξ) ^ (-L) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    exact (mul_le_mul_of_nonneg_left hpow hK.le).trans (hbd ξ hξne hpξ)

/-- Equivalence between classical global hypoellipticity, GH-$r$ for some $r \ge 0$, and
finiteness of $\mathrm{ind}_{GH}(p(D))$. -/
theorem isGloballyHypoelliptic_tfae {n : ℕ} {p : (Fin n → ℤ) → ℂ} {m : ℝ}
    (hp : HasIntrinsicOrder p m) :
    List.TFAE
      [TorusDistribution.IsGloballyHypoelliptic (fourierMultiplier p hp.exists_order),
        ∃ r : ℝ, 0 ≤ r ∧ IsGH p hp.exists_order m r,
        indGH p hp.exists_order m < ⊤] := by
  tfae_have 1 → 2 := by
    intro hgh
    rw [isGloballyHypoelliptic_fourierMultiplier_iff hp.exists_order] at hgh
    obtain ⟨hfin, K, hK, L, _, hbd⟩ := hgh
    let r : ℝ := max 0 (m + L)
    refine ⟨r, le_max_left _ _, ?_⟩
    rw [isGH_iff_finite_zeros_and_lower_bound (le_max_left _ _) hp]
    refine ⟨hfin, K, hK, fun ξ hξ hpξ ↦ ?_⟩
    have hpow : (l1Norm ξ) ^ (m - r) ≤ (l1Norm ξ) ^ (-L) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_l1Norm_of_ne_zero hξ)
        (by linarith [le_max_right 0 (m + L)])
    exact (mul_le_mul_of_nonneg_left hpow hK.le).trans (hbd ξ hξ hpξ)
  tfae_have 2 → 3 := by
    rintro ⟨r, hr, hgh⟩
    exact lt_of_le_of_lt (indGH_le_of_isGH hr hgh) ENNReal.ofReal_lt_top
  tfae_have 3 → 2 := by
    intro hlt
    by_contra hnone
    push Not at hnone
    exact hlt.ne ((indGH_eq_top_iff p hp.exists_order m).2 hnone)
  tfae_have 2 → 1 := by
    rintro ⟨r, hr, hgh⟩
    rw [isGH_iff_finite_zeros_and_lower_bound hr hp] at hgh
    obtain ⟨hfin, K, hK, hbd⟩ := hgh
    rw [isGloballyHypoelliptic_fourierMultiplier_iff hp.exists_order]
    let L : ℝ := max 1 (r - m)
    refine ⟨hfin, K, hK, L, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ hξ hpξ ↦ ?_⟩
    have hpow : (l1Norm ξ) ^ (-L) ≤ (l1Norm ξ) ^ (m - r) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_l1Norm_of_ne_zero hξ)
        (by linarith [le_max_right 1 (r - m)])
    exact (mul_le_mul_of_nonneg_left hpow hK.le).trans (hbd ξ hξ hpξ)
  tfae_finish

/-! ### 7. Reduction to a Single Sobolev Order via Bessel Potentials -/

/-- Global hypoellipticity with loss of $r$ derivatives holds if and only if the Sobolev
regularity implication holds for a single fixed Sobolev order $k \in \mathbb{R}$. -/
theorem isGH_iff_exists_sobolev_order {n : ℕ} {p : (Fin n → ℤ) → ℂ}
    (hp : ∃ m', IsSymbolOfOrder p m') (m r : ℝ) :
    IsGH p hp m r ↔
      ∃ k : ℝ, ∀ u : TorusDist n,
        MemSobolev k (fourierMultiplier p hp u) → MemSobolev (k + m - r) u := by
  constructor
  · intro hgh
    exact ⟨0, (isGH_iff p hp m r).1 hgh 0⟩
  · rintro ⟨k, hk⟩
    rw [isGH_iff]
    intro k' u hu
    let s : ℝ := k - k'
    have h1 : MemSobolev (k' + s) (besselPotential s (fourierMultiplier p hp u)) :=
      (memSobolev_besselPotential_iff k' s (fourierMultiplier p hp u)).2 hu
    rw [show k' + s = k by dsimp only [s]; ring, ← besselPotential_comm_fourierMultiplier] at h1
    have h2 : MemSobolev (k + m - r) (besselPotential s u) := hk (besselPotential s u) h1
    rw [show k + m - r = (k' + m - r) + s by dsimp only [s]; ring] at h2
    exact (memSobolev_besselPotential_iff (k' + m - r) s u).1 h2

/-- Characterization of $\mathrm{ind}_{GH}(p(D))$ as the infimum over $s \ge 0$ admitting a
single Sobolev order $k \in \mathbb{R}$ with $p(D) u \in H^k \implies u \in H^{k + m - s}$. -/
theorem indGH_eq_sInf_single_sobolev_order {n : ℕ} {p : (Fin n → ℤ) → ℂ}
    (hp : ∃ m', IsSymbolOfOrder p m') (m : ℝ) :
    indGH p hp m = sInf { t : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ t = ENNReal.ofReal s ∧
      ∃ k : ℝ, ∀ u : TorusDist n,
        MemSobolev k (fourierMultiplier p hp u) → MemSobolev (k + m - s) u } := by
  rw [indGH_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, isGH_iff_exists_sobolev_order]

end Papers.arxiv_2503_17466

end
