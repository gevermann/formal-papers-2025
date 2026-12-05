module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Rik
   Versendaal, "A limit theorem for the total progeny distribution of multi-type branching
   processes", arXiv:2503.22518, https://arxiv.org/abs/2503.22518v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22518.Tilting
public import Papers.arxiv_2503_22518.UpperBound

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Compactness.Compact

/-!
# Asymptotic Lower Bound for Multi-Type Total Progeny (`arXiv:2503.22518`)

Formalizes the Section 3.3 asymptotic lower bound of Hoogendijk, Kryven, and Versendaal
(`arXiv:2503.22518`), proving
$$\liminf_{N \to \infty} \frac{1}{|\mathbf{n}_N|} \log \mathbb{P}(\mathbf{T} = \mathbf{n}_N)
  \ge -\Gamma(\boldsymbol{\rho})$$
first under `GlobalMGFSupportTwo μ` via Petrov's lattice local central limit theorem and convex
duality (`rateFunction_eq_tiltingMinimizer`), and then under the paper's literal local-ball
moment condition `OffspringAssumption μ` via finite truncations `μ^(M)` (`M ≥ 2`) and compact
sublevel-set extraction.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_22518.rateFunction_eq_tiltingMinimizer`: convex duality identity
  `Γ(ρ) = ∑ j, τ_j ρ_j - ∑ k, ρ_k log E[exp(τ · X_k)]` under `GlobalMGFSupportTwo`.
- `Papers.arxiv_2503_22518.le_liminf_inv_totalSize_mul_log_totalProgenyProb_of_globalMGF`:
  asymptotic lower bound under `GlobalMGFSupportTwo μ` and `∀ i, 0 < ρ.weights i`.
- `Papers.arxiv_2503_22518.le_liminf_inv_totalSize_mul_log_totalProgenyProb`:
  asymptotic lower bound under literal `OffspringAssumption μ` and `∀ i, 0 < ρ.weights i`.

## Source correspondence

`mixing_in_multitype_bps.tex` (`\label{sec:proof}`, Section 3.3):
- `\label{sec:proof}` (lines 460–555): `rateFunction_eq_tiltingMinimizer`,
  `le_liminf_inv_totalSize_mul_log_totalProgenyProb_of_globalMGF`.
- `\label{thm:main_theorem}` (lines 178–187, 324–555):
  `le_liminf_inv_totalSize_mul_log_totalProgenyProb` (valid under `OffspringAssumption μ` and
  `∀ i, 0 < ρ.weights i` via finite-truncation approximation).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2503_22518

private lemma stdSimplex_sum_weights {m : ℕ} (p : StdSimplex ℝ (Fin m)) :
    ∑ i : Fin m, p.weights i = 1 :=
  (Finsupp.sum_fintype p.weights (fun _ x ↦ x) (fun _ ↦ rfl)).symm.trans p.total

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma hasSum_ofReal_one_lb {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hsum : HasSum f 1) : HasSum (fun x ↦ ENNReal.ofReal (f x)) 1 := by
  refine ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp ?_)
  convert hsum using 1
  · ext x; exact Real.coe_toNNReal (f x) (hf x)
  · rfl

/-! ### 1. Local limit theorem, convex duality, and global-MGF lower bound -/

section GlobalMGFLowerBound

private lemma neg_sum_log_tiltingPhi_eq {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (ρ : StdSimplex ℝ (Fin m)) (lam : Fin m → ℝ) :
    -(∑ j : Fin m, Real.log (tiltingPhi μ ρ j (lam j))) =
      (∑ j : Fin m, lam j * ρ.weights j) -
        ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam) := by
  have hinner : ∀ j : Fin m, Real.log (tiltingPhi μ ρ j (lam j)) =
      (∑ k : Fin m, ρ.weights k * Real.log (marginalMGF (μ k j) (lam j))) -
        lam j * ρ.weights j := fun j ↦ by
    rw [tiltingPhi_def, Real.log_prod fun k _ ↦
      (Real.rpow_pos_of_pos (marginalMGF_mul_exp_shift_pos hμ k j _ (lam j)) _).ne']
    calc ∑ k : Fin m, Real.log ((marginalMGF (μ k j) (lam j) *
            Real.exp ((if k = j then (-1 : ℝ) else 0) * lam j)) ^ (ρ.weights k))
        = ∑ k : Fin m, (ρ.weights k * Real.log (marginalMGF (μ k j) (lam j)) -
            (if k = j then lam j * ρ.weights j else 0)) := Finset.sum_congr rfl fun k _ ↦ by
          have hM : 0 < marginalMGF (μ k j) (lam j) := by
            simpa using marginalMGF_mul_exp_shift_pos hμ k j 0 (lam j)
          rw [Real.log_rpow (marginalMGF_mul_exp_shift_pos hμ k j _ (lam j)),
            Real.log_mul hM.ne' (Real.exp_ne_zero _), Real.log_exp]
          by_cases hkj : k = j <;> simp [hkj]; ring
      _ = _ := by simp [Finset.sum_sub_distrib]
  simp_rw [hinner, Finset.sum_sub_distrib]
  rw [show (∑ j : Fin m, ∑ k : Fin m, ρ.weights k * Real.log (marginalMGF (μ k j) (lam j))) =
      ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam) by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, hμ.offspringMGF_eq_prod k lam, Real.log_prod]
    exact fun j _ ↦ by simpa using (marginalMGF_mul_exp_shift_pos hμ k j 0 (lam j)).ne', neg_sub]

/-- **Convex duality equality.** Under `GlobalMGFSupportTwo μ`, at the coordinate-wise
minimizer `τ j = tiltingMinimizer hμ ρ hρ_pos j`, the rate function `Γ(ρ)` equals
`∑ j, τ j * ρ.weights j - ∑ k, ρ.weights k * log (offspringMGF μ k τ)`. -/
theorem rateFunction_eq_tiltingMinimizer {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : GlobalMGFSupportTwo μ) (ρ : StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k) :
    rateFunction μ ρ = (∑ j : Fin m, tiltingMinimizer hμ ρ hρ_pos j * ρ.weights j) -
        ∑ k : Fin m, ρ.weights k *
          Real.log (offspringMGF μ k (fun j ↦ tiltingMinimizer hμ ρ hρ_pos j)) := by
  let tau : Fin m → ℝ := fun j ↦ tiltingMinimizer hμ ρ hρ_pos j
  rw [hμ.rateFunction_eq_sSup_range ρ]
  have hle_tau : ∀ lam : Fin m → ℝ, (∑ j : Fin m, lam j * ρ.weights j) -
        ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam) ≤
        (∑ j : Fin m, tau j * ρ.weights j) -
          ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k tau) := fun lam ↦ by
    rw [← neg_sum_log_tiltingPhi_eq hμ ρ lam, ← neg_sum_log_tiltingPhi_eq hμ ρ tau, neg_le_neg_iff]
    exact Finset.sum_le_sum fun j _ ↦
      Real.log_le_log (tiltingPhi_pos hμ ρ j (tau j)) (tiltingMinimizer_le hμ ρ hρ_pos j (lam j))
  exact le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨lam, rfl⟩; exact hle_tau lam))
    (le_csSup ⟨_, by rintro _ ⟨lam, rfl⟩; exact hle_tau lam⟩ ⟨tau, rfl⟩)

private lemma sequenceAssumption_coord_abs_le {m : ℕ} {nSeq : ℕ → (Fin m → ℕ)}
    {ρ : StdSimplex ℝ (Fin m)} (hSeq : SequenceAssumption nSeq ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (k : Fin m),
      |(nSeq N k : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights k| ≤
        C * Real.sqrt (totalSize (nSeq N) : ℝ) :=
  ⟨hSeq.2.choose, hSeq.2.choose_spec.1, fun N k ↦ (PiLp.norm_apply_le
    ((WithLp.equiv 2 (Fin m → ℝ)).symm
      (fun j ↦ (nSeq N j : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights j)) k).trans
    (hSeq.2.choose_spec.2 N)⟩

private lemma tendsto_sub_one_div_totalSize_real {m : ℕ} {nSeq : ℕ → (Fin m → ℕ)}
    {ρ : StdSimplex ℝ (Fin m)} (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k)
    (hSeq : SequenceAssumption nSeq ρ) (k : Fin m) :
    Tendsto (fun N : ℕ ↦ ((nSeq N k - 1 : ℕ) : ℝ) / (totalSize (nSeq N) : ℝ))
      atTop (𝓝 (ρ.weights k)) := by
  obtain ⟨C, _, hcoord⟩ := sequenceAssumption_coord_abs_le hSeq
  have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt (totalSize (nSeq N) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hSeq.1)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_one_le_of_sequenceAssumption hρ_pos hSeq)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hsqrt_top.eventually_gt_atTop ((C + 1) / ε + 1))
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := hN₁ N (le_of_max_le_left hN); have h2 := hN₂ N (le_of_max_le_right hN)
  have hnonneg : 0 ≤ (C + 1) / ε := by positivity
  have hr_pos : 0 < Real.sqrt (totalSize (nSeq N) : ℝ) := by linarith
  have hS_pos : 0 < (totalSize (nSeq N) : ℝ) := by
    by_contra hle; push Not at hle; rw [Real.sqrt_eq_zero_of_nonpos hle] at hr_pos; linarith
  have hr_sq := Real.sq_sqrt hS_pos.le
  rw [Real.dist_eq, show ((nSeq N k - 1 : ℕ) : ℝ) = (nSeq N k : ℝ) - 1 by
      simpa using Nat.cast_sub (h1 k),
    show ((nSeq N k : ℝ) - 1) / (totalSize (nSeq N) : ℝ) - ρ.weights k =
      ((nSeq N k : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights k - 1) /
        (totalSize (nSeq N) : ℝ) by field_simp [hS_pos.ne']; ring,
    abs_div, abs_of_pos hS_pos, div_lt_iff₀ hS_pos]
  have habs1 := abs_sub ((nSeq N k : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights k) 1
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (totalSize (nSeq N) : ℝ) := by linarith
  have h2' : C + 1 < ε * Real.sqrt (totalSize (nSeq N) : ℝ) := (div_lt_iff₀' hε).mp (by linarith)
  have := hcoord N k; rw [abs_one] at habs1; nlinarith

private lemma tendsto_sub_one_div_sub_one_sum {m : ℕ}
    {nSeq : ℕ → (Fin m → ℕ)} {ρ : StdSimplex ℝ (Fin m)}
    (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k) (hSeq : SequenceAssumption nSeq ρ) :
    Tendsto (fun N : ℕ ↦ ∑ k : Fin m, (nSeq N k - 1)) atTop atTop ∧ ∀ k : Fin m,
        Tendsto (fun N : ℕ ↦ ((nSeq N k - 1 : ℕ) : ℝ) / ((∑ j : Fin m, (nSeq N j - 1) : ℕ) : ℝ))
          atTop (𝓝 (ρ.weights k)) := by
  have hev1 := eventually_one_le_of_sequenceAssumption hρ_pos hSeq
  have hS_top : Tendsto (fun N : ℕ ↦ (totalSize (nSeq N) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hSeq.1
  have hnat_eq : ∀ N : ℕ, (∀ k : Fin m, 1 ≤ nSeq N k) →
      (∑ k : Fin m, (nSeq N k - 1)) + m = totalSize (nSeq N) := fun N hN ↦ by
    calc (∑ k : Fin m, (nSeq N k - 1)) + m = (∑ k : Fin m, (nSeq N k - 1)) + ∑ _k : Fin m, 1 := by
          simp
      _ = ∑ k : Fin m, (nSeq N k - 1 + 1) := by rw [← Finset.sum_add_distrib]
      _ = totalSize (nSeq N) := by
          rw [totalSize_def]; exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hN k)
  have hsum_eq : ∀ᶠ N : ℕ in atTop,
      ((∑ k : Fin m, (nSeq N k - 1) : ℕ) : ℝ) = (totalSize (nSeq N) : ℝ) - (m : ℝ) := by
    filter_upwards [hev1] with N hN; linarith [show ((∑ k : Fin m, (nSeq N k - 1) : ℕ) : ℝ) +
      (m : ℝ) = (totalSize (nSeq N) : ℝ) from by exact_mod_cast hnat_eq N hN]
  refine ⟨tendsto_atTop_atTop.mpr fun b ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev1
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hSeq.1.eventually_ge_atTop (b + m))
    exact ⟨max N₁ N₂, fun N hN ↦ by
      have := hnat_eq N (hN₁ N (le_of_max_le_left hN))
      have := hN₂ N (le_of_max_le_right hN); omega⟩
  · have h_inv : Tendsto
        (fun N : ℕ ↦ ((totalSize (nSeq N) : ℝ) - (m : ℝ)) / (totalSize (nSeq N) : ℝ))
        atTop (𝓝 1) := by
      have hsub : Tendsto (fun N : ℕ ↦ 1 - (m : ℝ) / (totalSize (nSeq N) : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds (x := (m : ℝ)).div_atTop hS_top)
      refine hsub.congr' ?_; filter_upwards [hS_top.eventually_ge_atTop 1] with N hSN
      field_simp [(by linarith : (totalSize (nSeq N) : ℝ) ≠ 0)]
    have h1 := h_inv.inv₀ one_ne_zero; rw [inv_one] at h1
    have hprod := (tendsto_sub_one_div_totalSize_real hρ_pos hSeq k).mul
      (h1.congr' (hsum_eq.mono fun N hN ↦ by rw [inv_div, ← hN]))
    rw [mul_one] at hprod; refine hprod.congr' ?_
    filter_upwards [hsum_eq, hS_top.eventually_ge_atTop (m + 1)] with N hN hSN
    have hS_ne : (totalSize (nSeq N) : ℝ) ≠ 0 := by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hsum_ne : ((∑ j : Fin m, (nSeq N j - 1) : ℕ) : ℝ) ≠ 0 := by linarith
    field_simp [hS_ne, hsum_ne]

private lemma tendsto_finset_sum' {m : ℕ} (f : Fin m → ℕ → ℝ) (g : Fin m → ℝ)
    (hf : ∀ k, Tendsto (f k) atTop (𝓝 (g k))) :
    Tendsto (fun N ↦ ∑ k : Fin m, f k N) atTop (𝓝 (∑ k : Fin m, g k)) :=
  Finset.induction_on (Finset.univ : Finset (Fin m)) (by simp) fun a s ha ih ↦ by
    simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private lemma tendsto_inv_mul_log_div_sqrt_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) :
    Tendsto (fun N : ℕ ↦ (1 / S N) * Real.log (a / Real.sqrt (b * S N))) atTop (𝓝 0) := by
  have hsub : Tendsto
      (fun N : ℕ ↦ (Real.log a - Real.log b / 2) / S N - (1 / 2 : ℝ) * (Real.log (S N) / S N))
      atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using ((tendsto_const_nhds (x := Real.log a - Real.log b / 2)).div_atTop
      hS).sub ((hlog_div.comp hS).const_mul (1 / 2 : ℝ))
  refine hsub.congr' ?_; filter_upwards [hS.eventually_ge_atTop 1] with N hSN
  have hS_pos : 0 < S N := by linarith
  rw [Real.log_div ha.ne' (Real.sqrt_pos.mpr (mul_pos hb hS_pos)).ne',
    Real.log_sqrt (mul_pos hb hS_pos).le, Real.log_mul hb.ne' hS_pos.ne']; ring

private lemma tilted_weightedIntConvPMF_lower_bound {m : ℕ} [NeZero m]
    {μ : Fin m → Fin m → PMF ℕ} (hμ : GlobalMGFSupportTwo μ)
    (ρ : StdSimplex ℝ (Fin m)) (hρ_pos : ∀ k : Fin m, 0 < ρ.weights k)
    (σ : Equiv.Perm (Fin m)) {nSeq : ℕ → (Fin m → ℕ)} (hSeq : SequenceAssumption nSeq ρ)
    (j : Fin m) : ∃ (δ C_V : ℝ), 0 < δ ∧ 0 < C_V ∧ ∀ᶠ N : ℕ in atTop,
        δ / Real.sqrt (C_V * (totalSize (nSeq N) : ℝ)) ≤ (ProbabilityTheory.weightedIntConvPMF
            (fun k ↦ tiltedShiftedPMF hμ k j (tiltingMinimizer hμ ρ hρ_pos j))
            (fun k ↦ tiltedPerturbationPMF hμ σ k j (tiltingMinimizer hμ ρ hρ_pos j))
            (fun k ↦ nSeq N k - 1) 0).toReal := by
  let tau_j := tiltingMinimizer hμ ρ hρ_pos j
  let μhat : Fin m → PMF ℤ := fun k ↦ tiltedShiftedPMF hμ k j tau_j
  let νhat : Fin m → PMF ℤ := fun k ↦ tiltedPerturbationPMF hμ σ k j tau_j
  let dSeq : ℕ → Fin m → ℕ := fun N k ↦ nSeq N k - 1
  obtain ⟨hd_top, hd_lim⟩ := tendsto_sub_one_div_sub_one_sum hρ_pos hSeq
  have hclt := ProbabilityTheory.tendsto_sqrt_var_mul_weightedIntConvPMF_zero_sub_gaussian
    μhat νhat (fun k ↦ hasFiniteThirdMomentPMF_tiltedShiftedPMF hμ k j tau_j)
    (fun k ↦ hasConsecutiveAtomsPMF_tiltedShiftedPMF hμ k j tau_j)
    (fun k ↦ hasFiniteThirdMomentPMF_tiltedPerturbationPMF hμ σ k j tau_j)
    dSeq ρ.weights hd_top ρ.weights_nonneg (stdSimplex_sum_weights ρ) hd_lim
  let M : ℕ → ℝ := fun N ↦ ∑ k : Fin m, ((dSeq N k : ℝ) * pmfIntMean (μhat k) + pmfIntMean (νhat k))
  let V : ℕ → ℝ := fun N ↦ ∑ k : Fin m, ((dSeq N k : ℝ) * pmfIntVar (μhat k) + pmfIntVar (νhat k))
  let S : ℕ → ℝ := fun N ↦ (totalSize (nSeq N) : ℝ)
  have hS_top : Tendsto S atTop atTop := tendsto_natCast_atTop_atTop.comp hSeq.1
  obtain ⟨C, _, hcoord⟩ := sequenceAssumption_coord_abs_le hSeq
  have hmean0 := sum_weights_mul_pmfIntMean_tiltedShiftedPMF_eq_zero hμ ρ hρ_pos j
  let C_M : ℝ := (∑ k : Fin m, (C + 1) * |pmfIntMean (μhat k)|) + ∑ k : Fin m, |pmfIntMean (νhat k)|
  have hM_bound : ∀ᶠ N : ℕ in atTop, |M N| ≤ C_M * Real.sqrt (S N) := by
    filter_upwards [eventually_one_le_of_sequenceAssumption hρ_pos hSeq,
      hS_top.eventually_ge_atTop 1] with N h1 hSN
    have hr_ge1 : 1 ≤ Real.sqrt (S N) := Real.one_le_sqrt.mpr hSN
    have h0 : (∑ k : Fin m, (S N * ρ.weights k) * pmfIntMean (μhat k)) = 0 := by
      have hmul : (∑ k : Fin m, (S N * ρ.weights k) * pmfIntMean (μhat k)) =
          S N * (∑ k : Fin m, ρ.weights k * pmfIntMean (μhat k)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp only [μhat, tau_j] at hmul; rw [hmul, hmean0, mul_zero]
    have hM_rew : M N = (∑ k : Fin m, ((dSeq N k : ℝ) - S N * ρ.weights k) * pmfIntMean (μhat k)) +
        ∑ k : Fin m, pmfIntMean (νhat k) := by
      dsimp only [M]; rw [Finset.sum_add_distrib, ← sub_zero (∑ k : Fin m, _ * pmfIntMean (μhat k)),
        ← h0, ← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs1 : (∑ k : Fin m, |((dSeq N k : ℝ) - S N * ρ.weights k) * pmfIntMean (μhat k)|) ≤
        (∑ k : Fin m, (C + 1) * |pmfIntMean (μhat k)|) * Real.sqrt (S N) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul, mul_right_comm]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have habs1 := abs_sub ((nSeq N k : ℝ) - S N * ρ.weights k) 1
      rw [show (dSeq N k : ℝ) = (nSeq N k : ℝ) - 1 by simpa using Nat.cast_sub (h1 k),
        show ((nSeq N k : ℝ) - 1) - S N * ρ.weights k =
          (nSeq N k : ℝ) - S N * ρ.weights k - 1 by ring]; rw [abs_one] at habs1
      have := hcoord N k; nlinarith
    have hs2 : (∑ k : Fin m, |pmfIntMean (νhat k)|) ≤
        (∑ k : Fin m, |pmfIntMean (νhat k)|) * Real.sqrt (S N) :=
      le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hr_ge1
    have htri := (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs
      (fun k : Fin m ↦ ((dSeq N k : ℝ) - S N * ρ.weights k) * pmfIntMean (μhat k)) Finset.univ)
      (Finset.abs_sum_le_sum_abs (fun k : Fin m ↦ pmfIntMean (νhat k)) Finset.univ))
    rw [hM_rew]; dsimp only [C_M]; linarith
  let v_lim : ℝ := ∑ k : Fin m, ρ.weights k * pmfIntVar (μhat k)
  have hv_lim_pos := sum_weights_mul_pmfIntVar_tiltedShiftedPMF_pos hμ ρ hρ_pos j
  have hV_ratio : Tendsto (fun N : ℕ ↦ V N / S N) atTop (𝓝 v_lim) := by
    have hsum : Tendsto (fun N : ℕ ↦ ∑ k : Fin m,
        (((nSeq N k - 1 : ℕ) : ℝ) / S N * pmfIntVar (μhat k) + pmfIntVar (νhat k) / S N))
        atTop (𝓝 v_lim) := by simpa [v_lim] using tendsto_finset_sum' _ _ fun k ↦
      ((tendsto_sub_one_div_totalSize_real hρ_pos hSeq k).mul_const
        (pmfIntVar (μhat k))).add (tendsto_const_nhds.div_atTop hS_top)
    refine hsum.congr' ?_; filter_upwards [hS_top.eventually_ge_atTop 1] with N hSN
    dsimp only [V, dSeq]; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [(by linarith : S N ≠ 0)]
  let c_V : ℝ := v_lim / 2; let C_V : ℝ := 2 * v_lim; have hc_V_pos : 0 < c_V := half_pos hv_lim_pos
  let δ : ℝ := (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-(C_M ^ 2 / (2 * c_V)))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, C_V, hδ_pos, by positivity, ?_⟩
  filter_upwards [hM_bound, hV_ratio.eventually (lt_mem_nhds (half_lt_self hv_lim_pos)),
    hV_ratio.eventually (gt_mem_nhds (lt_two_mul_self hv_lim_pos)),
    hclt.eventually (gt_mem_nhds hδ_pos), hS_top.eventually_ge_atTop 1] with N hMN hl hh hcltN hSN
  have hS_pos : 0 < S N := by linarith
  have hV_lo : c_V * S N ≤ V N := (le_div_iff₀ hS_pos).mp hl.le
  have hV_hi : V N ≤ C_V * S N := (div_le_iff₀ hS_pos).mp hh.le
  have hVN_pos : 0 < V N := lt_of_lt_of_le (mul_pos hc_V_pos hS_pos) hV_lo
  have hM2 : M N ^ 2 ≤ C_M ^ 2 * S N := (pow_le_pow_left₀ (abs_nonneg _) hMN 2).trans_eq'
    (by rw [sq_abs]) |>.trans_eq (by rw [mul_pow, Real.sq_sqrt hS_pos.le])
  have hquad : M N ^ 2 / (2 * V N) ≤ C_M ^ 2 / (2 * c_V) :=
    (div_le_div₀ (by positivity) hM2 (by positivity) (mul_le_mul_of_nonneg_left hV_lo zero_le_two)
      ).trans_eq (by field_simp [hS_pos.ne', hc_V_pos.ne'])
  have hgauss_ge : 2 * δ ≤ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(M N ^ 2) / (2 * V N)) := by
    have hexp_le : Real.exp (-(C_M ^ 2 / (2 * c_V))) ≤ Real.exp (-(M N ^ 2) / (2 * V N)) :=
      Real.exp_le_exp.mpr
        (by linarith [show -(M N ^ 2) / (2 * V N) = -(M N ^ 2 / (2 * V N)) by ring])
    have hpref_pos : 0 < (1 : ℝ) / Real.sqrt (2 * Real.pi) := by positivity
    have htwo_eq : 2 * δ = ((1 : ℝ) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(C_M ^ 2 / (2 * c_V))) := by
      dsimp only [δ]; ring
    rw [htwo_eq]
    exact mul_le_mul_of_nonneg_left hexp_le hpref_pos.le
  have hsqrt_prod : δ ≤ Real.sqrt (V N) *
      (ProbabilityTheory.weightedIntConvPMF μhat νhat (dSeq N) 0).toReal := by
    have := (abs_lt.mp hcltN).1; dsimp only [M, V] at hgauss_ge this; linarith
  exact (div_le_div_of_nonneg_left hδ_pos.le (Real.sqrt_pos.mpr hVN_pos)
    (Real.sqrt_le_sqrt hV_hi)).trans ((div_le_iff₀' (Real.sqrt_pos.mpr hVN_pos)).mpr hsqrt_prod)

/-- **Asymptotic lower bound under global exponential moments and support `{0, 1, 2}`.**
For any discrete-time multi-type Galton–Watson branching process with `m ≥ 1` types satisfying
`GlobalMGFSupportTwo μ`, any initial type distribution `p ∈ Δ_m`, any strictly positive target
direction `ρ ∈ Δ_m`, and any sequence `(nSeq N)` satisfying `SequenceAssumption nSeq ρ`,
$$\liminf_{N \to \infty} \frac{1}{|\mathbf{n}_N|} \log \mathbb{P}(\mathbf{T} = \mathbf{n}_N)
  \ge -\Gamma(\boldsymbol{\rho}).$$ -/
theorem le_liminf_inv_totalSize_mul_log_totalProgenyProb_of_globalMGF {m : ℕ} [NeZero m]
    (μ : Fin m → Fin m → PMF ℕ) (hμ : GlobalMGFSupportTwo μ)
    (p : StdSimplex ℝ (Fin m)) (ρ : StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ i : Fin m, 0 < ρ.weights i) (nSeq : ℕ → (Fin m → ℕ))
    (hSeq : SequenceAssumption nSeq ρ) : -rateFunction μ ρ ≤ Filter.liminf
      (fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)))
      Filter.atTop := by
  obtain ⟨i₀, hpi₀_pos⟩ : ∃ i₀ : Fin m, 0 < p.weights i₀ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hall i, stdSimplex_sum_weights p]
  let σ : Equiv.Perm (Fin m) := Equiv.swap 0 i₀; have hσ0 : σ 0 = i₀ := Equiv.swap_apply_left 0 i₀
  let tau : Fin m → ℝ := fun j ↦ tiltingMinimizer hμ ρ hρ_pos j
  let M_fac : Fin m → Fin m → ℝ := fun k j ↦
    marginalMGF (μ k j) (tau j) * Real.exp ((if k = j then (-1 : ℝ) else 0) * tau j)
  have hM_fac_pos : ∀ k j, 0 < M_fac k j := fun k j ↦ marginalMGF_mul_exp_shift_pos hμ k j _ (tau j)
  let S : ℕ → ℝ := fun N ↦ (totalSize (nSeq N) : ℝ)
  have hS_top : Tendsto S atTop atTop := tendsto_natCast_atTop_atTop.comp hSeq.1
  choose δ C_V hδ_pos hC_V_pos hclt_ev using
    fun j ↦ tilted_weightedIntConvPMF_lower_bound hμ ρ hρ_pos σ hSeq j
  let C_path : ℝ := ∏ s : Fin (m - 1), marginalMean (μ (pathCurr σ s) (pathNext σ s))
  let C_pert : ℝ := ∏ j : Fin m, ∏ k : Fin m, intMGF (perturbationMarginalPMF μ hμ σ k j) (tau j)
  let C_all : ℝ := p.weights i₀ * C_path * C_pert
  have hC_path_pos : 0 < C_path :=
    Finset.prod_pos fun _ _ ↦ marginalMean_pos_of_globalMGF hμ _ _
  have hC_pert_pos : 0 < C_pert := Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦
    intMGF_perturbationMarginalPMF_pos hμ σ k j (tau j)
  have hC_all_pos : 0 < C_all := mul_pos (mul_pos hpi₀_pos hC_path_pos) hC_pert_pos
  let b_N : ℕ → ℝ := fun N ↦ (1 / S N) * Real.log (C_all / S N) +
    ∑ j : Fin m, (1 / S N) * Real.log (δ j / Real.sqrt (C_V j * S N))
  have hb_lim : Tendsto b_N atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 / S N) * Real.log (C_all / S N)) atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hsub : Tendsto (fun N : ℕ ↦ Real.log C_all / S N - Real.log (S N) / S N)
          atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := Real.log C_all)).div_atTop hS_top).sub
          (hlog_div.comp hS_top)
      refine hsub.congr' ?_; filter_upwards [hS_top.eventually_ge_atTop 1] with N hSN
      rw [Real.log_div hC_all_pos.ne' (by linarith : 0 < S N).ne']; ring
    simpa [b_N] using h1.add (by simpa using tendsto_finset_sum' _ _ fun j ↦
      tendsto_inv_mul_log_div_sqrt_zero (hδ_pos j) (hC_V_pos j) hS_top)
  let a_N : ℕ → ℝ := fun N ↦
    ∑ j : Fin m, ∑ k : Fin m, (((nSeq N k - 1 : ℕ) : ℝ) / S N) * Real.log (M_fac k j)
  have ha_lim : Tendsto a_N atTop (𝓝 (-rateFunction μ ρ)) := by
    have htarget : (∑ j : Fin m, ∑ k : Fin m, ρ.weights k * Real.log (M_fac k j)) =
        -rateFunction μ ρ := by
      rw [rateFunction_eq_tiltingMinimizer hμ ρ hρ_pos, ← neg_sum_log_tiltingPhi_eq hμ ρ tau,
        neg_neg]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tiltingPhi_def, Real.log_prod fun k _ ↦ (Real.rpow_pos_of_pos (hM_fac_pos k j) _).ne']
      exact Finset.sum_congr rfl fun k _ ↦ (Real.log_rpow (hM_fac_pos k j) (ρ.weights k)).symm
    rw [← htarget]; exact tendsto_finset_sum' _ _ fun j ↦
      tendsto_finset_sum' _ _ fun k ↦ (tendsto_sub_one_div_totalSize_real hρ_pos hSeq k).mul_const _
  have hpoint_ev : ∀ᶠ N : ℕ in atTop,
      a_N N + b_N N ≤ (1 / S N) * Real.log (totalProgenyProb μ p (nSeq N)) ∧
        (1 / S N) * Real.log (totalProgenyProb μ p (nSeq N)) ≤ 0 := by
    filter_upwards [eventually_one_le_of_sequenceAssumption hρ_pos hSeq,
      eventually_all.mpr hclt_ev, hS_top.eventually_ge_atTop 1] with N h1 hcltN hSN
    have hS_pos : 0 < S N := by linarith
    have harb := arborescent_path_lower_bound μ hμ p σ (nSeq N) h1; rw [hσ0] at harb
    let W_tilt : Fin m → ℝ := fun j ↦ (ProbabilityTheory.weightedIntConvPMF
      (fun k ↦ tiltedShiftedPMF hμ k j (tau j))
      (fun k ↦ tiltedPerturbationPMF hμ σ k j (tau j)) (fun k ↦ nSeq N k - 1) 0).toReal
    let P_M : ℝ := ∏ j : Fin m, ∏ k : Fin m, M_fac k j ^ (nSeq N k - 1)
    let P_δ : ℝ := ∏ j : Fin m, δ j / Real.sqrt (C_V j * S N)
    let L : ℝ := (C_all / S N) * (P_M * P_δ); have hP_M_pos : 0 < P_M :=
      Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦ pow_pos (hM_fac_pos k j) _
    have hP_δ_pos : 0 < P_δ := Finset.prod_pos fun j _ ↦
      div_pos (hδ_pos j) (Real.sqrt_pos.mpr (mul_pos (hC_V_pos j) hS_pos))
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have hL_le : L ≤ totalProgenyProb μ p (nSeq N) := by
      have hfirst_ge := div_le_div_of_nonneg_left hpi₀_pos.le
        (by have := h1 (pathLast σ); positivity : 0 < (nSeq N (pathLast σ) : ℝ))
        (show (nSeq N (pathLast σ) : ℝ) ≤ S N by
          dsimp only [S]; exact_mod_cast le_totalSize (nSeq N) (pathLast σ))
      have hclt_prod_ge : P_δ ≤ ∏ j : Fin m, W_tilt j :=
        prod_le_prod_nonneg _ _ _ (fun j _ ↦ div_nonneg (hδ_pos j).le (Real.sqrt_nonneg _))
          fun j _ ↦ hcltN j
      simp_rw [fun j ↦ weightedIntConvPMF_tilted_zero μ hμ σ j (fun k ↦ nSeq N k - 1) (tau j),
        Finset.prod_mul_distrib] at harb
      calc L = (p.weights i₀ / S N) * C_path * (P_M * C_pert * P_δ) := by
            dsimp only [L, C_all]; ring
        _ ≤ (p.weights i₀ / (nSeq N (pathLast σ) : ℝ)) * C_path *
              (P_M * C_pert * ∏ j : Fin m, W_tilt j) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfirst_ge hC_path_pos.le)
              (mul_le_mul_of_nonneg_left hclt_prod_ge (mul_nonneg hP_M_pos.le hC_pert_pos.le))
              (mul_nonneg (mul_nonneg hP_M_pos.le hC_pert_pos.le) hP_δ_pos.le)
              (mul_nonneg (div_nonneg hpi₀_pos.le (Nat.cast_nonneg _)) hC_path_pos.le)
        _ ≤ totalProgenyProb μ p (nSeq N) := harb
    have hlogL : (1 / S N) * Real.log L = a_N N + b_N N := by
      dsimp only [L, P_M, P_δ]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hP_M_pos.ne' hP_δ_pos.ne',
        Real.log_prod fun j _ ↦ (Finset.prod_pos fun k _ ↦ pow_pos (hM_fac_pos k j) _).ne',
        Real.log_prod fun j _ ↦
          (div_pos (hδ_pos j) (Real.sqrt_pos.mpr (mul_pos (hC_V_pos j) hS_pos))).ne']
      simp_rw [show ∀ j : Fin m, Real.log (∏ k : Fin m, M_fac k j ^ (nSeq N k - 1)) =
        ∑ k : Fin m, ((nSeq N k - 1 : ℕ) : ℝ) * Real.log (M_fac k j) from fun j ↦ by
        rw [Real.log_prod fun k _ ↦ (pow_pos (hM_fac_pos k j) _).ne']
        exact Finset.sum_congr rfl fun k _ ↦ Real.log_pow _ _]
      dsimp only [a_N, b_N]; rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← mul_assoc, one_div_mul_eq_div]; abel
    exact ⟨hlogL ▸ mul_le_mul_of_nonneg_left
        (Real.log_le_log hL_pos hL_le) (div_nonneg zero_le_one hS_pos.le),
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hS_pos.le)
        (Real.log_nonpos (lt_of_lt_of_le hL_pos hL_le).le (totalProgenyProb_le_one μ p (nSeq N)))⟩
  have hab : Tendsto (fun N : ℕ ↦ a_N N + b_N N) atTop (𝓝 (-rateFunction μ ρ)) := by
    simpa using ha_lim.add hb_lim
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hliminf : -rateFunction μ ρ - ε ≤ Filter.liminf
      (fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)))
      Filter.atTop :=
    Filter.le_liminf_of_le
      (Filter.isCoboundedUnder_ge_of_eventually_le (l := Filter.atTop)
        (hpoint_ev.mono fun _ h ↦ h.2))
      (by
        filter_upwards [hab.eventually (lt_mem_nhds (sub_lt_self (-rateFunction μ ρ) hε)),
          hpoint_ev] with N h1 h2
        have h2a := h2.1
        dsimp only [S] at h1 h2a
        linarith)
  linarith

end GlobalMGFLowerBound

/-! ### 2. Finite truncation and asymptotic lower bound under `OffspringAssumption` -/

section LocalBallLowerBound

private def truncNorm (ν : PMF ℕ) (M : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (M + 1), (ν l).toReal

private lemma truncNorm_le_one (ν : PMF ℕ) (M : ℕ) : truncNorm ν M ≤ 1 := by
  have hsum : Summable fun l : ℕ ↦ (ν l).toReal :=
    ENNReal.summable_toReal (by simp [ν.tsum_coe])
  have htsum : (∑' l : ℕ, (ν l).toReal) = 1 := by
    have h := ENNReal.tsum_toReal_eq (fun l ↦ ν.apply_ne_top l)
    rw [ν.tsum_coe, ENNReal.toReal_one] at h
    exact h.symm
  exact (hsum.sum_le_tsum (Finset.range (M + 1)) fun _ _ ↦ ENNReal.toReal_nonneg).trans_eq htsum

private lemma truncNorm_pos {ν : PMF ℕ} (h0 : 0 < (ν 0).toReal) (M : ℕ) :
    0 < truncNorm ν M :=
  h0.trans_le (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
    (Finset.mem_range.mpr (Nat.zero_lt_succ M)))

private def truncPMF (ν : PMF ℕ) (h0 : 0 < (ν 0).toReal) (M : ℕ) : PMF ℕ :=
  ⟨fun l ↦ ENNReal.ofReal (if l ≤ M then (ν l).toReal / truncNorm ν M else 0), by
    have hZ := truncNorm_pos h0 M
    refine hasSum_ofReal_one_lb (fun l ↦ by split_ifs <;> positivity) ?_
    have hsum : HasSum (fun l : ℕ ↦ if l ≤ M then (ν l).toReal / truncNorm ν M else 0)
        (∑ l ∈ Finset.range (M + 1),
          if l ≤ M then (ν l).toReal / truncNorm ν M else 0) :=
      hasSum_sum_of_ne_finset_zero fun l hl ↦ by
        rw [Finset.mem_range, not_lt] at hl
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
    have heq : (∑ l ∈ Finset.range (M + 1),
          if l ≤ M then (ν l).toReal / truncNorm ν M else 0) = 1 := by
      have hin : ∀ l ∈ Finset.range (M + 1),
          (if l ≤ M then (ν l).toReal / truncNorm ν M else 0) = (ν l).toReal / truncNorm ν M :=
        fun l hl ↦
          ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) h)
      rw [Finset.sum_congr rfl hin, ← Finset.sum_div]
      exact div_self hZ.ne'
    rwa [heq] at hsum⟩

private lemma truncPMF_apply_toReal (ν : PMF ℕ) (h0 : 0 < (ν 0).toReal) (M l : ℕ) :
    (truncPMF ν h0 M l).toReal = if l ≤ M then (ν l).toReal / truncNorm ν M else 0 := by
  have hZ := truncNorm_pos h0 M
  exact ENNReal.toReal_ofReal (by split_ifs <;> positivity)

private def truncOffspringPMF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (h0 : ∀ k j : Fin m, 0 < (μ k j 0).toReal) (M : ℕ) : Fin m → Fin m → PMF ℕ :=
  fun k j ↦ truncPMF (μ k j) (h0 k j) M

private lemma globalMGFSupportTwo_truncOffspringPMF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (hpos2 : ∀ (k j : Fin m) (l : ℕ), l ≤ 2 → 0 < (μ k j l).toReal) (M : ℕ) :
    GlobalMGFSupportTwo (truncOffspringPMF μ (fun k j ↦ hpos2 k j 0 (by decide)) (M + 2)) := by
  refine ⟨fun lam k j ↦ ?_, fun k j l hl ↦ ?_⟩
  · refine summable_of_ne_finset_zero (s := Finset.range (M + 3)) fun l hl ↦ ?_
    rw [Finset.mem_range, not_lt] at hl
    rw [truncOffspringPMF, truncPMF_apply_toReal,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_mul]
  · rw [truncOffspringPMF, truncPMF_apply_toReal,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    exact div_pos (hpos2 k j l hl) (truncNorm_pos (hpos2 k j 0 (by decide)) (M + 2))

private def NonnegCoeff {m : ℕ} (P : MvPowerSeries (Fin m) ℝ) : Prop :=
  ∀ α : Fin m →₀ ℕ, 0 ≤ MvPowerSeries.coeff α P

private def CoeffLe {m : ℕ} (P Q : MvPowerSeries (Fin m) ℝ) : Prop :=
  ∀ α : Fin m →₀ ℕ, MvPowerSeries.coeff α P ≤ MvPowerSeries.coeff α Q

private lemma nonnegCoeff_mul {m : ℕ} {P Q : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) (hQ : NonnegCoeff Q) : NonnegCoeff (P * Q) := fun α ↦ by
  rw [MvPowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun uv _ ↦ mul_nonneg (hP uv.1) (hQ uv.2)

private lemma nonnegCoeff_one {m : ℕ} : NonnegCoeff (1 : MvPowerSeries (Fin m) ℝ) := by
  classical
  intro α; rw [MvPowerSeries.coeff_one]; split_ifs <;> norm_num

private lemma nonnegCoeff_prod {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPowerSeries (Fin m) ℝ) (hP : ∀ i ∈ s, NonnegCoeff (P i)) :
    NonnegCoeff (∏ i ∈ s, P i) :=
  Finset.prod_induction P NonnegCoeff (fun _ _ ↦ nonnegCoeff_mul) nonnegCoeff_one hP

private lemma nonnegCoeff_pow {m : ℕ} {P : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) (r : ℕ) : NonnegCoeff (P ^ r) := by
  induction r with
  | zero => exact nonnegCoeff_one
  | succ r ih => rw [pow_succ]; exact nonnegCoeff_mul ih hP

private lemma nonnegCoeff_pderiv {m : ℕ} {P : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) (j : Fin m) : NonnegCoeff (MvPowerSeries.pderiv j P) := fun α ↦ by
  rw [MvPowerSeries.coeff_pderiv]; exact mul_nonneg (hP _) (by positivity)

private lemma coeffLe_add {m : ℕ} {P₁ P₂ Q₁ Q₂ : MvPowerSeries (Fin m) ℝ}
    (h1 : CoeffLe P₁ Q₁) (h2 : CoeffLe P₂ Q₂) : CoeffLe (P₁ + P₂) (Q₁ + Q₂) := fun α ↦ by
  rw [map_add, map_add]; exact add_le_add (h1 α) (h2 α)

private lemma coeffLe_mul {m : ℕ} {P₁ P₂ Q₁ Q₂ : MvPowerSeries (Fin m) ℝ}
    (hP2 : NonnegCoeff P₂) (hQ1 : NonnegCoeff Q₁)
    (h1 : CoeffLe P₁ Q₁) (h2 : CoeffLe P₂ Q₂) : CoeffLe (P₁ * P₂) (Q₁ * Q₂) := fun α ↦ by
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun uv _ ↦ mul_le_mul (h1 uv.1) (h2 uv.2) (hP2 uv.2) (hQ1 uv.1)

private lemma coeffLe_pow {m : ℕ} {P Q : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) (hQ : NonnegCoeff Q) (hPQ : CoeffLe P Q) (r : ℕ) :
    CoeffLe (P ^ r) (Q ^ r) := by
  induction r with
  | zero => intro α; simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact coeffLe_mul hP (nonnegCoeff_pow hQ r) ih hPQ

private lemma coeffLe_pderiv {m : ℕ} {P Q : MvPowerSeries (Fin m) ℝ}
    (hPQ : CoeffLe P Q) (j : Fin m) :
    CoeffLe (MvPowerSeries.pderiv j P) (MvPowerSeries.pderiv j Q) := fun α ↦ by
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
  exact mul_le_mul_of_nonneg_right (hPQ _) (by positivity)

private lemma coeffLe_prod {m : ℕ} {ι : Type*} (s : Finset ι)
    (P Q : ι → MvPowerSeries (Fin m) ℝ)
    (hP : ∀ i ∈ s, NonnegCoeff (P i)) (hQ : ∀ i ∈ s, NonnegCoeff (Q i))
    (hPQ : ∀ i ∈ s, CoeffLe (P i) (Q i)) :
    CoeffLe (∏ i ∈ s, P i) (∏ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro α; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeffLe_mul
      (nonnegCoeff_prod s P fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
      (hQ a (Finset.mem_insert_self a s))
      (hPQ a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hQ i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hPQ i (Finset.mem_insert_of_mem hi)))

private lemma foldr_pderiv_nonneg {m : ℕ} (l : List (Fin m)) {P : MvPowerSeries (Fin m) ℝ}
    (hP : NonnegCoeff P) :
    NonnegCoeff (l.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) P) := by
  induction l with
  | nil => exact hP
  | cons i l ih => rw [List.foldr_cons]; exact nonnegCoeff_pderiv ih i

private lemma foldr_pderiv_coeffLe {m : ℕ} (l : List (Fin m)) {P Q : MvPowerSeries (Fin m) ℝ}
    (hPQ : CoeffLe P Q) :
    CoeffLe (l.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) P)
      (l.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) Q) := by
  induction l with
  | nil => exact hPQ
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons]; exact coeffLe_pderiv ih i

private lemma coeffLe_treeDerivative {m : ℕ} (parent : Fin m → Fin (m + 1))
    (f g : Fin (m + 1) → MvPowerSeries (Fin m) ℝ)
    (hf : ∀ j, NonnegCoeff (f j)) (hg : ∀ j, NonnegCoeff (g j))
    (hfg : ∀ j, CoeffLe (f j) (g j)) :
    CoeffLe (Combinatorics.treeDerivative m parent f)
      (Combinatorics.treeDerivative m parent g) := by
  rw [Combinatorics.treeDerivative_def, Combinatorics.treeDerivative_def]
  exact coeffLe_prod Finset.univ _ _ (fun j _ ↦ foldr_pderiv_nonneg _ (hf j))
    (fun j _ ↦ foldr_pderiv_nonneg _ (hg j)) (fun j _ ↦ foldr_pderiv_coeffLe _ (hfg j))

private lemma foldr_pderiv_C_mul {m : ℕ} (r : ℝ) (l : List (Fin m))
    (P : MvPowerSeries (Fin m) ℝ) :
    l.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) (MvPowerSeries.C r * P) =
      MvPowerSeries.C r * l.foldr (fun i acc ↦ MvPowerSeries.pderiv i acc) P := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, ih, Derivation.leibniz, MvPowerSeries.pderiv_C,
      smul_eq_mul, mul_zero, add_zero]

private lemma treeDerivative_C_mul {m : ℕ} (parent : Fin m → Fin (m + 1))
    (c : Fin (m + 1) → ℝ) (f : Fin (m + 1) → MvPowerSeries (Fin m) ℝ) :
    Combinatorics.treeDerivative m parent (fun j ↦ MvPowerSeries.C (c j) * f j) =
      MvPowerSeries.C (∏ j : Fin (m + 1), c j) *
        Combinatorics.treeDerivative m parent f := by
  rw [Combinatorics.treeDerivative_def, Combinatorics.treeDerivative_def]
  simp_rw [foldr_pderiv_C_mul]
  rw [Finset.prod_mul_distrib, map_prod]

private lemma coeffLe_offspringPGF_trunc {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (h0 : ∀ k j : Fin m, 0 < (μ k j 0).toReal) (M : ℕ) (i : Fin m) :
    CoeffLe (MvPowerSeries.C (∏ j : Fin m, truncNorm (μ i j) M) *
        offspringPGF (truncOffspringPMF μ h0 M) i)
      (offspringPGF μ i) := by
  intro α
  rw [MvPowerSeries.coeff_C_mul, coeff_offspringPGF, coeff_offspringPGF,
    offspringVecPMF_apply_toReal, offspringVecPMF_apply_toReal]
  have hZ : ∀ j : Fin m, 0 < truncNorm (μ i j) M := fun j ↦ truncNorm_pos (h0 i j) M
  by_cases hle : ∀ j : Fin m, α j ≤ M
  · have hprod : (∏ j : Fin m, (truncOffspringPMF μ h0 M i j (α j)).toReal) =
        (∏ j : Fin m, (μ i j (α j)).toReal) / (∏ j : Fin m, truncNorm (μ i j) M) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [truncOffspringPMF, truncPMF_apply_toReal,
        ite_eq_left_iff.mpr (fun h ↦ absurd (hle j) h)]
    have hZ_ne : (∏ j : Fin m, truncNorm (μ i j) M) ≠ 0 :=
      (Finset.prod_pos fun j _ ↦ hZ j).ne'
    rw [hprod, mul_div_cancel₀ _ hZ_ne]
  · push Not at hle
    obtain ⟨j₀, hj₀⟩ := hle
    have hzero : (∏ j : Fin m, (truncOffspringPMF μ h0 M i j (α j)).toReal) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        rw [truncOffspringPMF, truncPMF_apply_toReal,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))])
    rw [hzero, mul_zero]
    exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma totalProgenyProb_truncOffspring_mul_le {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (h0 : ∀ k j : Fin m, 0 < (μ k j 0).toReal) (M : ℕ)
    (p : StdSimplex ℝ (Fin m)) (n : Fin m → ℕ) (hn : ∀ i : Fin m, 1 ≤ n i) :
    (∏ i : Fin m, (∏ j : Fin m, truncNorm (μ i j) M) ^ (n i)) *
        totalProgenyProb (truncOffspringPMF μ h0 M) p n ≤
      totalProgenyProb μ p n := by
  let μ' := truncOffspringPMF μ h0 M
  have h0' : ∀ i j : Fin m, 0 < (μ' i j 0).toReal := fun i j ↦ by
    rw [show μ' i j = truncPMF (μ i j) (h0 i j) M from rfl, truncPMF_apply_toReal,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le M) h)]
    exact div_pos (h0 i j) (truncNorm_pos (h0 i j) M)
  let Z : Fin m → ℝ := fun i ↦ ∏ j : Fin m, truncNorm (μ i j) M
  let d : Fin (m + 1) → ℝ := Fin.cons 1 fun i ↦ Z i ^ (n i)
  let F : MvPowerSeries (Fin m) ℝ :=
    ∑ k : Fin m, MvPowerSeries.C (p.weights k) * MvPowerSeries.X k
  have hF_nn : NonnegCoeff F := fun α ↦ by
    rw [map_sum]
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
      split_ifs <;> positivity [p.weights_nonneg k]
  let f_base : Fin (m + 1) → MvPowerSeries (Fin m) ℝ :=
    Fin.cons F fun i ↦ offspringPGF μ' i ^ (n i)
  let f_scal : Fin (m + 1) → MvPowerSeries (Fin m) ℝ :=
    Fin.cons F fun i ↦ (MvPowerSeries.C (Z i) * offspringPGF μ' i) ^ (n i)
  let f_full : Fin (m + 1) → MvPowerSeries (Fin m) ℝ :=
    Fin.cons F fun i ↦ offspringPGF μ i ^ (n i)
  have hf_scal_eq : ∀ j : Fin (m + 1),
      f_scal j = MvPowerSeries.C (d j) * f_base j := by
    refine Fin.cases (by simp [f_scal, f_base, d]) fun i ↦ ?_
    simp only [f_scal, f_base, d, Fin.cons_succ, mul_pow, ← map_pow]
  have hf_scal_nn : ∀ j, NonnegCoeff (f_scal j) := by
    refine Fin.cases hF_nn fun i ↦ nonnegCoeff_pow ?_ (n i)
    intro α
    rw [MvPowerSeries.coeff_C_mul]
    exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ (truncNorm_pos (h0 i j) M).le)
      ENNReal.toReal_nonneg
  have hf_full_nn : ∀ j, NonnegCoeff (f_full j) :=
    Fin.cases hF_nn fun i ↦ nonnegCoeff_pow (fun _ ↦ ENNReal.toReal_nonneg) (n i)
  have hf_le : ∀ j, CoeffLe (f_scal j) (f_full j) := by
    refine Fin.cases (fun _ ↦ le_rfl) fun i ↦ coeffLe_pow ?_ (fun _ ↦ ENNReal.toReal_nonneg)
      (coeffLe_offspringPGF_trunc μ h0 M i) (n i)
    intro α
    rw [MvPowerSeries.coeff_C_mul]
    exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ (truncNorm_pos (h0 i j) M).le)
      ENNReal.toReal_nonneg
  have hprod_d : (∏ j : Fin (m + 1), d j) = ∏ i : Fin m, Z i ^ (n i) := by
    dsimp only [d]
    rw [Fin.prod_univ_succ]
    simp
  have hmul_lhs :
      (∏ i : Fin m, Z i ^ (n i)) * ((∏ i : Fin m, (n i : ℝ)) * totalProgenyProb μ' p n) ≤
      (∏ i : Fin m, (n i : ℝ)) * totalProgenyProb μ p n := by
    rw [mul_totalProgenyProb_eq_sum_arborescence μ' h0' p n hn,
      mul_totalProgenyProb_eq_sum_arborescence μ h0 p n hn,
      map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have htree_scal :
        (∏ i : Fin m, Z i ^ (n i)) *
            MvPowerSeries.coeff
              (Finsupp.equivFunOnFinite.symm n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1))
              (Combinatorics.treeDerivative m T.parent f_base) =
          MvPowerSeries.coeff
            (Finsupp.equivFunOnFinite.symm n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1))
            (Combinatorics.treeDerivative m T.parent f_scal) := by
      have hfn : f_scal = fun j ↦ MvPowerSeries.C (d j) * f_base j :=
        funext hf_scal_eq
      rw [hfn, treeDerivative_C_mul, hprod_d, MvPowerSeries.coeff_C_mul]
    change (∏ i : Fin m, Z i ^ (n i)) *
        MvPowerSeries.coeff
          (Finsupp.equivFunOnFinite.symm n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1))
          (Combinatorics.treeDerivative m T.parent f_base) ≤
      MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm n - Finsupp.equivFunOnFinite.symm (fun _ ↦ 1))
        (Combinatorics.treeDerivative m T.parent f_full)
    rw [htree_scal]
    exact coeffLe_treeDerivative T.parent f_scal f_full hf_scal_nn hf_full_nn hf_le _
  have hprod_n_pos : 0 < ∏ i : Fin m, (n i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (by have := hn i; omega)
  refine le_of_mul_le_mul_left ?_ hprod_n_pos
  calc (∏ i : Fin m, (n i : ℝ)) * ((∏ i : Fin m, Z i ^ (n i)) * totalProgenyProb μ' p n)
      = (∏ i : Fin m, Z i ^ (n i)) * ((∏ i : Fin m, (n i : ℝ)) * totalProgenyProb μ' p n) := by
        ring
    _ ≤ (∏ i : Fin m, (n i : ℝ)) * totalProgenyProb μ p n := hmul_lhs

private lemma isBoundedUnder_ge_inv_totalSize_mul_log {m : ℕ} [NeZero m]
    (μ : Fin m → Fin m → PMF ℕ)
    (hpos1 : ∀ (i j : Fin m) (l : ℕ), l ≤ 1 → 0 < (μ i j l).toReal)
    (p : StdSimplex ℝ (Fin m)) (ρ : StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ i : Fin m, 0 < ρ.weights i) (nSeq : ℕ → (Fin m → ℕ))
    (hSeq : SequenceAssumption nSeq ρ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N))) := by
  obtain ⟨a₀, a₁, ha₀, ha₁, hlow⟩ := totalProgenyProb_ge_exp_lower hpos1 p
  have htot_top : Tendsto (fun N : ℕ ↦ (totalSize (nSeq N) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hSeq.1
  have hinv_zero : Tendsto (fun N : ℕ ↦ 1 / (totalSize (nSeq N) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htot_top
  have hlim_low : Tendsto
      (fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log a₀ + Real.log a₁) atTop
      (𝓝 (0 * Real.log a₀ + Real.log a₁)) :=
    (hinv_zero.mul_const _).add tendsto_const_nhds
  refine ⟨Real.log a₁ - 1, Filter.eventually_map.mpr ?_⟩
  filter_upwards [eventually_one_le_of_sequenceAssumption hρ_pos hSeq,
    htot_top.eventually_gt_atTop 0,
    hlim_low.eventually
      (eventually_gt_nhds (by linarith : Real.log a₁ - 1 < 0 * Real.log a₀ + Real.log a₁))] with
    N hnN htot hlim
  have hlog := Real.log_le_log (mul_pos ha₀ (pow_pos ha₁ _)) (hlow (nSeq N) hnN)
  rw [Real.log_mul ha₀.ne' (pow_pos ha₁ _).ne', Real.log_pow] at hlog
  have hmul : (1 / (totalSize (nSeq N) : ℝ)) * Real.log a₀ + Real.log a₁ ≤
      (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)) := by
    calc (1 / (totalSize (nSeq N) : ℝ)) * Real.log a₀ + Real.log a₁
        = (1 / (totalSize (nSeq N) : ℝ)) *
            (Real.log a₀ + (totalSize (nSeq N) : ℝ) * Real.log a₁) := by
          field_simp [htot.ne']
      _ ≤ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

private def unnormSum {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (L : ℕ)
    (k j : Fin m) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range L, (μ k j l).toReal * Real.exp (t * (l : ℝ))

private def unnormObj {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (ρ : StdSimplex ℝ (Fin m))
    (L : ℕ) (lam : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, lam j * ρ.weights j) -
    ∑ k : Fin m, ρ.weights k * ∑ j : Fin m, Real.log (unnormSum μ L k j (lam j))

private lemma unnormSum_pos {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (h0 : ∀ k j : Fin m, 0 < (μ k j 0).toReal) {L : ℕ} (hL : 0 < L)
    (k j : Fin m) (t : ℝ) : 0 < unnormSum μ L k j t := by
  have hmem : 0 ∈ Finset.range L := Finset.mem_range.mpr hL
  have hle : (μ k j 0).toReal * Real.exp (t * (0 : ℕ)) ≤ unnormSum μ L k j t := by
    dsimp only [unnormSum]
    exact Finset.single_le_sum
      (f := fun l : ℕ ↦ (μ k j l).toReal * Real.exp (t * (l : ℝ)))
      (fun l _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)) hmem
  have hpos : 0 < (μ k j 0).toReal * Real.exp (t * (0 : ℕ)) := by simp [h0 k j]
  exact hpos.trans_le hle

private lemma unnormSum_mono {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (k j : Fin m) (t : ℝ) :
    unnormSum μ L₁ k j t ≤ unnormSum μ L₂ k j t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL)
    fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)

private lemma unnormObj_antitone {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (h0 : ∀ k j : Fin m, 0 < (μ k j 0).toReal) (ρ : StdSimplex ℝ (Fin m))
    {L₁ L₂ : ℕ} (hL1 : 0 < L₁) (hL : L₁ ≤ L₂) (lam : Fin m → ℝ) :
    unnormObj μ ρ L₂ lam ≤ unnormObj μ ρ L₁ lam := by
  dsimp only [unnormObj]
  refine sub_le_sub_left (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ Real.log_le_log (unnormSum_pos h0 hL1 k j (lam j))
      (unnormSum_mono μ hL k j (lam j))) (ρ.weights_nonneg k)) _

private lemma unnormObj_zero_nonneg {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (h0 : ∀ k j : Fin m, 0 < (μ k j 0).toReal) (ρ : StdSimplex ℝ (Fin m))
    (M : ℕ) : 0 ≤ unnormObj μ ρ (M + 1) 0 := by
  dsimp only [unnormObj]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub, neg_nonneg]
  refine Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (ρ.weights_nonneg k) ?_
  refine Finset.sum_nonpos fun j _ ↦
    Real.log_nonpos (unnormSum_pos h0 (Nat.zero_lt_succ M) k j 0).le ?_
  simpa [unnormSum, truncNorm] using truncNorm_le_one (μ k j) M

private lemma marginalMGF_truncPMF_eq {ν : PMF ℕ} (h0 : 0 < (ν 0).toReal) (M : ℕ) (t : ℝ) :
    marginalMGF (truncPMF ν h0 M) t =
      (∑ l ∈ Finset.range (M + 1), (ν l).toReal * Real.exp (t * (l : ℝ))) / truncNorm ν M := by
  rw [marginalMGF_def]
  have hZ := truncNorm_pos h0 M
  have hsum_eq : (∑' l : ℕ, (truncPMF ν h0 M l).toReal * Real.exp (t * (l : ℝ))) =
      ∑ l ∈ Finset.range (M + 1), (truncPMF ν h0 M l).toReal * Real.exp (t * (l : ℝ)) :=
    tsum_eq_sum fun l hl ↦ by
      rw [Finset.mem_range, not_lt] at hl
      rw [truncPMF_apply_toReal, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_mul]
  rw [hsum_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [truncPMF_apply_toReal,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) h),
    div_mul_eq_mul_div]

private lemma unnormObj_trunc_eq {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hpos2 : ∀ (k j : Fin m) (l : ℕ), l ≤ 2 → 0 < (μ k j l).toReal)
    (ρ : StdSimplex ℝ (Fin m)) (M : ℕ) (lam : Fin m → ℝ) :
    let h0 := fun k j ↦ hpos2 k j 0 (by decide)
    let μ_M := truncOffspringPMF μ h0 (M + 2)
    unnormObj μ ρ (M + 3) lam =
      ((∑ j : Fin m, lam j * ρ.weights j) -
        ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ_M k lam)) -
        ∑ k : Fin m, ρ.weights k * ∑ j : Fin m, Real.log (truncNorm (μ k j) (M + 2)) := by
  intro h0 μ_M
  have hGlobal := globalMGFSupportTwo_truncOffspringPMF μ hpos2 M
  have hmgf_log : ∀ k : Fin m, Real.log (offspringMGF μ_M k lam) =
      ∑ j : Fin m,
        (Real.log (unnormSum μ (M + 3) k j (lam j)) - Real.log (truncNorm (μ k j) (M + 2))) := by
    intro k
    rw [hGlobal.offspringMGF_eq_prod k lam, Real.log_prod]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Real.log (marginalMGF (truncPMF (μ k j) (h0 k j) (M + 2)) (lam j)) = _
      rw [marginalMGF_truncPMF_eq (h0 k j) (M + 2) (lam j)]
      change Real.log (unnormSum μ (M + 3) k j (lam j) / truncNorm (μ k j) (M + 2)) = _
      rw [Real.log_div (unnormSum_pos h0 (Nat.zero_lt_succ (M + 2)) k j (lam j)).ne'
          (truncNorm_pos (h0 k j) (M + 2)).ne']
    · intro j _
      have hm_pos : 0 < marginalMGF (μ_M k j) (lam j) := by
        simpa using marginalMGF_mul_exp_shift_pos hGlobal k j 0 (lam j)
      exact hm_pos.ne'
  dsimp only [unnormObj]
  simp_rw [hmgf_log, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma tendsto_unnormSum {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (L : ℕ) (k j : Fin m) :
    Continuous (unnormSum μ L k j) := by
  unfold unnormSum
  fun_prop

/-- **Asymptotic Lower Bound.** For any discrete-time multi-type Galton–Watson branching
process with `m ≥ 1` types satisfying `OffspringAssumption μ`, any initial type distribution
`p ∈ Δ_m`, any strictly positive target direction `ρ ∈ Δ_m`, and any sequence `(nSeq N)` satisfying
`SequenceAssumption nSeq ρ`,
$$\liminf_{N \to \infty} \frac{1}{|\mathbf{n}_N|} \log \mathbb{P}(\mathbf{T} = \mathbf{n}_N)
  \ge -\Gamma(\boldsymbol{\rho}).$$ -/
theorem le_liminf_inv_totalSize_mul_log_totalProgenyProb {m : ℕ} [NeZero m]
    (μ : Fin m → Fin m → PMF ℕ) (hμ : OffspringAssumption μ)
    (p : StdSimplex ℝ (Fin m)) (ρ : StdSimplex ℝ (Fin m))
    (hρ_pos : ∀ i : Fin m, 0 < ρ.weights i) (nSeq : ℕ → (Fin m → ℕ))
    (hSeq : SequenceAssumption nSeq ρ) : -rateFunction μ ρ ≤ Filter.liminf
      (fun N : ℕ ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N)))
      Filter.atTop := by
  let a : ℕ → ℝ := fun N ↦ (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ p (nSeq N))
  have hpos2 : ∀ (k j : Fin m) (l : ℕ), l ≤ 2 → 0 < (μ k j l).toReal := fun k j l _ ↦ hμ.2 k j l
  have h0 : ∀ k j : Fin m, 0 < (μ k j 0).toReal := fun k j ↦ hμ.2 k j 0
  have hpos1 : ∀ (k j : Fin m) (l : ℕ), l ≤ 1 → 0 < (μ k j l).toReal := fun k j l _ ↦ hμ.2 k j l
  have ha_le_zero : ∀ N : ℕ, a N ≤ 0 := fun N ↦
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos (totalProgenyProb_nonneg μ p (nSeq N))
        (totalProgenyProb_le_one μ p (nSeq N)))
  have ha_cobounded : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop a :=
    Filter.isCoboundedUnder_ge_of_eventually_le (l := Filter.atTop)
      (Eventually.of_forall ha_le_zero)
  let hGlobal : ∀ M : ℕ, GlobalMGFSupportTwo (truncOffspringPMF μ h0 (M + 2)) :=
    fun M ↦ globalMGFSupportTwo_truncOffspringPMF μ hpos2 M
  let tau : ℕ → Fin m → ℝ := fun M j ↦ tiltingMinimizer (hGlobal M) ρ hρ_pos j
  have hstep_M : ∀ M : ℕ, -unnormObj μ ρ (M + 3) (tau M) ≤ Filter.liminf a Filter.atTop := by
    intro M
    let μ_M := truncOffspringPMF μ h0 (M + 2)
    have hpos1_M : ∀ (k j : Fin m) (l : ℕ), l ≤ 1 → 0 < (μ_M k j l).toReal :=
      fun k j l hl ↦ (hGlobal M).2 k j l (by omega)
    let b : ℕ → ℝ := fun N ↦
      (1 / (totalSize (nSeq N) : ℝ)) * Real.log (totalProgenyProb μ_M p (nSeq N))
    let c : ℕ → ℝ := fun N ↦
      ∑ k : Fin m, ((nSeq N k : ℝ) / (totalSize (nSeq N) : ℝ)) *
        ∑ j : Fin m, Real.log (truncNorm (μ k j) (M + 2))
    let c_lim : ℝ := ∑ k : Fin m, ρ.weights k * ∑ j : Fin m, Real.log (truncNorm (μ k j) (M + 2))
    have hc_lim : Tendsto c atTop (𝓝 c_lim) :=
      tendsto_finset_sum' _ _ fun k ↦ (tendsto_coord_div_totalSize hSeq k).mul_const _
    have hb_liminf : -rateFunction μ_M ρ ≤ Filter.liminf b atTop :=
      le_liminf_inv_totalSize_mul_log_totalProgenyProb_of_globalMGF μ_M (hGlobal M) p ρ hρ_pos
        nSeq hSeq
    have hb_bdd : Filter.IsBoundedUnder (· ≥ ·) atTop b :=
      isBoundedUnder_ge_inv_totalSize_mul_log μ_M hpos1_M p ρ hρ_pos nSeq hSeq
    have htot_top : Tendsto (fun N : ℕ ↦ (totalSize (nSeq N) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hSeq.1
    have hpoint : ∀ᶠ N : ℕ in atTop, c N + b N ≤ a N := by
      filter_upwards [eventually_one_le_of_sequenceAssumption hρ_pos hSeq,
        htot_top.eventually_gt_atTop 0] with N hnN htot
      have hprob_M_pos : 0 < totalProgenyProb μ_M p (nSeq N) :=
        totalProgenyProb_pos_of_pos hpos1_M p (nSeq N) hnN
      have hZ_pos : ∀ i : Fin m, 0 < (∏ j : Fin m, truncNorm (μ i j) (M + 2)) ^ (nSeq N i) :=
        fun i ↦ pow_pos (Finset.prod_pos fun j _ ↦ truncNorm_pos (h0 i j) (M + 2)) _
      have hprod_Z_pos : 0 < ∏ i : Fin m, (∏ j : Fin m, truncNorm (μ i j) (M + 2)) ^ (nSeq N i) :=
        Finset.prod_pos fun i _ ↦ hZ_pos i
      have hmul_le := totalProgenyProb_truncOffspring_mul_le μ h0 (M + 2) p (nSeq N) hnN
      have hlog := Real.log_le_log (mul_pos hprod_Z_pos hprob_M_pos) hmul_le
      rw [Real.log_mul hprod_Z_pos.ne' hprob_M_pos.ne',
        Real.log_prod fun i _ ↦ (hZ_pos i).ne'] at hlog
      have hZ_log :
          (∑ i : Fin m, Real.log ((∏ j : Fin m, truncNorm (μ i j) (M + 2)) ^ (nSeq N i))) =
          ∑ k : Fin m, (nSeq N k : ℝ) * ∑ j : Fin m, Real.log (truncNorm (μ k j) (M + 2)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Real.log_pow, Real.log_prod fun j _ ↦ (truncNorm_pos (h0 k j) (M + 2)).ne']
      rw [hZ_log] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (totalSize (nSeq N) : ℝ))
      refine hmul.trans_eq' ?_
      dsimp only [c, b]
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by field_simp [htot.ne']
    have hcomb : c_lim + Filter.liminf b atTop ≤ Filter.liminf a atTop := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt_b : Filter.liminf b atTop - ε / 2 < Filter.liminf b atTop := by linarith
      have hev_b := Filter.eventually_lt_of_lt_liminf hlt_b hb_bdd
      have hev_c := hc_lim.eventually (lt_mem_nhds (by linarith : c_lim - ε / 2 < c_lim))
      have hlin : c_lim + Filter.liminf b atTop - ε ≤ Filter.liminf a atTop := by
        refine Filter.le_liminf_of_le ha_cobounded ?_
        filter_upwards [hev_c, hev_b, hpoint] with N hcN hbN hpt
        linarith
      linarith
    have heq_rate : -unnormObj μ ρ (M + 3) (tau M) = c_lim - rateFunction μ_M ρ := by
      rw [rateFunction_eq_tiltingMinimizer (hGlobal M) ρ hρ_pos,
        unnormObj_trunc_eq hpos2 ρ M (tau M)]
      dsimp only [c_lim]
      ring
    linarith
  have hobj_ge : ∀ M : ℕ, 0 ≤ unnormObj μ ρ (M + 3) (tau M) := by
    intro M
    have h0_nn : 0 ≤ unnormObj μ ρ (M + 3) 0 := unnormObj_zero_nonneg μ h0 ρ (M + 2)
    have hmax : unnormObj μ ρ (M + 3) 0 ≤ unnormObj μ ρ (M + 3) (tau M) := by
      rw [unnormObj_trunc_eq hpos2 ρ M 0, unnormObj_trunc_eq hpos2 ρ M (tau M)]
      refine sub_le_sub_right ?_ _
      have hle_tilt :
          (∑ j : Fin m, (0 : Fin m → ℝ) j * ρ.weights j) -
            ∑ k : Fin m, ρ.weights k *
              Real.log (offspringMGF (truncOffspringPMF μ h0 (M + 2)) k 0) ≤
          (∑ j : Fin m, tau M j * ρ.weights j) -
            ∑ k : Fin m, ρ.weights k *
              Real.log (offspringMGF (truncOffspringPMF μ h0 (M + 2)) k (tau M)) := by
        rw [← neg_sum_log_tiltingPhi_eq (hGlobal M) ρ 0,
          ← neg_sum_log_tiltingPhi_eq (hGlobal M) ρ (tau M), neg_le_neg_iff]
        exact Finset.sum_le_sum fun j _ ↦
          Real.log_le_log (tiltingPhi_pos (hGlobal M) ρ j (tau M j))
            (tiltingMinimizer_le (hGlobal M) ρ hρ_pos j 0)
      exact hle_tilt
    exact h0_nn.trans hmax
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun q : Fin m × Fin m ↦ (μ q.1 q.2 0).toReal)
  let c₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun q : Fin m × Fin m ↦ (μ q.1 q.2 2).toReal)
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ hμ.2 q.1 q.2 0
  have hc₂_pos : 0 < c₂ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ hμ.2 q.1 q.2 2
  let coordObj3 : Fin m → ℝ → ℝ := fun j t ↦
    t * ρ.weights j - ∑ k : Fin m, ρ.weights k * Real.log (unnormSum μ 3 k j t)
  have hobj3_split (lam : Fin m → ℝ) :
      unnormObj μ ρ 3 lam = ∑ j : Fin m, coordObj3 j (lam j) := by
    dsimp only [unnormObj, coordObj3]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  have hlog_ge_c₀ (k j : Fin m) (t : ℝ) : Real.log c₀ ≤ Real.log (unnormSum μ 3 k j t) := by
    refine Real.log_le_log hc₀_pos ?_
    have h0_mem : 0 ∈ Finset.range 3 := Finset.mem_range.mpr (by decide)
    have hc_le : c₀ ≤ (μ k j 0).toReal * Real.exp (t * (0 : ℕ)) := by
      simpa using Finset.inf'_le (f := fun q : Fin m × Fin m ↦ (μ q.1 q.2 0).toReal)
        (Finset.mem_univ (k, j))
    dsimp only [unnormSum]
    exact hc_le.trans (Finset.single_le_sum
      (f := fun l : ℕ ↦ (μ k j l).toReal * Real.exp (t * (l : ℝ)))
      (fun l _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)) h0_mem)
  have hlog_ge_c₂ (k j : Fin m) (t : ℝ) :
      Real.log c₂ + 2 * t ≤ Real.log (unnormSum μ 3 k j t) := by
    have h2_mem : 2 ∈ Finset.range 3 := Finset.mem_range.mpr (by decide)
    have hle : c₂ * Real.exp (2 * t) ≤ unnormSum μ 3 k j t := by
      have hc_le : c₂ ≤ (μ k j 2).toReal :=
        Finset.inf'_le (f := fun q : Fin m × Fin m ↦ (μ q.1 q.2 2).toReal)
          (Finset.mem_univ (k, j))
      have hterm : (μ k j 2).toReal * Real.exp (t * (2 : ℕ)) ≤ unnormSum μ 3 k j t := by
        dsimp only [unnormSum]
        exact Finset.single_le_sum
          (f := fun l : ℕ ↦ (μ k j l).toReal * Real.exp (t * (l : ℝ)))
          (fun l _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)) h2_mem
      calc c₂ * Real.exp (2 * t) ≤ (μ k j 2).toReal * Real.exp (2 * t) := by gcongr
        _ = (μ k j 2).toReal * Real.exp (t * (2 : ℕ)) := by push_cast; ring_nf
        _ ≤ unnormSum μ 3 k j t := hterm
    have hlog := Real.log_le_log (mul_pos hc₂_pos (Real.exp_pos _)) hle
    rwa [Real.log_mul hc₂_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hcoord3_le₀ (j : Fin m) (t : ℝ) : coordObj3 j t ≤ t * ρ.weights j - Real.log c₀ := by
    dsimp only [coordObj3]
    have hsum_ge : Real.log c₀ ≤ ∑ k : Fin m, ρ.weights k * Real.log (unnormSum μ 3 k j t) := by
      calc Real.log c₀ = ∑ k : Fin m, ρ.weights k * Real.log c₀ := by
            rw [← Finset.sum_mul, stdSimplex_sum_weights ρ, one_mul]
        _ ≤ ∑ k : Fin m, ρ.weights k * Real.log (unnormSum μ 3 k j t) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hlog_ge_c₀ k j t) (ρ.weights_nonneg k)
    linarith
  have hcoord3_le₂ (j : Fin m) (t : ℝ) :
      coordObj3 j t ≤ (ρ.weights j - 2) * t - Real.log c₂ := by
    dsimp only [coordObj3]
    have hsum_ge :
        Real.log c₂ + 2 * t ≤ ∑ k : Fin m, ρ.weights k * Real.log (unnormSum μ 3 k j t) := by
      calc Real.log c₂ + 2 * t = ∑ k : Fin m, ρ.weights k * (Real.log c₂ + 2 * t) := by
            rw [← Finset.sum_mul, stdSimplex_sum_weights ρ, one_mul]
        _ ≤ ∑ k : Fin m, ρ.weights k * Real.log (unnormSum μ 3 k j t) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hlog_ge_c₂ k j t) (ρ.weights_nonneg k)
    linarith
  let B_pos : ℝ := max 0 (max (-Real.log c₀) (-Real.log c₂))
  have hB_pos_nn : 0 ≤ B_pos := le_max_left _ _
  have hcoord3_ub (j : Fin m) (t : ℝ) : coordObj3 j t ≤ B_pos := by
    by_cases ht : 0 ≤ t
    · have hρ_le1 : ρ.weights j ≤ 1 := by
        calc ρ.weights j ≤ ∑ i : Fin m, ρ.weights i :=
              Finset.single_le_sum (fun i _ ↦ ρ.weights_nonneg i) (Finset.mem_univ j)
          _ = 1 := stdSimplex_sum_weights ρ
      have hneg : (ρ.weights j - 2) * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) ht
      have h1 := hcoord3_le₂ j t
      have h2 : -Real.log c₂ ≤ B_pos := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    · have ht_le : t ≤ 0 := (not_le.mp ht).le
      have hneg : t * ρ.weights j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht_le (ρ.weights_nonneg j)
      have h1 := hcoord3_le₀ j t
      have h2 : -Real.log c₀ ≤ B_pos := (le_max_left _ _).trans (le_max_right _ _)
      linarith
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
    max ((m : ℝ) * B_pos - Real.log c₂) (((m : ℝ) * B_pos - Real.log c₀) / ρ.weights j)
  have hR_nn : 0 ≤ R := by
    let j₀ : Fin m := ⟨0, NeZero.pos m⟩
    have h1 : (m : ℝ) * B_pos - Real.log c₂ ≤ R :=
      (le_max_left _ _).trans (Finset.le_sup' (f := fun j : Fin m ↦
        max ((m : ℝ) * B_pos - Real.log c₂) (((m : ℝ) * B_pos - Real.log c₀) / ρ.weights j))
        (Finset.mem_univ j₀))
    have hc₂_le1 : c₂ ≤ 1 := by
      calc c₂ ≤ (μ j₀ j₀ 2).toReal :=
            Finset.inf'_le (f := fun q : Fin m × Fin m ↦ (μ q.1 q.2 2).toReal)
              (Finset.mem_univ (j₀, j₀))
        _ ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (μ j₀ j₀) 2)
    have hlog2 : -Real.log c₂ ≥ 0 := neg_nonneg.mpr (Real.log_nonpos hc₂_pos.le hc₂_le1)
    have hmB : 0 ≤ (m : ℝ) * B_pos := mul_nonneg (Nat.cast_nonneg m) hB_pos_nn
    linarith
  have htau_bdd (M : ℕ) (j : Fin m) : tau M j ∈ Set.Icc (-R) R := by
    have hobj3_nn : 0 ≤ unnormObj μ ρ 3 (tau M) :=
      (hobj_ge M).trans (unnormObj_antitone h0 ρ (by decide) (by omega) (tau M))
    rw [hobj3_split, ← Finset.add_sum_erase Finset.univ (fun i ↦ coordObj3 i (tau M i))
      (Finset.mem_univ j)] at hobj3_nn
    have hrest_le : (∑ i ∈ Finset.univ.erase j, coordObj3 i (tau M i)) ≤ (m : ℝ) * B_pos := by
      calc ∑ i ∈ Finset.univ.erase j, coordObj3 i (tau M i)
          ≤ ∑ _i ∈ Finset.univ.erase j, B_pos :=
            Finset.sum_le_sum fun i _ ↦ hcoord3_ub i (tau M i)
        _ = ((Finset.univ.erase j).card : ℝ) * B_pos := by simp
        _ ≤ (m : ℝ) * B_pos := by
            gcongr
            exact_mod_cast (Finset.card_le_univ (Finset.univ.erase j)).trans_eq (Fintype.card_fin m)
    have hcoord_lb : -((m : ℝ) * B_pos) ≤ coordObj3 j (tau M j) := by linarith
    constructor
    · by_cases ht : 0 ≤ tau M j
      · linarith
      · have hle := hcoord3_le₀ j (tau M j)
        have hmul : -((m : ℝ) * B_pos - Real.log c₀) ≤ tau M j * ρ.weights j := by linarith
        have hdiv : -(((m : ℝ) * B_pos - Real.log c₀) / ρ.weights j) ≤ tau M j := by
          rw [← neg_div, div_le_iff₀ (hρ_pos j)]
          linarith
        have hR_ge : ((m : ℝ) * B_pos - Real.log c₀) / ρ.weights j ≤ R :=
          (le_max_right _ _).trans (Finset.le_sup' (f := fun i : Fin m ↦
            max ((m : ℝ) * B_pos - Real.log c₂) (((m : ℝ) * B_pos - Real.log c₀) / ρ.weights i))
            (Finset.mem_univ j))
        linarith
    · by_cases ht : 0 ≤ tau M j
      · have hρ_le1 : ρ.weights j ≤ 1 := by
          calc ρ.weights j ≤ ∑ i : Fin m, ρ.weights i :=
                Finset.single_le_sum (fun i _ ↦ ρ.weights_nonneg i) (Finset.mem_univ j)
            _ = 1 := stdSimplex_sum_weights ρ
        have hle := hcoord3_le₂ j (tau M j)
        have hneg : (ρ.weights j - 2) * tau M j ≤ -tau M j := by nlinarith
        have hR_ge : (m : ℝ) * B_pos - Real.log c₂ ≤ R :=
          (le_max_left _ _).trans (Finset.le_sup' (f := fun i : Fin m ↦
            max ((m : ℝ) * B_pos - Real.log c₂) (((m : ℝ) * B_pos - Real.log c₀) / ρ.weights i))
            (Finset.mem_univ j))
        linarith
      · linarith
  obtain ⟨tauStar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin m ↦ isCompact_Icc).isSeqCompact
      (fun M ↦ Set.mem_univ_pi.mpr (htau_bdd M))
  have hsum_unnorm_ge_c₀ (n : ℕ) (k j : Fin m) :
      c₀ ≤ unnormSum μ (φ n + 3) k j (tau (φ n) j) := by
    have h0_mem : 0 ∈ Finset.range (φ n + 3) := Finset.mem_range.mpr (by omega)
    have hc_le : c₀ ≤ (μ k j 0).toReal * Real.exp (tau (φ n) j * (0 : ℕ)) := by
      simpa using Finset.inf'_le (f := fun q : Fin m × Fin m ↦ (μ q.1 q.2 0).toReal)
        (Finset.mem_univ (k, j))
    dsimp only [unnormSum]
    exact hc_le.trans (Finset.single_le_sum
      (f := fun l : ℕ ↦ (μ k j l).toReal * Real.exp (tau (φ n) j * (l : ℝ)))
      (fun l _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)) h0_mem)
  let D : ℝ := max 0 (-Real.log c₀)
  have hD_nn : 0 ≤ D := le_max_left _ _
  have hsum_tauStar : ∀ k : Fin m, SummableOffspringMGF μ k tauStar := by
    intro k
    refine (summableOffspringMGF_iff_marginal μ k tauStar).mpr fun j ↦ ?_
    let B_kj : ℝ := Real.exp ((R + (m * m : ℝ) * D) / ρ.weights k)
    have hpart_le : ∀ L : ℕ,
        ∑ l ∈ Finset.range L, (μ k j l).toReal * Real.exp (tauStar j * (l : ℝ)) ≤ B_kj := by
      intro L
      have hev_le : ∀ n : ℕ, L ≤ n →
          ∑ l ∈ Finset.range L, (μ k j l).toReal * Real.exp (tau (φ n) j * (l : ℝ)) ≤ B_kj := by
        intro n hnL
        have hLn : L ≤ φ n + 3 := (hnL.trans (hφ_mono.id_le n)).trans (Nat.le_add_right _ 3)
        have hsub_le : ∑ l ∈ Finset.range L, (μ k j l).toReal * Real.exp (tau (φ n) j * (l : ℝ)) ≤
            unnormSum μ (φ n + 3) k j (tau (φ n) j) :=
          unnormSum_mono μ hLn k j (tau (φ n) j)
        have hlog_ub : Real.log (unnormSum μ (φ n + 3) k j (tau (φ n) j)) ≤
            (R + (m * m : ℝ) * D) / ρ.weights k := by
          have h0_le := hobj_ge (φ n)
          dsimp only [unnormObj] at h0_le
          have hlin_ub : ∑ i : Fin m, tau (φ n) i * ρ.weights i ≤ R := by
            calc ∑ i : Fin m, tau (φ n) i * ρ.weights i
                ≤ ∑ i : Fin m, R * ρ.weights i := Finset.sum_le_sum fun i _ ↦
                  mul_le_mul_of_nonneg_right (htau_bdd (φ n) i).2 (ρ.weights_nonneg i)
              _ = R := by rw [← Finset.mul_sum, stdSimplex_sum_weights ρ, mul_one]
          have hdouble :
              ∑ q : Fin m × Fin m,
                ρ.weights q.1 * Real.log (unnormSum μ (φ n + 3) q.1 q.2 (tau (φ n) q.2)) ≤ R := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum]
            linarith
          have hlog_lb : ∀ q : Fin m × Fin m,
              -D ≤ Real.log (unnormSum μ (φ n + 3) q.1 q.2 (tau (φ n) q.2)) := fun q ↦ by
            have h1 := Real.log_le_log hc₀_pos (hsum_unnorm_ge_c₀ n q.1 q.2)
            have h2 : -Real.log c₀ ≤ D := le_max_right _ _
            linarith
          have hother : -((m * m : ℝ) * D) ≤
              ∑ q ∈ Finset.univ.erase (k, j),
                ρ.weights q.1 * Real.log (unnormSum μ (φ n + 3) q.1 q.2 (tau (φ n) q.2)) := by
            have hterm_ge : ∀ q : Fin m × Fin m,
                -D ≤ ρ.weights q.1 * Real.log (unnormSum μ (φ n + 3) q.1 q.2 (tau (φ n) q.2)) := by
              intro q
              have hρ_le1 : ρ.weights q.1 ≤ 1 := by
                calc ρ.weights q.1 ≤ ∑ i : Fin m, ρ.weights i :=
                      Finset.single_le_sum (fun i _ ↦ ρ.weights_nonneg i) (Finset.mem_univ q.1)
                  _ = 1 := stdSimplex_sum_weights ρ
              nlinarith [hlog_lb q, ρ.weights_nonneg q.1]
            calc -((m * m : ℝ) * D)
                = ((m * m : ℕ) : ℝ) * (-D) := by push_cast; ring
              _ ≤ ((Finset.univ.erase (k, j)).card : ℝ) * (-D) := by
                  have hcard : (Finset.univ.erase (k, j)).card ≤ m * m :=
                    (Finset.card_le_univ _).trans_eq (by simp)
                  exact mul_le_mul_of_nonpos_right (by exact_mod_cast hcard) (by linarith)
              _ = ∑ _q ∈ Finset.univ.erase (k, j), -D := by simp
              _ ≤ _ := Finset.sum_le_sum fun q _ ↦ hterm_ge q
          rw [← Finset.add_sum_erase Finset.univ
            (fun q : Fin m × Fin m ↦
              ρ.weights q.1 * Real.log (unnormSum μ (φ n + 3) q.1 q.2 (tau (φ n) q.2)))
            (Finset.mem_univ (k, j))] at hdouble
          have hmul_le :
              ρ.weights k * Real.log (unnormSum μ (φ n + 3) k j (tau (φ n) j)) ≤
                R + (m * m : ℝ) * D := by linarith
          exact (le_div_iff₀' (hρ_pos k)).mpr hmul_le
        have hpos_sum : 0 < unnormSum μ (φ n + 3) k j (tau (φ n) j) :=
          unnormSum_pos h0 (by omega) k j (tau (φ n) j)
        exact hsub_le.trans ((Real.exp_log hpos_sum).symm.le.trans (Real.exp_le_exp.mpr hlog_ub))
      have htend_L :
          Tendsto
            (fun n ↦ ∑ l ∈ Finset.range L, (μ k j l).toReal * Real.exp (tau (φ n) j * (l : ℝ)))
            atTop
            (𝓝 (∑ l ∈ Finset.range L, (μ k j l).toReal * Real.exp (tauStar j * (l : ℝ)))) :=
        (tendsto_unnormSum μ L k j).continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) j)
      exact le_of_tendsto htend_L (eventually_atTop.mpr ⟨L, hev_le⟩)
    exact summable_of_sum_range_le (fun l ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _))
      hpart_le
  have hcont_unnormObj (L : ℕ) :
      Tendsto (fun n ↦ unnormObj μ ρ (L + 3) (tau (φ n))) atTop
        (𝓝 (unnormObj μ ρ (L + 3) tauStar)) := by
    have hlin : Tendsto (fun n ↦ ∑ j : Fin m, tau (φ n) j * ρ.weights j) atTop
        (𝓝 (∑ j : Fin m, tauStar j * ρ.weights j)) :=
      tendsto_finset_sum' _ _ fun j ↦ ((tendsto_pi_nhds.mp hφ_lim) j).mul_const _
    have hlogs : Tendsto (fun n ↦ ∑ k : Fin m, ρ.weights k *
          ∑ j : Fin m, Real.log (unnormSum μ (L + 3) k j (tau (φ n) j))) atTop
        (𝓝 (∑ k : Fin m, ρ.weights k *
          ∑ j : Fin m, Real.log (unnormSum μ (L + 3) k j (tauStar j)))) :=
      tendsto_finset_sum' _ _ fun k ↦ tendsto_const_nhds.mul <|
        tendsto_finset_sum' _ _ fun j ↦
          (Real.continuousAt_log (unnormSum_pos h0 (by omega) k j (tauStar j)).ne').tendsto.comp
            ((tendsto_unnormSum μ (L + 3) k j).continuousAt.tendsto.comp
              ((tendsto_pi_nhds.mp hφ_lim) j))
    exact hlin.sub hlogs
  have hlim_L (L : ℕ) : -Filter.liminf a Filter.atTop ≤ unnormObj μ ρ (L + 3) tauStar := by
    have hev : ∀ n : ℕ, L ≤ n →
        -Filter.liminf a Filter.atTop ≤ unnormObj μ ρ (L + 3) (tau (φ n)) := by
      intro n hnL
      have hLn : L + 3 ≤ φ n + 3 := Nat.add_le_add_right (hnL.trans (hφ_mono.id_le n)) 3
      have h1 : -Filter.liminf a Filter.atTop ≤ unnormObj μ ρ (φ n + 3) (tau (φ n)) := by
        linarith [hstep_M (φ n)]
      exact h1.trans (unnormObj_antitone h0 ρ (by omega) hLn (tau (φ n)))
    exact ge_of_tendsto (hcont_unnormObj L) (eventually_atTop.mpr ⟨L, hev⟩)
  have htend_inf :
      Tendsto (fun L : ℕ ↦ unnormObj μ ρ (L + 3) tauStar) atTop
        (𝓝 ((∑ j : Fin m, tauStar j * ρ.weights j) -
          ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k tauStar))) := by
    have hmgf_term (k j : Fin m) :
        Tendsto (fun L : ℕ ↦ unnormSum μ (L + 3) k j (tauStar j)) atTop
          (𝓝 (marginalMGF (μ k j) (tauStar j))) := by
      have hm_sum := (summableOffspringMGF_iff_marginal μ k tauStar).mp (hsum_tauStar k) j
      exact hm_sum.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 3)
    have hmarg_pos (k j : Fin m) : 0 < marginalMGF (μ k j) (tauStar j) := by
      have hm_sum := (summableOffspringMGF_iff_marginal μ k tauStar).mp (hsum_tauStar k) j
      have hle := hm_sum.le_tsum 0 fun _ _ ↦ by positivity
      have h0_pos : 0 < (μ k j 0).toReal * Real.exp (tauStar j * (0 : ℕ)) := by simp [h0 k j]
      exact h0_pos.trans_le hle
    have hlog_lim :
        Tendsto (fun L : ℕ ↦ ∑ k : Fin m, ρ.weights k *
            ∑ j : Fin m, Real.log (unnormSum μ (L + 3) k j (tauStar j))) atTop
          (𝓝 (∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k tauStar))) := by
      refine tendsto_finset_sum' _ _ fun k ↦ ?_
      have hsum_log :
          (∑ j : Fin m, Real.log (marginalMGF (μ k j) (tauStar j))) =
            Real.log (offspringMGF μ k tauStar) := by
        rw [offspringMGF_eq_prod_of_summable (hsum_tauStar k),
          Real.log_prod fun j _ ↦ (hmarg_pos k j).ne']
      rw [← hsum_log]
      exact tendsto_const_nhds.mul <| tendsto_finset_sum' _ _ fun j ↦
        (Real.continuousAt_log (hmarg_pos k j).ne').tendsto.comp (hmgf_term k j)
    exact tendsto_const_nhds.sub hlog_lim
  have hle_tauStar :
      -Filter.liminf a Filter.atTop ≤
        (∑ j : Fin m, tauStar j * ρ.weights j) -
          ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k tauStar) :=
    ge_of_tendsto htend_inf (Eventually.of_forall hlim_L)
  have hle_rate :
      (∑ j : Fin m, tauStar j * ρ.weights j) -
        ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k tauStar) ≤ rateFunction μ ρ := by
    rw [rateFunction_def]
    exact le_csSup (bddAbove_rateFunction_range hμ ρ) ⟨tauStar, fun k _ ↦ hsum_tauStar k, rfl⟩
  linarith

end LocalBallLowerBound

end Papers.arxiv_2503_22518
