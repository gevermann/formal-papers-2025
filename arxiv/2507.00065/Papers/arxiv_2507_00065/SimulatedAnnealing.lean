module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James C. Hateley, "Segmentation-Based
   Regression for Quantum Neural Networks", arXiv:2507.00065 (v1),
   https://arxiv.org/abs/2507.00065. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2507_00065.AnnealingKernels

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Simulated Annealing Global Convergence on the Digit Lattice

Formalizes Theorem 4 (`thm:annealing_global_convergence`, `3.tex:300-316`) of *Segmentation-Based
Regression for Quantum Neural Networks* (James C. Hateley, `arXiv:2507.00065v1`) under standard
Lean axioms, for both systematic coordinate-sweep (`sweepGibbsMatrix`) and random-scan
(`randomScanGibbsMatrix`) annealed Gibbs chains.

## Main declarations & source correspondence

* `3.tex:300-316` (`thm:annealing_global_convergence`):
  `tvDistVec_vecMul_le_one_sub_card_mul`, `summable_tvDistVec_gibbsDist`,
  `tendsto_zero_of_inhomogeneous_contraction`, `logCoolingTemp`, `inhomogeneousChainDist`,
  `annealing_tvDist_tendsto_zero_sweep`, `annealing_tvDist_tendsto_zero_randomScan`,
  `sublevelMass`, `annealing_global_convergence_sweep`,
  `annealing_global_convergence_randomScan`, `annealing_global_convergence_regularizedLoss`.

## Mathematical notes

* `3.tex:302` (Theorem 4): `T_ℓ = C / log(1 + ℓ)` vanishes at `ℓ = 0`
  (`paper_logSchedule_zero_at_step_zero`, repaired via `logCoolingTemp C ℓ = C / log(ℓ + 2)`),
  and convergence requires `C` to dominate the barrier/oscillation scale `M * d * Δ ≤ C`: for
  `C = 1` on a globally `3`-Lipschitz forward model, both random-scan and sweep chains keep
  sublevel mass `≤ 1/64` and `≤ 1/32` (`annealing_small_constant_not_convergent_counterexample`).
-/

public section

namespace Papers.arxiv_2507_00065

open ProbabilityTheory Matrix Filter Topology

/-! ### 1. Dobrushin Contraction, Gibbs TV Summability, and Inhomogeneous Contraction -/

/-- Dobrushin-type TV contraction for a stochastic matrix with entrywise lower bound `α ≥ 0`. -/
theorem tvDistVec_vecMul_le_one_sub_card_mul {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {α : ℝ}
    (h_lower : ∀ x y : S, α ≤ P x y) {μ ν : S → ℝ} (heq : ∑ x : S, μ x = ∑ x : S, ν x) :
    tvDistVec (μ ᵥ* P) (ν ᵥ* P) ≤ (1 - (Fintype.card S : ℝ) * α) * tvDistVec μ ν := by
  have hzero : ∑ x : S, (μ x - ν x) = 0 := by rw [Finset.sum_sub_distrib, heq, sub_self]
  have h_pt (y : S) : |(μ ᵥ* P) y - (ν ᵥ* P) y| ≤ ∑ x : S, |μ x - ν x| * (P x y - α) := by
    have h_diff : (μ ᵥ* P) y - (ν ᵥ* P) y = ∑ x : S, (μ x - ν x) * (P x y - α) := by
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ x : S, μ x * P x y - ∑ x : S, ν x * P x y
          = ∑ x : S, (μ x - ν x) * P x y := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ x : S, (μ x - ν x) * P x y - (∑ x : S, (μ x - ν x)) * α := by
              rw [hzero, zero_mul, sub_zero]
        _ = ∑ x : S, (μ x - ν x) * (P x y - α) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h_diff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (h_lower x y))]
  have h_sum : ∑ y : S, |(μ ᵥ* P) y - (ν ᵥ* P) y| ≤
      (1 - (Fintype.card S : ℝ) * α) * ∑ x : S, |μ x - ν x| := by
    calc ∑ y : S, |(μ ᵥ* P) y - (ν ᵥ* P) y|
        ≤ ∑ y : S, ∑ x : S, |μ x - ν x| * (P x y - α) := Finset.sum_le_sum fun y _ ↦ h_pt y
      _ = ∑ x : S, |μ x - ν x| * ∑ y : S, (P x y - α) := by
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      _ = ∑ x : S, |μ x - ν x| * (1 - (Fintype.card S : ℝ) * α) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_sub_distrib, hP.row_sum x, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
      _ = (1 - (Fintype.card S : ℝ) * α) * ∑ x : S, |μ x - ν x| := by
          rw [← Finset.sum_mul, mul_comm]
  rw [tvDistVec_apply, tvDistVec_apply]
  linarith [mul_le_mul_of_nonneg_left h_sum (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Quasiconcavity of softmax Gibbs probabilities wrt inverse temperature `β`. -/
private theorem min_softmax_neg_mul_le {S : Type*} [Fintype S] [Nonempty S] (H : S → ℝ)
    {β₁ β₂ β₃ : ℝ} (h12 : β₁ ≤ β₂) (h23 : β₂ ≤ β₃) (y : S) :
    min ((Finset.univ : Finset S).softmax (fun z ↦ -(β₁ * H z)) y)
        ((Finset.univ : Finset S).softmax (fun z ↦ -(β₃ * H z)) y) ≤
      (Finset.univ : Finset S).softmax (fun z ↦ -(β₂ * H z)) y := by
  let p (β : ℝ) := (Finset.univ : Finset S).softmax (fun z ↦ -(β * H z)) y
  have hp_pos (β : ℝ) : 0 < p β := Finset.softmax_pos Finset.univ_nonempty _ y
  by_cases h1 : β₁ = β₂
  · subst h1; exact min_le_left _ _
  by_cases h3 : β₂ = β₃
  · subst h3; exact min_le_right _ _
  have h12' : β₁ < β₂ := lt_of_le_of_ne h12 h1
  have h23' : β₂ < β₃ := lt_of_le_of_ne h23 h3
  have h13 : 0 < β₃ - β₁ := by linarith
  let a : ℝ := (β₃ - β₂) / (β₃ - β₁)
  let b : ℝ := (β₂ - β₁) / (β₃ - β₁)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h23) h13.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h12) h13.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [h13.ne']; ring
  have hβ : a * β₁ + b * β₃ = β₂ := by dsimp [a, b]; field_simp [h13.ne']; ring
  have h_lse := (Finset.convexOn_univ_logSumExp (s := (Finset.univ : Finset S))
    Finset.univ_nonempty).2 (Set.mem_univ (fun z ↦ -(β₁ * H z)))
    (Set.mem_univ (fun z ↦ -(β₃ * H z))) ha hb hab
  have h_eq_f : a • (fun z : S ↦ -(β₁ * H z)) + b • (fun z ↦ -(β₃ * H z)) =
      fun z ↦ -(β₂ * H z) := by
    funext z; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * -(β₁ * H z) + b * -(β₃ * H z) = -((a * β₁ + b * β₃) * H z) := by ring
      _ = -(β₂ * H z) := by rw [hβ]
  rw [h_eq_f] at h_lse
  let φ (β : ℝ) := -Real.log (p β)
  have hφ_eq (β : ℝ) : φ β = β * H y + Finset.univ.logSumExp (fun z ↦ -(β * H z)) := by
    dsimp [φ, p]; rw [Finset.log_softmax Finset.univ_nonempty _ y]; ring
  have hφ_conv : φ β₂ ≤ a * φ β₁ + b * φ β₃ := by
    rw [hφ_eq β₂, hφ_eq β₁, hφ_eq β₃]
    have h_lin : β₂ * H y = a * (β₁ * H y) + b * (β₃ * H y) := by rw [← hβ]; ring
    dsimp only [smul_eq_mul] at h_lse; linarith
  have h_max : φ β₂ ≤ max (φ β₁) (φ β₃) := hφ_conv.trans (by
    calc a * φ β₁ + b * φ β₃ ≤ a * max (φ β₁) (φ β₃) + b * max (φ β₁) (φ β₃) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = max (φ β₁) (φ β₃) := by rw [← add_mul, hab, one_mul])
  rcases le_max_iff.mp h_max with h_le1 | h_le3
  · exact min_le_of_left_le ((Real.log_le_log_iff (hp_pos β₁) (hp_pos β₂)).mp (by
      dsimp [φ] at h_le1; linarith))
  · exact min_le_of_right_le ((Real.log_le_log_iff (hp_pos β₃) (hp_pos β₂)).mp (by
      dsimp [φ] at h_le3; linarith))

private theorem sum_abs_sub_le_two_of_quasiconcave {g : ℕ → ℝ}
    (hg_nonneg : ∀ k, 0 ≤ g k) (hg_le : ∀ k, g k ≤ 1)
    (hg_qc : ∀ a b c : ℕ, a ≤ b → b ≤ c → min (g a) (g c) ≤ g b) (K : ℕ) :
    ∑ k ∈ Finset.range K, |g (k + 1) - g k| ≤ 2 := by
  rcases Finset.exists_max_image (Finset.range (K + 1)) g
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ with ⟨m, hm_mem, hm_max⟩
  have hm_le : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
  have h_inc : ∀ k < m, |g (k + 1) - g k| = g (k + 1) - g k := fun k hk ↦ by
    have h_min := hg_qc k (k + 1) m (Nat.le_succ k) (Nat.succ_le_of_lt hk)
    have h_gm : g k ≤ g m := hm_max k (Finset.mem_range.mpr (lt_of_lt_of_le hk hm_le |>.trans
      (Nat.lt_succ_self K)))
    rw [min_eq_left h_gm] at h_min
    exact abs_of_nonneg (sub_nonneg.mpr h_min)
  have h_dec : ∀ k ∈ Finset.Ico m K, |g (k + 1) - g k| = g k - g (k + 1) := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have h_min := hg_qc m k (k + 1) hk.1 (Nat.le_succ k)
    have h_gm : g (k + 1) ≤ g m := hm_max (k + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hk.2))
    rw [min_eq_right h_gm] at h_min
    exact (abs_of_nonpos (sub_nonpos.mpr h_min)).trans (by ring)
  rw [← Finset.sum_range_add_sum_Ico _ hm_le]
  have s₁ : ∑ k ∈ Finset.range m, |g (k + 1) - g k| = g m - g 0 := by
    rw [Finset.sum_congr rfl fun k hk ↦ h_inc k (Finset.mem_range.mp hk), Finset.sum_range_sub g m]
  have s₂ : ∑ k ∈ Finset.Ico m K, |g (k + 1) - g k| = g m - g K := by
    rw [Finset.sum_congr rfl h_dec, Finset.sum_Ico_eq_sum_range]
    simp_rw [add_assoc]
    rw [Finset.sum_range_sub' (fun t ↦ g (m + t)) (K - m), add_zero, Nat.add_sub_of_le hm_le]
  rw [s₁, s₂]; linarith [hg_nonneg 0, hg_nonneg K, hg_le m]

/-- Partial sums of TV jumps along `gibbsDist` for any antitone positive temperature schedule are
uniformly bounded by `|DigitTable M b n m|`, hence `Summable`. -/
theorem sum_tvDistVec_gibbsDist_le {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T_seq : ℕ → ℝ}
    (hT_pos : ∀ k, 0 < T_seq k) (hT_anti : Antitone T_seq) (K : ℕ) :
    ∑ k ∈ Finset.range K,
        tvDistVec (gibbsDist L_table (T_seq k)) (gibbsDist L_table (T_seq (k + 1))) ≤
      (b : ℝ) ^ (M * digitDepth n m) := by
  have := nonempty_digitTable (M := M) (b := b) (n := n) (m := m) hb
  let p (y : DigitTable M b n m) (k : ℕ) : ℝ := gibbsDist L_table (T_seq k) y
  have h_qc (y : DigitTable M b n m) {a c d : ℕ} (hac : a ≤ c) (hcd : c ≤ d) :
      min (p y a) (p y d) ≤ p y c := by
    simp only [p, gibbsDist_eq_softmax_inv]
    exact min_softmax_neg_mul_le L_table
      (inv_anti₀ (hT_pos c) (hT_anti hac)) (inv_anti₀ (hT_pos d) (hT_anti hcd)) y
  have h_y (y : DigitTable M b n m) :
      ∑ k ∈ Finset.range K, |p y (k + 1) - p y k| ≤ 2 :=
    sum_abs_sub_le_two_of_quasiconcave (fun k ↦ gibbsDist_nonneg L_table (T_seq k) y)
      (fun k ↦ by rw [gibbsDist_def]; exact Finset.softmax_le_one _ (Finset.mem_univ y))
      (fun a c d ↦ h_qc y) K
  calc ∑ k ∈ Finset.range K,
        tvDistVec (gibbsDist L_table (T_seq k)) (gibbsDist L_table (T_seq (k + 1)))
      = (1 / 2 : ℝ) * ∑ y : DigitTable M b n m,
          ∑ k ∈ Finset.range K, |p y (k + 1) - p y k| := by
        simp_rw [tvDistVec_apply, ← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun k _ ↦
          abs_sub_comm _ _
    _ ≤ (1 / 2 : ℝ) * ∑ _y : DigitTable M b n m, (2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ h_y y) (by norm_num)
    _ = (b : ℝ) ^ (M * digitDepth n m) := by
        rw [Finset.sum_const, Finset.card_univ, card_digitTable, nsmul_eq_mul]
        push_cast; ring

theorem summable_tvDistVec_gibbsDist {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {T_seq : ℕ → ℝ}
    (hT_pos : ∀ k, 0 < T_seq k) (hT_anti : Antitone T_seq) :
    Summable fun k : ℕ ↦
      tvDistVec (gibbsDist L_table (T_seq k)) (gibbsDist L_table (T_seq (k + 1))) :=
  summable_of_sum_range_le
    (fun k ↦ tvDistVec_nonneg (gibbsDist L_table (T_seq k)) (gibbsDist L_table (T_seq (k + 1))))
    (sum_tvDistVec_gibbsDist_le hb L_table hT_pos hT_anti)

/-- Divergence + summable-perturbation inhomogeneous contraction lemma: if
`0 ≤ d (k + 1) ≤ (1 - ε k) * d k + δ k` with `0 ≤ ε k ≤ 1`, `∑ ε = ∞`, and `Summable δ`, then
`d k → 0`. -/
theorem tendsto_zero_of_inhomogeneous_contraction {d ε δ : ℕ → ℝ}
    (hd_nn : ∀ k, 0 ≤ d k) (hε_nn : ∀ k, 0 ≤ ε k) (hε_le : ∀ k, ε k ≤ 1)
    (hδ_nn : ∀ k, 0 ≤ δ k) (h_rec : ∀ k, d (k + 1) ≤ (1 - ε k) * d k + δ k)
    (hε_div : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ε k) atTop atTop)
    (hδ_sum : Summable δ) : Tendsto d atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hδ_tend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, δ k) atTop (nhds (∑' k, δ k)) :=
    hδ_sum.hasSum.tendsto_sum_nat
  rcases Metric.tendsto_atTop.mp hδ_tend (η / 2) (half_pos hη) with ⟨N₀, hN₀⟩
  have h_tail : ∀ t : ℕ, ∑ j ∈ Finset.range t, δ (N₀ + j) < η / 2 := fun t ↦ by
    have h_sub_sum : ∑ j ∈ Finset.range t, δ (N₀ + j) =
        (∑ k ∈ Finset.range (N₀ + t), δ k) - ∑ k ∈ Finset.range N₀, δ k := by
      rw [Finset.sum_range_add]; ring
    have h_ub : ∑ k ∈ Finset.range (N₀ + t), δ k ≤ ∑' k, δ k :=
      hδ_sum.sum_le_tsum (Finset.range (N₀ + t)) fun k _ ↦ hδ_nn k
    have h_dist := hN₀ N₀ le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
      (hδ_sum.sum_le_tsum (Finset.range N₀) fun k _ ↦ hδ_nn k)), neg_sub] at h_dist
    linarith
  have h_unroll : ∀ t : ℕ, d (N₀ + t) ≤ (∏ j ∈ Finset.range t, (1 - ε (N₀ + j))) * d N₀ +
      ∑ j ∈ Finset.range t, δ (N₀ + j) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show N₀ + (t + 1) = (N₀ + t) + 1 by omega, Finset.prod_range_succ,
        Finset.sum_range_succ]
      have h1 : 0 ≤ 1 - ε (N₀ + t) := sub_nonneg.mpr (hε_le _)
      have h2 : 1 - ε (N₀ + t) ≤ 1 := sub_le_self 1 (hε_nn _)
      have h_step := (h_rec (N₀ + t)).trans
        (add_le_add (mul_le_mul_of_nonneg_left ih h1) le_rfl)
      have h_δ_le : (1 - ε (N₀ + t)) * ∑ j ∈ Finset.range t, δ (N₀ + j) ≤
          ∑ j ∈ Finset.range t, δ (N₀ + j) :=
        mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ hδ_nn _) h2
      linarith [show (1 - ε (N₀ + t)) * ((∏ j ∈ Finset.range t, (1 - ε (N₀ + j))) * d N₀) =
        (∏ j ∈ Finset.range t, (1 - ε (N₀ + j))) * (1 - ε (N₀ + t)) * d N₀ by ring]
  have h_shift_div : Tendsto (fun t ↦ ∑ j ∈ Finset.range t, ε (N₀ + j)) atTop atTop := by
    have h_eq : (fun t ↦ ∑ j ∈ Finset.range t, ε (N₀ + j)) =
        fun t ↦ (∑ k ∈ Finset.range (N₀ + t), ε k) - ∑ k ∈ Finset.range N₀, ε k := by
      ext t; rw [Finset.sum_range_add]; ring
    rw [h_eq]
    exact Filter.tendsto_atTop_add_const_right atTop _
      (hε_div.comp ((Filter.tendsto_add_atTop_nat N₀).congr fun t ↦ add_comm t N₀))
  have h_exp_tend : Tendsto (fun t ↦ Real.exp (-∑ j ∈ Finset.range t, ε (N₀ + j)) * d N₀)
      atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp h_shift_div)).mul_const (d N₀)
  rcases Metric.tendsto_atTop.mp h_exp_tend (η / 2) (half_pos hη) with ⟨T₀, hT₀⟩
  refine ⟨N₀ + T₀, fun k hk ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N₀ T₀) hk)
  have ht : T₀ ≤ t := by omega
  have h_prod : (∏ j ∈ Finset.range t, (1 - ε (N₀ + j))) ≤
      Real.exp (-∑ j ∈ Finset.range t, ε (N₀ + j)) := by
    calc ∏ j ∈ Finset.range t, (1 - ε (N₀ + j))
        ≤ ∏ j ∈ Finset.range t, Real.exp (-(ε (N₀ + j))) :=
          Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (hε_le _)) fun j _ ↦ by
            linarith [Real.add_one_le_exp (-(ε (N₀ + j)))]
      _ = Real.exp (-∑ j ∈ Finset.range t, ε (N₀ + j)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have h_exp_lt : Real.exp (-∑ j ∈ Finset.range t, ε (N₀ + j)) * d N₀ < η / 2 := by
    have := hT₀ t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hd_nn N₀))] at this
    exact this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn _)]
  exact ((h_unroll t).trans_lt (add_lt_add
    ((mul_le_mul_of_nonneg_right h_prod (hd_nn N₀)).trans_lt h_exp_lt) (h_tail t))).trans_eq
    (add_halves η)

/-! ### 2. Logarithmic Cooling Schedule (`3.tex:302`) and Global Convergence -/

/-- Literal paper schedule `T_ℓ = C / log(1 + ℓ)` (`3.tex:302`), which vanishes at `ℓ = 0`. -/
noncomputable def paperLogSchedule (C : ℝ) (ℓ : ℕ) : ℝ := C / Real.log (1 + (ℓ : ℝ))

theorem paperLogSchedule_def (C : ℝ) (ℓ : ℕ) :
    paperLogSchedule C ℓ = C / Real.log (1 + (ℓ : ℝ)) := by rfl

/-- Singularity of `C / log(1 + ℓ)` at `ℓ = 0` (`3.tex:302`): `log(1 + 0) = 0`, so
`paperLogSchedule C 0 = 0`. -/
theorem paper_logSchedule_zero_at_step_zero (C : ℝ) :
    Real.log (1 + ((0 : ℕ) : ℝ)) = 0 ∧ paperLogSchedule C 0 = 0 := by
  simp [paperLogSchedule_def]

/-- Shifted positive logarithmic cooling schedule `T_ℓ = C / log(ℓ + 2)` (`3.tex:302`). -/
noncomputable def logCoolingTemp (C : ℝ) (ℓ : ℕ) : ℝ := C / Real.log ((ℓ : ℝ) + 2)

theorem logCoolingTemp_def (C : ℝ) (ℓ : ℕ) : logCoolingTemp C ℓ = C / Real.log ((ℓ : ℝ) + 2) := by
  rfl

theorem logCoolingTemp_pos {C : ℝ} (hC : 0 < C) (ℓ : ℕ) : 0 < logCoolingTemp C ℓ :=
  div_pos hC (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]))

theorem logCoolingTemp_antitone {C : ℝ} (hC : 0 ≤ C) : Antitone (logCoolingTemp C) :=
  fun a b h ↦ div_le_div_of_nonneg_left hC
    (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) a]))
    (Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) a]) (by gcongr))

theorem tendsto_logCoolingTemp_zero (C : ℝ) : Tendsto (logCoolingTemp C) atTop (nhds 0) := by
  have h_log : Tendsto (fun ℓ : ℕ ↦ Real.log ((ℓ : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have h_eq : logCoolingTemp C = fun ℓ : ℕ ↦ C / Real.log ((ℓ : ℝ) + 2) :=
    funext (logCoolingTemp_def C)
  rw [h_eq]; exact tendsto_const_nhds.div_atTop h_log

theorem tendsto_sum_range_inv_add_two_atTop :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k : ℝ) + 2)⁻¹) atTop atTop := by
  have h_eq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k : ℝ) + 2)⁻¹) =
      fun N ↦ (∑ j ∈ Finset.range (N + 1), (1 : ℝ) / ((j : ℝ) + 1)) - 1 := by
    ext N; rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, div_one, add_sub_cancel_right, one_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [h_eq]
  exact Filter.tendsto_atTop_add_const_right atTop (-1 : ℝ)
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (Filter.tendsto_add_atTop_nat 1))

private theorem inv_add_two_le_exp_neg_div_logCoolingTemp {D C : ℝ} (hC : 0 < C)
    (hDC : D ≤ C) (ℓ : ℕ) :
    ((ℓ : ℝ) + 2)⁻¹ ≤ Real.exp (-(D / logCoolingTemp C ℓ)) := by
  have hx : (1 : ℝ) < (ℓ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hlog_pos : 0 < Real.log ((ℓ : ℝ) + 2) := Real.log_pos hx
  have h_eq : -(D / logCoolingTemp C ℓ) = -(D / C) * Real.log ((ℓ : ℝ) + 2) := by
    rw [logCoolingTemp_def]; field_simp [hC.ne', hlog_pos.ne']
  rw [h_eq, neg_mul]
  conv_lhs => rw [← Real.exp_log (by linarith : 0 < (ℓ : ℝ) + 2), ← Real.exp_neg]
  refine Real.exp_le_exp.mpr ?_
  have h_mul : (D / C) * Real.log ((ℓ : ℝ) + 2) ≤ 1 * Real.log ((ℓ : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right ((div_le_one hC).mpr hDC) hlog_pos.le
  linarith

/-- State distribution of an inhomogeneous finite-state Markov chain `(K_seq ℓ)` starting at
`μ₀`. -/
noncomputable def inhomogeneousChainDist {S : Type*} [Fintype S]
    (K_seq : ℕ → Matrix S S ℝ) (μ₀ : S → ℝ) : ℕ → S → ℝ
  | 0 => μ₀
  | ℓ + 1 => inhomogeneousChainDist K_seq μ₀ ℓ ᵥ* K_seq ℓ

@[simp, grind =]
theorem inhomogeneousChainDist_zero {S : Type*} [Fintype S] (K_seq : ℕ → Matrix S S ℝ)
    (μ₀ : S → ℝ) : inhomogeneousChainDist K_seq μ₀ 0 = μ₀ := by rfl

@[simp, grind =]
theorem inhomogeneousChainDist_succ {S : Type*} [Fintype S] (K_seq : ℕ → Matrix S S ℝ)
    (μ₀ : S → ℝ) (ℓ : ℕ) :
    inhomogeneousChainDist K_seq μ₀ (ℓ + 1) =
      inhomogeneousChainDist K_seq μ₀ ℓ ᵥ* K_seq ℓ := by rfl

theorem isProbDist_inhomogeneousChainDist {S : Type*} [Fintype S]
    {K_seq : ℕ → Matrix S S ℝ} (hK : ∀ ℓ, IsStochasticMatrix (K_seq ℓ))
    {μ₀ : S → ℝ} (hμ₀ : IsProbDist μ₀) (ℓ : ℕ) :
    IsProbDist (inhomogeneousChainDist K_seq μ₀ ℓ) := by
  induction ℓ with
  | zero => exact hμ₀
  | succ ℓ ih => exact (hK ℓ).vecMul_isProbDist ih

private theorem inhomogeneousChainDist_add {S : Type*} [Fintype S] [DecidableEq S]
    (K_seq : ℕ → Matrix S S ℝ) (μ₀ : S → ℝ) (t k : ℕ) :
    inhomogeneousChainDist K_seq μ₀ (t + k) =
      inhomogeneousChainDist K_seq μ₀ t ᵥ*
        ((List.range k).map (fun idx ↦ K_seq (t + idx))).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, inhomogeneousChainDist_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      Matrix.vecMul_vecMul]

private theorem inhomogeneousChainDist_shift {S : Type*} [Fintype S]
    (K_seq : ℕ → Matrix S S ℝ) (μ₀ : S → ℝ) (t k : ℕ) :
    inhomogeneousChainDist K_seq μ₀ (t + k) =
      inhomogeneousChainDist (fun idx ↦ K_seq (t + idx))
        (inhomogeneousChainDist K_seq μ₀ t) k := by
  classical
  rw [inhomogeneousChainDist_add]
  have h0 := inhomogeneousChainDist_add (fun idx ↦ K_seq (t + idx))
    (inhomogeneousChainDist K_seq μ₀ t) 0 k
  simpa using h0.symm

private theorem tvDistVec_inhomogeneousChain_subblock {S : Type*} [Fintype S]
    (K_seq : ℕ → Matrix S S ℝ) (hK : ∀ t, IsStochasticMatrix (K_seq t))
    (π_seq : ℕ → S → ℝ) (hπ_stat : ∀ t, IsStationaryMeasure (K_seq t) (π_seq t))
    (ν : S → ℝ) (t₀ : ℕ) :
    ∀ k : ℕ, tvDistVec (inhomogeneousChainDist (fun idx ↦ K_seq (t₀ + idx)) ν k)
        (π_seq (t₀ + k)) ≤
      tvDistVec ν (π_seq t₀) +
        ∑ j ∈ Finset.range k, tvDistVec (π_seq (t₀ + j)) (π_seq (t₀ + j + 1))
  | 0 => by simp
  | k + 1 => by
    have ih := tvDistVec_inhomogeneousChain_subblock K_seq hK π_seq hπ_stat ν t₀ k
    rw [inhomogeneousChainDist_succ, Finset.sum_range_succ]
    have h_tri := tvDistVec_triangle
      (inhomogeneousChainDist (fun idx ↦ K_seq (t₀ + idx)) ν k ᵥ* K_seq (t₀ + k))
      (π_seq (t₀ + k) ᵥ* K_seq (t₀ + k)) (π_seq (t₀ + (k + 1)))
    have h_contr := (hK (t₀ + k)).tvDistVec_vecMul_le
      (inhomogeneousChainDist (fun idx ↦ K_seq (t₀ + idx)) ν k) (π_seq (t₀ + k))
    rw [(isStationaryMeasure_iff _ _).mp (hπ_stat (t₀ + k))] at h_tri h_contr
    rw [show t₀ + (k + 1) = t₀ + k + 1 by omega] at h_tri ⊢
    linarith

private theorem isStochasticMatrix_listProd_open {S : Type*} [Fintype S] [DecidableEq S] :
    ∀ {Ps : List (Matrix S S ℝ)}, (∀ P ∈ Ps, IsStochasticMatrix P) → IsStochasticMatrix Ps.prod
  | [], _ => by simpa using isStochasticMatrix_one
  | P :: Ps, hPs => by
    rw [List.prod_cons]
    exact (hPs P List.mem_cons_self).mul
      (isStochasticMatrix_listProd_open fun Q hQ ↦ hPs Q (List.mem_cons_of_mem P hQ))

/-- Total-variation convergence of systematic-sweep annealed Gibbs optimization to `gibbsDist`
under logarithmic cooling `C ≥ M * d * Δ` (`3.tex:300-316`). -/
theorem annealing_tvDist_tendsto_zero_sweep {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {Δ C : ℝ} (hC : 0 < C)
    (hΔ : IsDigitOscillationBound L_table Δ)
    (hDC : (M * digitDepth n m : ℝ) * Δ ≤ C)
    {μ₀ : DigitTable M b n m → ℝ} (hμ₀ : IsProbDist μ₀) :
    let T_seq := logCoolingTemp C
    let μ_seq := inhomogeneousChainDist (fun ℓ ↦ sweepGibbsMatrix L_table (T_seq ℓ)) μ₀
    Tendsto (fun ℓ ↦ tvDistVec (μ_seq ℓ) (gibbsDist L_table (T_seq ℓ))) atTop (nhds 0) := by
  intro T_seq μ_seq
  let N : ℕ := M * digitDepth n m
  by_cases hM : M = 0
  · subst hM
    have h_zero : ∀ ℓ, tvDistVec (μ_seq ℓ) (gibbsDist L_table (T_seq ℓ)) = 0 := fun ℓ ↦ by
      have h_sub : Subsingleton (DigitTable 0 b n m) := ⟨fun _ _ ↦ funext fun k ↦ Fin.elim0 k⟩
      have h_eq : μ_seq ℓ = gibbsDist L_table (T_seq ℓ) := by
        funext y
        have h1 := (isProbDist_inhomogeneousChainDist
          (fun t ↦ isStochasticMatrix_sweepGibbsMatrix hb L_table (T_seq t)) hμ₀ ℓ).sum_eq_one
        have h2 := (isProbDist_gibbsDist hb L_table (T_seq ℓ)).sum_eq_one
        rw [Finset.sum_eq_single y (fun z _ hz ↦ absurd (Subsingleton.elim z y) hz)
          (fun h ↦ absurd (Finset.mem_univ y) h)] at h1 h2
        exact h1.trans h2.symm
      simp [h_eq]
    simp_rw [h_zero]; exact tendsto_const_nhds
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have hΔ_nn : 0 ≤ Δ := isDigitOscillationBound_nonneg hM_pos hb hΔ
    let d (ℓ : ℕ) : ℝ := tvDistVec (μ_seq ℓ) (gibbsDist L_table (T_seq ℓ))
    let ε (ℓ : ℕ) : ℝ := Real.exp (-(((N : ℝ) * Δ) / T_seq ℓ))
    let δ (ℓ : ℕ) : ℝ := tvDistVec (gibbsDist L_table (T_seq ℓ)) (gibbsDist L_table (T_seq (ℓ + 1)))
    have h_rec : ∀ ℓ, d (ℓ + 1) ≤ (1 - ε ℓ) * d ℓ + δ ℓ := fun ℓ ↦ by
      have hT_pos : 0 < T_seq ℓ := logCoolingTemp_pos hC ℓ
      let K_ℓ := sweepGibbsMatrix L_table (T_seq ℓ)
      have hK_stoch : IsStochasticMatrix K_ℓ := isStochasticMatrix_sweepGibbsMatrix hb L_table _
      have h_stat : gibbsDist L_table (T_seq ℓ) ᵥ* K_ℓ = gibbsDist L_table (T_seq ℓ) :=
        (isStationaryMeasure_iff _ _).mp (isStationaryMeasure_sweepGibbsMatrix hb L_table _)
      have h_tri := tvDistVec_triangle (μ_seq ℓ ᵥ* K_ℓ) (gibbsDist L_table (T_seq ℓ) ᵥ* K_ℓ)
        (gibbsDist L_table (T_seq (ℓ + 1)))
      rw [h_stat] at h_tri
      have h_sum_eq : ∑ y : DigitTable M b n m, μ_seq ℓ y =
          ∑ y : DigitTable M b n m, gibbsDist L_table (T_seq ℓ) y := by
        rw [(isProbDist_inhomogeneousChainDist
          (fun t ↦ isStochasticMatrix_sweepGibbsMatrix hb L_table (T_seq t)) hμ₀ ℓ).sum_eq_one,
          (isProbDist_gibbsDist hb L_table (T_seq ℓ)).sum_eq_one]
      have h_contr := tvDistVec_vecMul_le_one_sub_card_mul hK_stoch
        (fun y y' ↦ sweepGibbsMatrix_entry_ge hb L_table hT_pos hΔ y y') h_sum_eq
      rw [card_digitTable] at h_contr
      have hb_pos_pow : (0 : ℝ) < (b : ℝ) ^ (M * digitDepth n m) := by positivity
      have h_card_mul : (((b ^ (M * digitDepth n m) : ℕ) : ℝ)) *
          (((b : ℝ) ^ (M * digitDepth n m))⁻¹ *
            Real.exp (-(((M * digitDepth n m : ℕ) : ℝ) * Δ / T_seq ℓ))) = ε ℓ := by
        dsimp only [ε, N]; push_cast
        rw [← mul_assoc, mul_inv_cancel₀ hb_pos_pow.ne', one_mul]
      rw [h_card_mul, h_stat] at h_contr
      exact h_tri.trans (add_le_add h_contr le_rfl)
    have hε_le : ∀ ℓ, ε ℓ ≤ 1 := fun ℓ ↦ Real.exp_le_one_iff.mpr (by
      have := (logCoolingTemp_pos hC ℓ).le
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg (Nat.cast_nonneg N) hΔ_nn) this))
    have h_lb : ∀ ℓ : ℕ, ((ℓ : ℝ) + 2)⁻¹ ≤ ε ℓ := fun ℓ ↦ by
      have hDC' : (N : ℝ) * Δ ≤ C := by simpa [N, Nat.cast_mul] using hDC
      exact inv_add_two_le_exp_neg_div_logCoolingTemp hC hDC' ℓ
    have hε_div : Tendsto (fun K ↦ ∑ ℓ ∈ Finset.range K, ε ℓ) atTop atTop :=
      tendsto_atTop_mono (fun K ↦ Finset.sum_le_sum fun ℓ _ ↦ h_lb ℓ)
        tendsto_sum_range_inv_add_two_atTop
    exact tendsto_zero_of_inhomogeneous_contraction (fun ℓ ↦ tvDistVec_nonneg _ _)
      (fun ℓ ↦ Real.exp_nonneg _) hε_le (fun ℓ ↦ tvDistVec_nonneg _ _) h_rec hε_div
      (summable_tvDistVec_gibbsDist hb L_table (logCoolingTemp_pos hC)
        (logCoolingTemp_antitone hC.le))

/-- Total-variation convergence of single-digit random-scan annealed Gibbs optimization to
`gibbsDist` under logarithmic cooling `C ≥ M * d * Δ` (`3.tex:300-316`). -/
theorem annealing_tvDist_tendsto_zero_randomScan {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {Δ C : ℝ} (hC : 0 < C)
    (hΔ : IsDigitOscillationBound L_table Δ)
    (hDC : (M * digitDepth n m : ℝ) * Δ ≤ C)
    {μ₀ : DigitTable M b n m → ℝ} (hμ₀ : IsProbDist μ₀) :
    let T_seq := logCoolingTemp C
    let μ_seq := inhomogeneousChainDist (fun ℓ ↦ randomScanGibbsMatrix L_table (T_seq ℓ)) μ₀
    Tendsto (fun ℓ ↦ tvDistVec (μ_seq ℓ) (gibbsDist L_table (T_seq ℓ))) atTop (nhds 0) := by
  intro T_seq μ_seq
  let N : ℕ := M * digitDepth n m
  by_cases hM : M = 0
  · subst hM
    have h_zero : ∀ ℓ, tvDistVec (μ_seq ℓ) (gibbsDist L_table (T_seq ℓ)) = 0 := fun ℓ ↦ by
      have h_sub : Subsingleton (DigitTable 0 b n m) := ⟨fun _ _ ↦ funext fun k ↦ Fin.elim0 k⟩
      have h_eq : μ_seq ℓ = gibbsDist L_table (T_seq ℓ) := by
        funext y
        have h1 := (isProbDist_inhomogeneousChainDist
          (fun t ↦ isStochasticMatrix_randomScanGibbsMatrix hb L_table (T_seq t)) hμ₀ ℓ).sum_eq_one
        have h2 := (isProbDist_gibbsDist hb L_table (T_seq ℓ)).sum_eq_one
        rw [Finset.sum_eq_single y (fun z _ hz ↦ absurd (Subsingleton.elim z y) hz)
          (fun h ↦ absurd (Finset.mem_univ y) h)] at h1 h2
        exact h1.trans h2.symm
      simp [h_eq]
    simp_rw [h_zero]; exact tendsto_const_nhds
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have hN_pos : 0 < N := mul_pos hM_pos (digitDepth_pos n m)
    have hΔ_nn : 0 ≤ Δ := isDigitOscillationBound_nonneg hM_pos hb hΔ
    let K_seq (ℓ : ℕ) := randomScanGibbsMatrix L_table (T_seq ℓ)
    have hK_stoch : ∀ ℓ, IsStochasticMatrix (K_seq ℓ) :=
      fun ℓ ↦ isStochasticMatrix_randomScanGibbsMatrix hb L_table (T_seq ℓ)
    have h_stat : ∀ ℓ, IsStationaryMeasure (K_seq ℓ) (gibbsDist L_table (T_seq ℓ)) :=
      fun ℓ ↦ isStationaryMeasure_randomScanGibbsMatrix hb L_table (T_seq ℓ)
    let d_blk (r : ℕ) : ℝ := tvDistVec (μ_seq (r * N)) (gibbsDist L_table (T_seq (r * N)))
    let ε_blk (r : ℕ) : ℝ :=
      ((N : ℝ) ^ N)⁻¹ * Real.exp (-((N : ℝ) * Δ / T_seq ((r + 1) * N)))
    let δ_blk (r : ℕ) : ℝ :=
      ∑ j ∈ Finset.range N,
        tvDistVec (gibbsDist L_table (T_seq (r * N + j)))
          (gibbsDist L_table (T_seq (r * N + j + 1)))
    have h_rec : ∀ r, d_blk (r + 1) ≤ (1 - ε_blk r) * d_blk r + δ_blk r := fun r ↦ by
      let Q_r := ((List.range N).map (fun idx ↦ K_seq (r * N + idx))).prod
      have hQ_stoch : IsStochasticMatrix Q_r := isStochasticMatrix_listProd_open fun P hP ↦ by
        rcases List.mem_map.mp hP with ⟨idx, _, rfl⟩; exact hK_stoch _
      have h_eq1 : μ_seq ((r + 1) * N) = μ_seq (r * N) ᵥ* Q_r := by
        rw [show (r + 1) * N = r * N + N by ring]; exact inhomogeneousChainDist_add K_seq μ₀ _ _
      have h_pi_err : tvDistVec (gibbsDist L_table (T_seq (r * N)) ᵥ* Q_r)
          (gibbsDist L_table (T_seq ((r + 1) * N))) ≤ δ_blk r := by
        have h_eq2 : gibbsDist L_table (T_seq (r * N)) ᵥ* Q_r =
            inhomogeneousChainDist (fun idx ↦ K_seq (r * N + idx))
              (gibbsDist L_table (T_seq (r * N))) N := by
          simpa [Q_r] using (inhomogeneousChainDist_add (fun idx ↦ K_seq (r * N + idx))
            (gibbsDist L_table (T_seq (r * N))) 0 N).symm
        rw [h_eq2, show (r + 1) * N = r * N + N by ring]
        simpa [δ_blk] using tvDistVec_inhomogeneousChain_subblock K_seq hK_stoch
          (fun t ↦ gibbsDist L_table (T_seq t)) h_stat (gibbsDist L_table (T_seq (r * N))) (r * N) N
      have h_tri := tvDistVec_triangle (μ_seq (r * N) ᵥ* Q_r)
        (gibbsDist L_table (T_seq (r * N)) ᵥ* Q_r) (gibbsDist L_table (T_seq ((r + 1) * N)))
      have h_sum_eq : ∑ y : DigitTable M b n m, μ_seq (r * N) y =
          ∑ y : DigitTable M b n m, gibbsDist L_table (T_seq (r * N)) y := by
        rw [(isProbDist_inhomogeneousChainDist hK_stoch hμ₀ (r * N)).sum_eq_one,
          (isProbDist_gibbsDist hb L_table (T_seq (r * N))).sum_eq_one]
      have h_contr := tvDistVec_vecMul_le_one_sub_card_mul hQ_stoch (fun y y' ↦
        randomScanBlock_entry_ge hM_pos hb L_table T_seq (r * N)
          (logCoolingTemp_pos hC ((r + 1) * N))
          (fun idx hidx ↦ logCoolingTemp_antitone hC.le
            (by rw [Nat.succ_mul]; exact Nat.add_le_add_left hidx.le _)) hΔ y y') h_sum_eq
      rw [card_digitTable] at h_contr
      have hb_pow_pos : (0 : ℝ) < (b : ℝ) ^ (M * digitDepth n m) := by positivity
      have h_card_mul : (((b ^ (M * digitDepth n m) : ℕ) : ℝ)) *
          ((((M * digitDepth n m * b : ℕ) : ℝ) ^ (M * digitDepth n m))⁻¹ *
            Real.exp (-(((M * digitDepth n m : ℕ) : ℝ) * Δ / T_seq ((r + 1) * N)))) =
          ε_blk r := by
        dsimp only [N, ε_blk]; push_cast
        rw [mul_pow, mul_inv, ← mul_assoc, ← mul_assoc,
          mul_right_comm ((b : ℝ) ^ (M * digitDepth n m)), mul_inv_cancel₀ hb_pow_pos.ne', one_mul]
      rw [h_card_mul] at h_contr
      dsimp only [d_blk]; rw [h_eq1]
      exact h_tri.trans (add_le_add h_contr h_pi_err)
    have hε_le : ∀ r, ε_blk r ≤ 1 := fun r ↦ by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast hN_pos)
      have h_inv_le : ((N : ℝ) ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
      have h_exp_le : Real.exp (-((N : ℝ) * Δ / T_seq ((r + 1) * N))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg (Nat.cast_nonneg N) hΔ_nn)
          (logCoolingTemp_pos hC _).le))
      exact (mul_le_mul h_inv_le h_exp_le (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h_c_pos : (0 : ℝ) < ((N : ℝ) ^ N * ((N : ℝ) + 2))⁻¹ := by positivity
    have h_lb : ∀ r : ℕ, ((N : ℝ) ^ N * ((N : ℝ) + 2))⁻¹ * ((r : ℝ) + 2)⁻¹ ≤ ε_blk r :=
      fun r ↦ by
      have hDC' : (N : ℝ) * Δ ≤ C := by simpa [N, Nat.cast_mul] using hDC
      have h_step := inv_add_two_le_exp_neg_div_logCoolingTemp hC hDC' ((r + 1) * N)
      have h_den : (((r + 1) * N : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) * ((r : ℝ) + 2) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) N]
      have h_inv : (((N : ℝ) + 2) * ((r : ℝ) + 2))⁻¹ ≤ ((((r + 1) * N : ℕ) : ℝ) + 2)⁻¹ :=
        inv_anti₀ (by positivity) h_den
      calc ((N : ℝ) ^ N * ((N : ℝ) + 2))⁻¹ * ((r : ℝ) + 2)⁻¹
          = ((N : ℝ) ^ N)⁻¹ * (((N : ℝ) + 2) * ((r : ℝ) + 2))⁻¹ := by
              rw [mul_inv, mul_assoc, ← mul_inv]
        _ ≤ ((N : ℝ) ^ N)⁻¹ * Real.exp (-((N : ℝ) * Δ / T_seq ((r + 1) * N))) :=
            mul_le_mul_of_nonneg_left (h_inv.trans h_step) (by positivity)
    have hε_div : Tendsto (fun K ↦ ∑ r ∈ Finset.range K, ε_blk r) atTop atTop := by
      refine tendsto_atTop_mono (fun K ↦ Finset.sum_le_sum fun r _ ↦ h_lb r) ?_
      simp_rw [← Finset.mul_sum]
      exact tendsto_sum_range_inv_add_two_atTop.const_mul_atTop h_c_pos
    have hδ_sum : Summable δ_blk := by
      refine summable_of_sum_range_le (c := (b : ℝ) ^ (M * digitDepth n m))
        (fun r ↦ Finset.sum_nonneg fun _ _ ↦ tvDistVec_nonneg _ _) fun K ↦ ?_
      have h_eq : ∑ r ∈ Finset.range K, δ_blk r =
          ∑ t ∈ Finset.range (K * N),
            tvDistVec (gibbsDist L_table (T_seq t)) (gibbsDist L_table (T_seq (t + 1))) := by
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
      rw [h_eq]
      exact sum_tvDistVec_gibbsDist_le hb L_table (logCoolingTemp_pos hC)
        (logCoolingTemp_antitone hC.le) (K * N)
    have h_blk_tend : Tendsto d_blk atTop (nhds 0) :=
      tendsto_zero_of_inhomogeneous_contraction (fun _ ↦ tvDistVec_nonneg _ _)
        (fun _ ↦ by positivity) hε_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ tvDistVec_nonneg _ _)
        h_rec hε_div hδ_sum
    have hδ_zero : Tendsto δ_blk atTop (nhds 0) := hδ_sum.tendsto_atTop_zero
    have h_div_tend : Tendsto (fun ℓ : ℕ ↦ ℓ / N) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun K ↦
        ⟨K * N, fun ℓ hℓ ↦ (Nat.le_div_iff_mul_le hN_pos).mpr hℓ⟩
    have h_ub_tend : Tendsto (fun ℓ : ℕ ↦ d_blk (ℓ / N) + δ_blk (ℓ / N)) atTop (nhds 0) := by
      simpa using (h_blk_tend.comp h_div_tend).add (hδ_zero.comp h_div_tend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_ub_tend
      (fun ℓ ↦ tvDistVec_nonneg _ _) fun ℓ ↦ ?_
    let r := ℓ / N
    let rem := ℓ % N
    have hℓ_eq : ℓ = r * N + rem := (Nat.div_add_mod' ℓ N).symm
    have h_rem_lt : rem < N := Nat.mod_lt ℓ hN_pos
    have h_sub := tvDistVec_inhomogeneousChain_subblock K_seq hK_stoch
      (fun t ↦ gibbsDist L_table (T_seq t)) h_stat (μ_seq (r * N)) (r * N) rem
    have h_shift : μ_seq (r * N + rem) =
        inhomogeneousChainDist (fun idx ↦ K_seq (r * N + idx)) (μ_seq (r * N)) rem :=
      inhomogeneousChainDist_shift K_seq μ₀ (r * N) rem
    conv_lhs => rw [hℓ_eq, h_shift]
    have h_sum_le : ∑ j ∈ Finset.range rem, tvDistVec (gibbsDist L_table (T_seq (r * N + j)))
        (gibbsDist L_table (T_seq (r * N + j + 1))) ≤ δ_blk r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h_rem_lt.le)
        fun _ _ _ ↦ tvDistVec_nonneg _ _
    exact h_sub.trans (add_le_add le_rfl h_sum_le)

/-- Probability mass of the `ε`-sublevel set `{y | L(y) ≤ m_star + ε}` under distribution `μ`. -/
noncomputable def sublevelMass {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ)
    (m_star ε : ℝ) (μ : DigitTable M b n m → ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun z ↦ L_table z ≤ m_star + ε), μ y

theorem sublevelMass_def {M b n m : ℕ} (L_table : DigitTable M b n m → ℝ)
    (m_star ε : ℝ) (μ : DigitTable M b n m → ℝ) :
    sublevelMass L_table m_star ε μ =
      ∑ y ∈ Finset.univ.filter (fun z ↦ L_table z ≤ m_star + ε), μ y := by rfl

private theorem sublevelMass_tendsto_one_of_tvDist {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {μ_seq : ℕ → DigitTable M b n m → ℝ} (hμ_prob : ∀ ℓ, IsProbDist (μ_seq ℓ))
    (h_tv : Tendsto (fun ℓ ↦ tvDistVec (μ_seq ℓ) (gibbsDist L_table (logCoolingTemp C ℓ)))
      atTop (nhds 0)) :
    let m_star := (Finset.univ : Finset (DigitTable M b n m)).inf'
      (Finset.univ_nonempty_iff.mpr (nonempty_digitTable hb)) L_table
    Tendsto (fun ℓ ↦ sublevelMass L_table m_star ε (μ_seq ℓ)) atTop (nhds 1) := by
  have := nonempty_digitTable (M := M) (b := b) (n := n) (m := m) hb
  dsimp only
  set m_star := (Finset.univ : Finset (DigitTable M b n m)).inf'
    (Finset.univ_nonempty_iff.mpr (nonempty_digitTable hb)) L_table
  let S_hi := Finset.univ.filter (fun z : DigitTable M b n m ↦ m_star + ε < L_table z)
  have h_gibbs_tail : Tendsto (fun ℓ ↦
      ((b : ℝ) ^ (M * digitDepth n m)) * Real.exp (-(ε / logCoolingTemp C ℓ))) atTop (nhds 0) := by
    have h_exp : Tendsto (fun ℓ ↦ Real.exp (-(ε / logCoolingTemp C ℓ))) atTop (nhds 0) := by
      have h_neg : Tendsto (fun ℓ ↦ -(ε / logCoolingTemp C ℓ)) atTop atBot := by
        simp_rw [logCoolingTemp_def, div_div_eq_mul_div]
        have h_log : Tendsto (fun ℓ : ℕ ↦ Real.log ((ℓ : ℝ) + 2)) atTop atTop :=
          Real.tendsto_log_atTop.comp
            (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
        exact Filter.tendsto_neg_atTop_atBot.comp
          ((h_log.const_mul_atTop hε).atTop_div_const hC)
      exact Real.tendsto_exp_atBot.comp h_neg
    simpa using h_exp.const_mul ((b : ℝ) ^ (M * digitDepth n m))
  have h_diff_tend :
      Tendsto (fun ℓ ↦ 1 - sublevelMass L_table m_star ε (μ_seq ℓ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h_gibbs_tail.add h_tv) (fun ℓ ↦ sub_nonneg.mpr ?_) (fun ℓ ↦ ?_)
    · rw [sublevelMass_def, ← (hμ_prob ℓ).sum_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ (hμ_prob ℓ).nonneg _
    · have h_comp : (Finset.univ.filter (fun z : DigitTable M b n m ↦ L_table z ≤ m_star + ε))ᶜ =
          S_hi := by ext z; simp [S_hi, not_le]
      have h_one : 1 - sublevelMass L_table m_star ε (μ_seq ℓ) = ∑ y ∈ S_hi, μ_seq ℓ y := by
        rw [sublevelMass_def, ← (hμ_prob ℓ).sum_eq_one, ← h_comp,
          ← Finset.sum_add_sum_compl (Finset.univ.filter (fun z ↦ L_table z ≤ m_star + ε))
            (μ_seq ℓ)]
        ring
      rw [h_one]
      have h_sum_eq : ∑ y : DigitTable M b n m, μ_seq ℓ y =
          ∑ y : DigitTable M b n m, gibbsDist L_table (logCoolingTemp C ℓ) y := by
        rw [(hμ_prob ℓ).sum_eq_one,
          (isProbDist_gibbsDist hb L_table (logCoolingTemp C ℓ)).sum_eq_one]
      have h_tv_diff := le_trans (le_abs_self _) (abs_sum_sub_le_tvDistVec h_sum_eq S_hi)
      rw [Finset.sum_sub_distrib] at h_tv_diff
      have h_tail := sum_gibbsDist_sublevel_complement_le hb L_table (logCoolingTemp_pos hC ℓ) ε
      linarith
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_diff_tend

/-- Theorem 4 (`thm:annealing_global_convergence`, `3.tex:300-316`), systematic-sweep form: for
any `ε > 0`, `P(L(y^{(ℓ)}) ≤ min L + ε) → 1` under `logCoolingTemp C` (`C ≥ M * d * Δ`). -/
theorem annealing_global_convergence_sweep {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {Δ C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hΔ : IsDigitOscillationBound L_table Δ) (hDC : (M * digitDepth n m : ℝ) * Δ ≤ C)
    {μ₀ : DigitTable M b n m → ℝ} (hμ₀ : IsProbDist μ₀) :
    let m_star := (Finset.univ : Finset (DigitTable M b n m)).inf'
      (Finset.univ_nonempty_iff.mpr (nonempty_digitTable hb)) L_table
    let μ_seq := inhomogeneousChainDist (fun ℓ ↦ sweepGibbsMatrix L_table (logCoolingTemp C ℓ)) μ₀
    Tendsto (fun ℓ ↦ sublevelMass L_table m_star ε (μ_seq ℓ)) atTop (nhds 1) :=
  sublevelMass_tendsto_one_of_tvDist hb L_table hC hε
    (isProbDist_inhomogeneousChainDist
      (fun _ ↦ isStochasticMatrix_sweepGibbsMatrix hb L_table _) hμ₀)
    (annealing_tvDist_tendsto_zero_sweep hb L_table hC hΔ hDC hμ₀)

/-- Theorem 4 (`thm:annealing_global_convergence`, `3.tex:300-316`), random-scan single-digit
form: for any `ε > 0`, `P(L(y^{(ℓ)}) ≤ min L + ε) → 1` under `logCoolingTemp C`
(`C ≥ M * d * Δ`). -/
theorem annealing_global_convergence_randomScan {M b n m : ℕ} (hb : 0 < b)
    (L_table : DigitTable M b n m → ℝ) {Δ C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hΔ : IsDigitOscillationBound L_table Δ) (hDC : (M * digitDepth n m : ℝ) * Δ ≤ C)
    {μ₀ : DigitTable M b n m → ℝ} (hμ₀ : IsProbDist μ₀) :
    let m_star := (Finset.univ : Finset (DigitTable M b n m)).inf'
      (Finset.univ_nonempty_iff.mpr (nonempty_digitTable hb)) L_table
    let μ_seq := inhomogeneousChainDist
      (fun ℓ ↦ randomScanGibbsMatrix L_table (logCoolingTemp C ℓ)) μ₀
    Tendsto (fun ℓ ↦ sublevelMass L_table m_star ε (μ_seq ℓ)) atTop (nhds 1) :=
  sublevelMass_tendsto_one_of_tvDist hb L_table hC hε
    (isProbDist_inhomogeneousChainDist
      (fun _ ↦ isStochasticMatrix_randomScanGibbsMatrix hb L_table _) hμ₀)
    (annealing_tvDist_tendsto_zero_randomScan hb L_table hC hΔ hDC hμ₀)

/-- Theorem 4 (`thm:annealing_global_convergence`, `3.tex:300-316`) specialized to the regularized
forward-error loss `L(y) = ‖F(y) - x‖² + λ R(y)` on `segmentedSpace M b n m`. -/
theorem annealing_global_convergence_regularizedLoss {M L b n m : ℕ} (hb : 0 < b)
    (F : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin L)) (R : EuclideanSpace ℝ (Fin M) → ℝ) (lam : ℝ)
    {Δ C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hΔ : IsDigitOscillationBound
      (fun y : DigitTable M b n m ↦ regularizedLoss (forwardError F x) R lam (evalTable M b n m y))
      Δ)
    (hDC : (M * digitDepth n m : ℝ) * Δ ≤ C) {μ₀ : DigitTable M b n m → ℝ} (hμ₀ : IsProbDist μ₀) :
    let L_table : DigitTable M b n m → ℝ :=
      fun y ↦ regularizedLoss (forwardError F x) R lam (evalTable M b n m y)
    let m_star := (Finset.univ : Finset (DigitTable M b n m)).inf'
      (Finset.univ_nonempty_iff.mpr (nonempty_digitTable hb)) L_table
    Tendsto (fun ℓ ↦ sublevelMass L_table m_star ε (inhomogeneousChainDist
      (fun t ↦ sweepGibbsMatrix L_table (logCoolingTemp C t)) μ₀ ℓ)) atTop (nhds 1) ∧
    Tendsto (fun ℓ ↦ sublevelMass L_table m_star ε (inhomogeneousChainDist
      (fun t ↦ randomScanGibbsMatrix L_table (logCoolingTemp C t)) μ₀ ℓ)) atTop (nhds 1) :=
  ⟨annealing_global_convergence_sweep hb _ hC hε hΔ hDC hμ₀,
   annealing_global_convergence_randomScan hb _ hC hε hΔ hDC hμ₀⟩

/-! ### 3. Small-Constant Cooling Failure Counterexample (`3.tex:302`) -/

private theorem abs_min_sub_min_le_max (a b c d : ℝ) :
    |min a b - min c d| ≤ max |a - c| |b - d| := by
  have h1 : min a b - min c d ≤ max |a - c| |b - d| := by
    rcases le_total c d with hcd | hdc
    · rw [min_eq_left hcd]
      exact le_trans (sub_le_sub_right (min_le_left a b) c)
        ((le_abs_self _).trans (le_max_left _ _))
    · rw [min_eq_right hdc]
      exact le_trans (sub_le_sub_right (min_le_right a b) d)
        ((le_abs_self _).trans (le_max_right _ _))
  have h2 : min c d - min a b ≤ max |a - c| |b - d| := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab]
      exact le_trans (sub_le_sub_right (min_le_left c d) a)
        ((abs_sub_comm a c ▸ le_abs_self (c - a)).trans (le_max_left _ _))
    · rw [min_eq_right hba]
      exact le_trans (sub_le_sub_right (min_le_right c d) b)
        ((abs_sub_comm b d ▸ le_abs_self (d - b)).trans (le_max_right _ _))
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

private theorem abs_max_sub_max_le_max (a b c d : ℝ) :
    |max a b - max c d| ≤ max |a - c| |b - d| := by
  have h1 : max a b - max c d ≤ max |a - c| |b - d| := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      exact le_trans (sub_le_sub_left (le_max_right c d) b)
        ((le_abs_self _).trans (le_max_right _ _))
    · rw [max_eq_left hba]
      exact le_trans (sub_le_sub_left (le_max_left c d) a)
        ((le_abs_self _).trans (le_max_left _ _))
  have h2 : max c d - max a b ≤ max |a - c| |b - d| := by
    rcases le_total c d with hcd | hdc
    · rw [max_eq_right hcd]
      exact le_trans (sub_le_sub_left (le_max_right a b) d)
        ((abs_sub_comm b d ▸ le_abs_self (d - b)).trans (le_max_right _ _))
    · rw [max_eq_left hdc]
      exact le_trans (sub_le_sub_left (le_max_left a b) c)
        ((abs_sub_comm a c ▸ le_abs_self (c - a)).trans (le_max_left _ _))
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

private theorem sum_inv_pow_eight_le (K : ℕ) :
    ∑ ℓ ∈ Finset.range K, (((ℓ : ℝ) + 2) ^ 8)⁻¹ ≤ 1 / 64 := by
  have h_term : ∀ ℓ : ℕ, (((ℓ : ℝ) + 2) ^ 8)⁻¹ ≤
      (1 / 64 : ℝ) * (((ℓ : ℝ) + 1)⁻¹ - ((ℓ : ℝ) + 2)⁻¹) := fun ℓ ↦ by
    have h1 : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (ℓ : ℝ) + 2 := by positivity
    have h_eq : (1 / 64 : ℝ) * (((ℓ : ℝ) + 1)⁻¹ - ((ℓ : ℝ) + 2)⁻¹) =
        (64 * ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2))⁻¹ := by
      field_simp [h1.ne', h2.ne']; ring
    rw [h_eq]
    refine inv_anti₀ (by positivity) ?_
    have h_pow6 : (64 : ℝ) ≤ ((ℓ : ℝ) + 2) ^ 6 := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
      calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ ((ℓ : ℝ) + 2) ^ 6 := pow_le_pow_left₀ (by norm_num) this 6
    have h_mul2 : ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) ≤ ((ℓ : ℝ) + 2) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h2.le
    calc 64 * ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)
        = 64 * (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) := by ring
      _ ≤ ((ℓ : ℝ) + 2) ^ 6 * ((ℓ : ℝ) + 2) ^ 2 :=
          mul_le_mul h_pow6 h_mul2 (by positivity) (by positivity)
      _ = ((ℓ : ℝ) + 2) ^ 8 := by ring
  calc ∑ ℓ ∈ Finset.range K, (((ℓ : ℝ) + 2) ^ 8)⁻¹
      ≤ ∑ ℓ ∈ Finset.range K, (1 / 64 : ℝ) * (((ℓ : ℝ) + 1)⁻¹ - ((ℓ : ℝ) + 2)⁻¹) :=
        Finset.sum_le_sum fun ℓ _ ↦ h_term ℓ
    _ = (1 / 64 : ℝ) * ∑ ℓ ∈ Finset.range K, (((ℓ : ℝ) + 1)⁻¹ - ((ℓ : ℝ) + 2)⁻¹) := by
        rw [← Finset.mul_sum]
    _ = (1 / 64 : ℝ) * (1 - ((K : ℝ) + 1)⁻¹) := by
        have h_tel := Finset.sum_range_sub' (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) K
        simp only [Nat.cast_add, Nat.cast_one, add_assoc] at h_tel
        norm_num at h_tel
        rw [Finset.sum_sub_distrib, h_tel]
    _ ≤ 1 / 64 := by
        have : (0 : ℝ) ≤ ((K : ℝ) + 1)⁻¹ := by positivity
        linarith

private theorem exp_neg_eight_div_logCoolingTemp (ℓ : ℕ) :
    Real.exp (-(8 / logCoolingTemp 1 ℓ)) = (((ℓ : ℝ) + 2) ^ 8)⁻¹ := by
  have hx : (0 : ℝ) < (ℓ : ℝ) + 2 := by positivity
  have hlog : Real.log ((ℓ : ℝ) + 2) ≠ 0 :=
    (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])).ne'
  rw [logCoolingTemp_def, show -(8 / (1 / Real.log ((ℓ : ℝ) + 2))) =
    ((8 : ℕ) : ℝ) * (-Real.log ((ℓ : ℝ) + 2)) by field_simp [hlog]; ring,
    Real.exp_nat_mul, Real.exp_neg, Real.exp_log hx, inv_pow]

/-- Counterexample (`3.tex:302`, Theorem 4): when `C = 1` does not
exceed the barrier scale (even with a globally `3`-Lipschitz forward model on `M = 1, b = 2,
n = 1, m = 0`), both random-scan and sweep chains under `logCoolingTemp 1` retain mass at the
optimal state `y₁₁` bounded by `1/64` and `1/32` respectively for all `ℓ`, so neither converges in
probability to the global minimum. -/
theorem annealing_small_constant_not_convergent_counterexample :
    let g : ℝ → ℝ := fun v ↦ min 3 (min (max 1 (1 + 2 * v)) (max 0 (9 - 3 * v)))
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun v ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ g (v 0))
    let L_table : DigitTable 1 2 1 0 → ℝ :=
      fun y ↦ forwardError F 0 (evalTable 1 2 1 0 y)
    let i₁ : ↥(digitIndices 1 0) := ⟨1, by rw [mem_digitIndices]; omega⟩
    let i₀ : ↥(digitIndices 1 0) := ⟨0, by rw [mem_digitIndices]; omega⟩
    let y₀₀ : DigitTable 1 2 1 0 := fun _ _ ↦ 0
    let y₁₁ : DigitTable 1 2 1 0 := perturbDigit (0, i₀) 1 (perturbDigit (0, i₁) 1 y₀₀)
    let μ₀ : DigitTable 1 2 1 0 → ℝ := fun y ↦ if y = y₀₀ then 1 else 0
    let m_star := (Finset.univ : Finset (DigitTable 1 2 1 0)).inf'
      (Finset.univ_nonempty_iff.mpr (nonempty_digitTable (M := 1) (b := 2) (n := 1) (m := 0)
        (by decide))) L_table
    (∀ u v : EuclideanSpace ℝ (Fin 1), ‖F u - F v‖ ≤ 3 * ‖u - v‖) ∧
      IsProbDist μ₀ ∧ m_star = 0 ∧ L_table y₀₀ = 1 ∧ L_table y₁₁ = 0 ∧
      (∀ ℓ : ℕ, sublevelMass L_table m_star (1 / 2) (inhomogeneousChainDist
        (fun t ↦ randomScanGibbsMatrix L_table (logCoolingTemp 1 t)) μ₀ ℓ) ≤ 1 / 64) ∧
      (∀ ℓ : ℕ, sublevelMass L_table m_star (1 / 2) (inhomogeneousChainDist
        (fun t ↦ sweepGibbsMatrix L_table (logCoolingTemp 1 t)) μ₀ ℓ) ≤ 1 / 32) ∧
      ¬ Tendsto (fun ℓ ↦ sublevelMass L_table m_star (1 / 2) (inhomogeneousChainDist
        (fun t ↦ randomScanGibbsMatrix L_table (logCoolingTemp 1 t)) μ₀ ℓ)) atTop (nhds 1) ∧
      ¬ Tendsto (fun ℓ ↦ sublevelMass L_table m_star (1 / 2) (inhomogeneousChainDist
        (fun t ↦ sweepGibbsMatrix L_table (logCoolingTemp 1 t)) μ₀ ℓ)) atTop (nhds 1) := by
  intro g F L_table i₁ i₀ y₀₀ y₁₁ μ₀ m_star
  let y₁₀ : DigitTable 1 2 1 0 := perturbDigit (0, i₁) 1 y₀₀
  let y₀₁ : DigitTable 1 2 1 0 := perturbDigit (0, i₀) 1 y₀₀
  have h_ne_i : i₀ ≠ i₁ := fun h ↦ by have := congr_arg Subtype.val h; norm_num [i₀, i₁] at this
  have h_cases_i : ∀ j : ↥(digitIndices 1 0), j = i₁ ∨ j = i₀ := fun j ↦ by
    rcases j with ⟨z, hz⟩; rw [mem_digitIndices] at hz
    rcases (by omega : z = 1 ∨ z = 0) with rfl | rfl
    · left; exact Subtype.ext rfl
    · right; exact Subtype.ext rfl
  have h_cases_y : ∀ y : DigitTable 1 2 1 0,
      y = y₀₀ ∨ y = y₀₁ ∨ y = y₁₀ ∨ y = y₁₁ := fun y ↦ by
    have hfin : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by fin_cases j <;> simp
    rcases hfin (y 0 i₁) with h1 | h1 <;> rcases hfin (y 0 i₀) with h0 | h0
    · left; funext k j; fin_cases k; rcases h_cases_i j with rfl | rfl <;>
        simp [y₀₀, h1, h0]
    · right; left; funext k j; fin_cases k; rcases h_cases_i j with rfl | rfl <;>
        simp [y₀₁, y₀₀, perturbDigit_apply, h_ne_i.symm, h1, h0]
    · right; right; left; funext k j; fin_cases k; rcases h_cases_i j with rfl | rfl <;>
        simp [y₁₀, y₀₀, perturbDigit_apply, h_ne_i, h1, h0]
    · right; right; right; funext k j; fin_cases k; rcases h_cases_i j with rfl | rfl <;>
        simp [y₁₁, y₀₀, perturbDigit_apply, h_ne_i.symm, h1, h0]
  have h_lip : ∀ u v : EuclideanSpace ℝ (Fin 1), ‖F u - F v‖ ≤ 3 * ‖u - v‖ := fun u v ↦ by
    have h_norm_F : ‖F u - F v‖ = |g (u 0) - g (v 0)| := by
      rw [EuclideanSpace.norm_eq]; simp [F, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have h_norm_uv : ‖u - v‖ = |u 0 - v 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have ha : |max 1 (1 + 2 * u 0) - max 1 (1 + 2 * v 0)| ≤ 3 * |u 0 - v 0| := by
      refine (abs_max_sub_max_le_max 1 (1 + 2 * u 0) 1 (1 + 2 * v 0)).trans ?_
      rw [sub_self, abs_zero]
      exact max_le (by positivity) (by
        rw [show 1 + 2 * u 0 - (1 + 2 * v 0) = 2 * (u 0 - v 0) by ring, abs_mul]
        norm_num; linarith [abs_nonneg (u 0 - v 0)])
    have hb_lip : |max 0 (9 - 3 * u 0) - max 0 (9 - 3 * v 0)| ≤ 3 * |u 0 - v 0| := by
      refine (abs_max_sub_max_le_max 0 (9 - 3 * u 0) 0 (9 - 3 * v 0)).trans ?_
      rw [sub_self, abs_zero]
      exact max_le (by positivity) (by
        rw [show 9 - 3 * u 0 - (9 - 3 * v 0) = -3 * (u 0 - v 0) by ring, abs_mul]
        norm_num)
    have h_g : |g (u 0) - g (v 0)| ≤ 3 * |u 0 - v 0| := by
      refine (abs_min_sub_min_le_max 3 _ 3 _).trans ?_
      rw [sub_self, abs_zero]
      exact max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ha hb_lip))
    rw [h_norm_F, h_norm_uv]; exact h_g
  have h_eval (y : DigitTable 1 2 1 0) :
      evalTable 1 2 1 0 y 0 = 2 * ((y 0 i₁).1 : ℝ) + ((y 0 i₀).1 : ℝ) := by
    have h_set : digitIndices 1 0 = ({0, 1} : Finset ℤ) := by
      ext z; simp only [mem_digitIndices, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [evalTable_def, vecDigitEval_apply, scalarDigitEval_def, h_set, Finset.sum_pair (by decide)]
    have hi0 : (0 : ℤ) ∈ digitIndices 1 0 := zero_mem_digitIndices 1 0
    have hi1 : (1 : ℤ) ∈ digitIndices 1 0 := by rw [mem_digitIndices]; omega
    rw [toVecDigits_apply_mem y 0 hi0, toVecDigits_apply_mem y 0 hi1]
    have heq0 : (⟨0, hi0⟩ : ↥(digitIndices 1 0)) = i₀ := Subtype.ext rfl
    have heq1 : (⟨1, hi1⟩ : ↥(digitIndices 1 0)) = i₁ := Subtype.ext rfl
    rw [heq0, heq1]; norm_num; ring
  have hL_eval (y : DigitTable 1 2 1 0) : L_table y = (g (evalTable 1 2 1 0 y 0)) ^ 2 := by
    dsimp [L_table]; rw [forwardError_def, sub_zero, EuclideanSpace.norm_sq_eq]
    simp [F, Real.norm_eq_abs, sq_abs]
  have hL₀₀ : L_table y₀₀ = 1 := by rw [hL_eval, h_eval]; simp [y₀₀, g]
  have hL₀₁ : L_table y₀₁ = 9 := by
    rw [hL_eval, h_eval]; simp [y₀₁, y₀₀, perturbDigit_apply, h_ne_i.symm, g]; norm_num
  have hL₁₀ : L_table y₁₀ = 9 := by
    rw [hL_eval, h_eval]; simp [y₁₀, y₀₀, perturbDigit_apply, h_ne_i, g]; norm_num
  have hL₁₁ : L_table y₁₁ = 0 := by
    rw [hL_eval, h_eval]; simp [y₁₁, y₀₀, perturbDigit_apply, h_ne_i.symm, g]; norm_num
  have hm_star : m_star = 0 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun y _ ↦ ?_)
    · rw [← hL₁₁]; exact Finset.inf'_le _ (Finset.mem_univ y₁₁)
    · rcases h_cases_y y with rfl | rfl | rfl | rfl <;>
        simp [hL₀₀, hL₀₁, hL₁₀, hL₁₁]
  have h_filter : Finset.univ.filter (fun z : DigitTable 1 2 1 0 ↦ L_table z ≤ m_star + 1 / 2) =
      {y₁₁} := by
    ext y; rw [Finset.mem_filter, Finset.mem_singleton, hm_star, zero_add]
    refine ⟨fun ⟨_, hy⟩ ↦ ?_, fun h ↦ ⟨Finset.mem_univ _, by rw [h, hL₁₁]; norm_num⟩⟩
    rcases h_cases_y y with rfl | rfl | rfl | rfl
    · rw [hL₀₀] at hy; norm_num at hy
    · rw [hL₀₁] at hy; norm_num at hy
    · rw [hL₁₀] at hy; norm_num at hy
    · rfl
  have h_ne_01 : y₀₀ ≠ y₁₁ := fun h ↦ by
    have := congr_arg (fun z : DigitTable 1 2 1 0 ↦ (z 0 i₀).1) h
    simp [y₀₀, y₁₁, perturbDigit_apply] at this
  have hμ₀_prob : IsProbDist μ₀ :=
    isProbDist_iff.mpr ⟨fun y ↦ by dsimp [μ₀]; split_ifs <;> norm_num, by simp [μ₀]⟩
  have hK_diag : ∀ (T : ℝ) (_hT : 0 < T) (c : Fin 1 × ↥(digitIndices 1 0)),
      singleCoordGibbsMatrix L_table T c y₀₀ y₀₀ = 1 / (1 + Real.exp (-(8 / T))) := fun T hT c ↦ by
    have hc : c = (0, i₁) ∨ c = (0, i₀) := by
      rcases c with ⟨k, i⟩; fin_cases k; rcases h_cases_i i with rfl | rfl <;> simp
    have h_self : y₀₀ = perturbDigit c 0 y₀₀ := by
      funext k j; fin_cases k; rcases hc with rfl | rfl <;> simp [y₀₀, perturbDigit_apply]
    have h_l1 : L_table (perturbDigit c 1 y₀₀) = 9 := by
      rcases hc with rfl | rfl
      · exact hL₁₀
      · exact hL₀₁
    have h_l0 : L_table (perturbDigit c 0 y₀₀) = 1 := by rw [← h_self, hL₀₀]
    conv_lhs => rhs; rw [h_self]
    rw [singleCoordGibbsMatrix_perturbDigit]
    rw [annealedDigitProb_def, Finset.softmax_apply, Fin.sum_univ_two]
    change Real.exp (-(L_table (perturbDigit c 0 y₀₀) / T)) /
        (Real.exp (-(L_table (perturbDigit c 0 y₀₀) / T)) +
          Real.exp (-(L_table (perturbDigit c 1 y₀₀) / T))) = _
    rw [h_l0, h_l1]
    have h_exp : Real.exp (-(9 / T)) = Real.exp (-(1 / T)) * Real.exp (-(8 / T)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h_exp, ← mul_one_add (Real.exp (-(1 / T))),
      div_mul_eq_div_div, div_self (Real.exp_ne_zero _)]
  have h_sched_cases : digitCoordSchedule 1 1 0 = [(0, i₁), (0, i₀)] ∨
      digitCoordSchedule 1 1 0 = [(0, i₀), (0, i₁)] := by
    have h_len : (digitCoordSchedule 1 1 0).length = 2 := by
      rw [length_digitCoordSchedule, digitDepth_def]
    have h_nd : (digitCoordSchedule 1 1 0).Nodup := digitCoordSchedule_nodup 1 1 0
    rcases hx : digitCoordSchedule 1 1 0 with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩
    · simp [hx] at h_len
    · simp [hx] at h_len
    · rw [hx] at h_nd
      have h_ne : a ≠ b := by
        simp only [List.nodup_cons, List.mem_singleton] at h_nd; exact h_nd.1
      have h_eq : ∀ p : Fin 1 × ↥(digitIndices 1 0), p = (0, i₁) ∨ p = (0, i₀) := fun ⟨k, j⟩ ↦ by
        fin_cases k; rcases h_cases_i j with rfl | rfl <;> simp
      rcases h_eq a with rfl | rfl <;> rcases h_eq b with rfl | rfl
      · exact absurd rfl h_ne
      · left; rfl
      · right; rfl
      · exact absurd rfl h_ne
    · simp [hx] at h_len
  have h_one_sub_K : ∀ T : ℝ, 0 < T → ∀ c : Fin 1 × ↥(digitIndices 1 0),
      1 - singleCoordGibbsMatrix L_table T c y₀₀ y₀₀ ≤ Real.exp (-(8 / T)) := fun T hT c ↦ by
    have h_pos_den : 0 < 1 + Real.exp (-(8 / T)) := by positivity
    rw [hK_diag T hT c, one_sub_div h_pos_den.ne', add_sub_cancel_left, div_le_iff₀ h_pos_den]
    nlinarith [Real.exp_nonneg (-(8 / T))]
  have h_rs_diag : ∀ T : ℝ, 0 < T →
      1 - randomScanGibbsMatrix L_table T y₀₀ y₀₀ ≤ Real.exp (-(8 / T)) := fun T hT ↦ by
    rw [randomScanGibbsMatrix_of_pos (by decide), Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Nat.cast_one, one_mul, show (digitDepth 1 0 : ℝ) = 2 by rw [digitDepth_def]; norm_num]
    have h_sum_2 : ∑ c : Fin 1 × ↥(digitIndices 1 0),
        singleCoordGibbsMatrix L_table T c y₀₀ y₀₀ =
        singleCoordGibbsMatrix L_table T (0, i₁) y₀₀ y₀₀ +
          singleCoordGibbsMatrix L_table T (0, i₀) y₀₀ y₀₀ := by
      have hu : (Finset.univ : Finset (Fin 1 × ↥(digitIndices 1 0))) = {(0, i₁), (0, i₀)} := by
        ext ⟨k, i⟩; fin_cases k; rcases h_cases_i i with rfl | rfl <;> simp
      rw [hu, Finset.sum_pair (fun h ↦ h_ne_i.symm (Prod.ext_iff.mp h).2)]
    rw [h_sum_2]; linarith [h_one_sub_K T hT (0, i₁), h_one_sub_K T hT (0, i₀)]
  have h_sw_diag : ∀ T : ℝ, 0 < T →
      1 - sweepGibbsMatrix L_table T y₀₀ y₀₀ ≤ 2 * Real.exp (-(8 / T)) := fun T hT ↦ by
    have h_pair : ∀ c₁ c₂ : Fin 1 × ↥(digitIndices 1 0), c₁ ≠ c₂ →
        1 - (singleCoordGibbsMatrix L_table T c₁ * singleCoordGibbsMatrix L_table T c₂) y₀₀ y₀₀ ≤
          2 * Real.exp (-(8 / T)) := fun c₁ c₂ hcne ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single y₀₀ (fun w _ hw ↦ by
          rw [singleCoordGibbsMatrix_apply, singleCoordGibbsMatrix_apply]
          split_ifs with h1 h2
          · exfalso; apply hw; funext k j
            obtain rfl : k = 0 := Fin.eq_zero k
            have h_all : ∀ x : Fin 1 × ↥(digitIndices 1 0), x = c₁ ∨ x = c₂ := fun ⟨k', j'⟩ ↦ by
              obtain rfl : k' = 0 := Fin.eq_zero k'
              have hc1 : c₁ = (0, i₁) ∨ c₁ = (0, i₀) := by
                rcases c₁ with ⟨k₁, j₁⟩; obtain rfl : k₁ = 0 := Fin.eq_zero k₁
                rcases h_cases_i j₁ with rfl | rfl <;> simp
              have hc2 : c₂ = (0, i₁) ∨ c₂ = (0, i₀) := by
                rcases c₂ with ⟨k₂, j₂⟩; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
                rcases h_cases_i j₂ with rfl | rfl <;> simp
              rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
              · exact absurd rfl hcne
              · rcases h_cases_i j' with rfl | rfl <;> simp
              · rcases h_cases_i j' with rfl | rfl <;> simp
              · exact absurd rfl hcne
            rcases h_all (0, j) with h_eq | h_eq
            · have := (h2 c₁ hcne).symm; simp only [← h_eq] at this; exact this
            · have := h1 c₂ hcne.symm; simp only [← h_eq] at this; exact this
          all_goals ring) (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hK1_le : singleCoordGibbsMatrix L_table T c₁ y₀₀ y₀₀ ≤ 1 := by
        rw [hK_diag T hT c₁]
        exact div_le_one_of_le₀ (by linarith [Real.exp_nonneg (-(8 / T))]) (by positivity)
      have hK2_le : singleCoordGibbsMatrix L_table T c₂ y₀₀ y₀₀ ≤ 1 := by
        rw [hK_diag T hT c₂]
        exact div_le_one_of_le₀ (by linarith [Real.exp_nonneg (-(8 / T))]) (by positivity)
      have h_step : 1 - singleCoordGibbsMatrix L_table T c₁ y₀₀ y₀₀ *
          singleCoordGibbsMatrix L_table T c₂ y₀₀ y₀₀ ≤
          (1 - singleCoordGibbsMatrix L_table T c₁ y₀₀ y₀₀) +
            (1 - singleCoordGibbsMatrix L_table T c₂ y₀₀ y₀₀) := by
        nlinarith [sub_nonneg.mpr hK1_le, sub_nonneg.mpr hK2_le]
      linarith [h_one_sub_K T hT c₁, h_one_sub_K T hT c₂]
    rcases h_sched_cases with hs | hs
    · have hsweep : sweepGibbsMatrix L_table T =
          singleCoordGibbsMatrix L_table T (0, i₁) * singleCoordGibbsMatrix L_table T (0, i₀) := by
        rw [sweepGibbsMatrix_def, hs, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_cons, List.prod_nil, mul_one]
      rw [hsweep]; exact h_pair (0, i₁) (0, i₀) (fun h ↦ h_ne_i.symm (Prod.ext_iff.mp h).2)
    · have hsweep : sweepGibbsMatrix L_table T =
          singleCoordGibbsMatrix L_table T (0, i₀) * singleCoordGibbsMatrix L_table T (0, i₁) := by
        rw [sweepGibbsMatrix_def, hs, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_cons, List.prod_nil, mul_one]
      rw [hsweep]; exact h_pair (0, i₀) (0, i₁) (fun h ↦ h_ne_i (Prod.ext_iff.mp h).2)
  have h_trap : ∀ {K_seq : ℕ → Matrix (DigitTable 1 2 1 0) (DigitTable 1 2 1 0) ℝ}
      (hK : ∀ t, IsStochasticMatrix (K_seq t)) (c_fac : ℝ) (hc_nn : 0 ≤ c_fac)
      (h_diag : ∀ t, 1 - K_seq t y₀₀ y₀₀ ≤ c_fac * (((t : ℝ) + 2) ^ 8)⁻¹) (ℓ : ℕ),
      1 - inhomogeneousChainDist K_seq μ₀ ℓ y₀₀ ≤ c_fac * (1 / 64) := by
    intro K_seq hK c_fac hc_nn h_diag ℓ
    have h_step_rec : ∀ t, 1 - inhomogeneousChainDist K_seq μ₀ (t + 1) y₀₀ ≤
        (1 - inhomogeneousChainDist K_seq μ₀ t y₀₀) + c_fac * (((t : ℝ) + 2) ^ 8)⁻¹ := fun t ↦ by
      let μ_t := inhomogeneousChainDist K_seq μ₀ t
      have hμ_prob := isProbDist_inhomogeneousChainDist hK hμ₀_prob t
      have hμ_le : μ_t y₀₀ ≤ 1 := by
        rw [← hμ_prob.sum_eq_one]
        exact Finset.single_le_sum (fun z _ ↦ hμ_prob.nonneg z) (Finset.mem_univ y₀₀)
      have h_next : μ_t y₀₀ * K_seq t y₀₀ y₀₀ ≤ inhomogeneousChainDist K_seq μ₀ (t + 1) y₀₀ := by
        rw [inhomogeneousChainDist_succ, Matrix.vecMul_eq_sum]
        simpa using Finset.single_le_sum
          (f := fun y ↦ μ_t y • (K_seq t y y₀₀))
          (fun y _ ↦ smul_nonneg (hμ_prob.nonneg y) ((hK t).nonneg y y₀₀)) (Finset.mem_univ y₀₀)
      have hK_le : K_seq t y₀₀ y₀₀ ≤ 1 := by
        rw [← (hK t).row_sum y₀₀]
        exact Finset.single_le_sum (fun z _ ↦ (hK t).nonneg y₀₀ z) (Finset.mem_univ y₀₀)
      have h_alg : 1 - μ_t y₀₀ * K_seq t y₀₀ y₀₀ ≤
          (1 - μ_t y₀₀) + (1 - K_seq t y₀₀ y₀₀) := by
        nlinarith [hμ_prob.nonneg y₀₀, sub_nonneg.mpr hμ_le, sub_nonneg.mpr hK_le]
      dsimp only [μ_t] at h_next h_alg
      linarith [h_diag t, h_next, h_alg]
    have h_sum_step : 1 - inhomogeneousChainDist K_seq μ₀ ℓ y₀₀ ≤
        ∑ t ∈ Finset.range ℓ, c_fac * (((t : ℝ) + 2) ^ 8)⁻¹ := by
      induction ℓ with
      | zero => simp [μ₀]
      | succ ℓ ih =>
        rw [Finset.sum_range_succ]; exact (h_step_rec ℓ).trans (add_le_add ih le_rfl)
    rw [← Finset.mul_sum] at h_sum_step
    exact h_sum_step.trans (mul_le_mul_of_nonneg_left (sum_inv_pow_eight_le ℓ) hc_nn)
  have h_mass_le : ∀ {K_seq : ℕ → Matrix (DigitTable 1 2 1 0) (DigitTable 1 2 1 0) ℝ}
      (hK : ∀ t, IsStochasticMatrix (K_seq t)) {bound : ℝ}
      (h_trap' : ∀ ℓ, 1 - inhomogeneousChainDist K_seq μ₀ ℓ y₀₀ ≤ bound) (ℓ : ℕ),
      sublevelMass L_table m_star (1 / 2) (inhomogeneousChainDist K_seq μ₀ ℓ) ≤ bound := by
    intro K_seq hK bound h_trap' ℓ
    have hμ_prob := isProbDist_inhomogeneousChainDist hK hμ₀_prob ℓ
    have h_sub_sum : inhomogeneousChainDist K_seq μ₀ ℓ y₁₁ +
        inhomogeneousChainDist K_seq μ₀ ℓ y₀₀ ≤ 1 := by
      have h_le := Finset.sum_le_sum_of_subset_of_nonneg
        (f := inhomogeneousChainDist K_seq μ₀ ℓ)
        (Finset.subset_univ ({y₁₁, y₀₀} : Finset (DigitTable 1 2 1 0)))
        fun _ _ _ ↦ hμ_prob.nonneg _
      rwa [Finset.sum_pair h_ne_01.symm, hμ_prob.sum_eq_one] at h_le
    rw [sublevelMass_def, h_filter, Finset.sum_singleton]
    linarith [h_trap' ℓ]
  have h_rs_bound : ∀ ℓ : ℕ, sublevelMass L_table m_star (1 / 2) (inhomogeneousChainDist
      (fun t ↦ randomScanGibbsMatrix L_table (logCoolingTemp 1 t)) μ₀ ℓ) ≤ 1 / 64 := fun ℓ ↦
    (h_mass_le (fun t ↦ isStochasticMatrix_randomScanGibbsMatrix (by decide) L_table _)
      (h_trap (fun t ↦ isStochasticMatrix_randomScanGibbsMatrix (by decide) L_table _) 1
        zero_le_one fun t ↦ by
          simpa [exp_neg_eight_div_logCoolingTemp] using h_rs_diag (logCoolingTemp 1 t)
            (logCoolingTemp_pos zero_lt_one t)) ℓ).trans_eq (one_mul _)
  have h_sw_bound : ∀ ℓ : ℕ, sublevelMass L_table m_star (1 / 2) (inhomogeneousChainDist
      (fun t ↦ sweepGibbsMatrix L_table (logCoolingTemp 1 t)) μ₀ ℓ) ≤ 1 / 32 := fun ℓ ↦
    (h_mass_le (fun t ↦ isStochasticMatrix_sweepGibbsMatrix (by decide) L_table _)
      (h_trap (fun t ↦ isStochasticMatrix_sweepGibbsMatrix (by decide) L_table _) 2
        (by norm_num) fun t ↦ by
          simpa [exp_neg_eight_div_logCoolingTemp] using h_sw_diag (logCoolingTemp 1 t)
            (logCoolingTemp_pos zero_lt_one t)) ℓ).trans_eq (by norm_num)
  refine ⟨h_lip, hμ₀_prob, hm_star, hL₀₀, hL₁₁, h_rs_bound, h_sw_bound, ?_, ?_⟩
  · intro h_tend
    have h_lim := le_of_tendsto h_tend (Filter.Eventually.of_forall h_rs_bound)
    norm_num at h_lim
  · intro h_tend
    have h_lim := le_of_tendsto h_tend (Filter.Eventually.of_forall h_sw_bound)
    norm_num at h_lim

end Papers.arxiv_2507_00065
