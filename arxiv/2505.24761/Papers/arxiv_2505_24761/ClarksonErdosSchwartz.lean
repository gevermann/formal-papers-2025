module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "On Strong Markushevich bases
   $\{t^{\lambda_n}\}_{n=1}^{\infty}$ in their closed span in $L^2 (0, 1)$ and characterizing a
   subspace of $H^2 (\mathbb{D})$", arXiv:2505.24761, https://arxiv.org/abs/2505.24761. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24761.IntervalBridge
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.Fourier.LuxemburgKorevaar.DirichletSpan
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Clarkson--Erdős--Schwartz Analytic Extension and Uniform Convergence

Transfers Luxemburg--Korevaar's half-plane Dirichlet-series characterization along the
`expWeightedPullback` change of variables `t = exp u` across the exhausting subintervals `(a_k, 1)`
to establish the Clarkson--Erdős--Schwartz analytic-extension, uniform-convergence, and
exponential-coefficient-bound theorem for `muntzSubSpanClosure` and `muntzSpanClosure`, including
the full open-unit-disk holomorphic extension when `Λ : ℕ → ℕ`.

## Main declarations

* `clarksonErdosSchwartz_sub`: analytic extension to `openSlitDisk` and uniform convergence on
  compact subsets of `paperSlitDisk` for every element of `muntzSubSpanClosure Λ _ S`.
* `clarksonErdosSchwartz`: specialization to `muntzSpanClosure Λ`.
* `clarksonErdosSchwartz_nat`: open-unit-disk `Metric.ball 0 1` holomorphic power-series extension
  for positive-integer exponent sequences satisfying `IsNatLKCondition`.

## Source correspondence

* `EliasZikkos2025_H2DLambda_May30.tex` (`arXiv:2505.24761`):
  - Clarkson--Erdős--Schwartz Phenomenon (L67-77): `clarksonErdosSchwartz_sub`,
    `clarksonErdosSchwartz`, `clarksonErdosSchwartz_nat`.

## Formalization Notes

See `README.md#formalization-notes` on `openSlitDisk` (`𝔻 \ (-1, 0]`) vs `paperSlitDisk`
(`𝔻 \ (-1, 0)`) analyticity at `0`.
-/

public noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2505_24761

section ClarksonErdosSchwartz

private lemma eqOn_halfPlane_of_ae_eq_Ioo {a : ℝ} (ha0 : a < 0) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : AnalyticOnNhd ℂ g₁ {z : ℂ | z.re < 0})
    (hg₂ : AnalyticOnNhd ℂ g₂ {z : ℂ | z.re < 0})
    (hae : (fun u : ℝ ↦ g₁ (u : ℂ)) =ᵐ[volume.restrict (Set.Ioo a 0)]
      fun u : ℝ ↦ g₂ (u : ℂ)) :
    Set.EqOn g₁ g₂ {z : ℂ | z.re < 0} := by
  let u₀ : ℝ := a / 2
  have hu₀_mem : (u₀ : ℂ) ∈ {z : ℂ | z.re < 0} := by
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re, u₀]; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (u₀ : ℂ), g₁ z = g₂ z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro δ hδ
    let δ' : ℝ := min δ (-a / 4)
    have hδ' : 0 < δ' := lt_min hδ (by linarith)
    have hsub : Set.Ioo u₀ (u₀ + δ') ⊆ Set.Ioo a 0 := fun u ⟨hu1, hu2⟩ ↦ by
      have hle : δ' ≤ -a / 4 := min_le_right _ _
      exact ⟨by dsimp [u₀] at hu1; linarith, by dsimp [u₀] at hu2; linarith⟩
    have hpos_vol : volume.restrict (Set.Ioo a 0) (Set.Ioo u₀ (u₀ + δ')) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo,
        add_sub_cancel_left]
      exact (ENNReal.ofReal_pos.mpr hδ').ne'
    have hnot_sub : ¬ (Set.Ioo u₀ (u₀ + δ') ⊆ {u : ℝ | g₁ (u : ℂ) ≠ g₂ (u : ℂ)}) := by
      intro hsub_bad
      exact hpos_vol (measure_mono_null hsub_bad (ae_iff.mp hae))
    obtain ⟨u, hu_mem, hu_eq⟩ := Set.not_subset.mp hnot_sub
    have heq : g₁ (u : ℂ) = g₂ (u : ℂ) := by_contra hu_eq
    have hu_dist : dist (u : ℂ) (u₀ : ℂ) < δ := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hu_mem.1)]
      exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr hu_mem.2) (min_le_left _ _)
    have hu_ne : (u : ℂ) ≠ (u₀ : ℂ) := by
      intro h
      have h' : u = u₀ := Complex.ofReal_injective h
      linarith [hu_mem.1]
    exact ⟨(u : ℂ), Metric.mem_ball.mpr hu_dist, heq, hu_ne⟩
  have hpre : IsPreconnected {z : ℂ | z.re < 0} :=
    (convex_halfSpace_lt Complex.reLm.isLinear 0).isPreconnected
  exact hg₁.eqOn_of_preconnected_of_frequently_eq hg₂ hpre hu₀_mem hfreq

private lemma coeff_exp_bound_of_dirichlet {μ : ℕ → ℝ} {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : MeasureTheory.IsHalfPlaneDirichletSeries 0 μ c g) {r : ℝ} (hr : r < 0) :
    ∃ C > 0, ∀ n : ℕ, ‖c n‖ ≤ C * Real.exp (-r * μ n) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hg.2 {(r : ℂ)} isCompact_singleton (Set.singleton_subset_iff.mpr (by simpa using hr)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif (1 / 2) (by norm_num))
  let a : ℕ → ℂ := fun n ↦ c n * Complex.exp ((μ n : ℂ) * (r : ℂ))
  let C : ℝ := (∑ n ∈ Finset.range N₀, ‖a n‖) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  have ha_bd : ∀ n : ℕ, ‖a n‖ ≤ C := fun n ↦ by
    by_cases hn : n < N₀
    · have hle : ‖a n‖ ≤ ∑ k ∈ Finset.range N₀, ‖a k‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)
      linarith
    · have hge : N₀ ≤ n := not_lt.mp hn
      have h1 := hN₀ n hge (r : ℂ) rfl
      have h2 := hN₀ (n + 1) (Nat.le_succ_of_le hge) (r : ℂ) rfl
      have hsub : a n = (∑ k ∈ Finset.range (n + 1), a k) - ∑ k ∈ Finset.range n, a k := by
        rw [Finset.sum_range_succ, add_sub_cancel_left]
      have hnorm : ‖a n‖ < 1 := by
        rw [hsub]
        calc ‖(∑ k ∈ Finset.range (n + 1), a k) - ∑ k ∈ Finset.range n, a k‖
            = dist (∑ k ∈ Finset.range (n + 1), a k) (∑ k ∈ Finset.range n, a k) :=
              (dist_eq_norm _ _).symm
          _ ≤ dist (∑ k ∈ Finset.range (n + 1), a k) (g (r : ℂ)) +
                dist (g (r : ℂ)) (∑ k ∈ Finset.range n, a k) := dist_triangle _ _ _
          _ < 1 / 2 + 1 / 2 := add_lt_add (by simpa [dist_comm] using h2) h1
          _ = 1 := add_halves 1
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, ‖a k‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  refine ⟨C, hC, fun n ↦ ?_⟩
  have hnorm_a : ‖a n‖ = ‖c n‖ * Real.exp (μ n * r) := by
    dsimp only [a]
    rw [norm_mul, Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hle := ha_bd n
  rw [hnorm_a] at hle
  calc ‖c n‖ = (‖c n‖ * Real.exp (μ n * r)) * Real.exp (-r * μ n) := by
        rw [mul_assoc, ← Real.exp_add, show μ n * r + -r * μ n = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ C * Real.exp (-r * μ n) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

private lemma hasSum_of_dirichlet {μ : ℕ → ℝ} (hμ : MeasureTheory.IsMuntzExpCondition μ)
    {c : ℕ → ℂ} {g : ℂ → ℂ} (hg : MeasureTheory.IsHalfPlaneDirichletSeries 0 μ c g)
    {w : ℂ} (hw : w.re < 0) :
    HasSum (fun n : ℕ ↦ c n * Complex.exp ((μ n : ℂ) * w)) (g w) := by
  have hr : w.re / 2 < 0 := by linarith
  obtain ⟨C, _, hCbd⟩ := coeff_exp_bound_of_dirichlet hg hr
  have hε : 0 < -(w.re / 2) := by linarith
  have hdom : Summable (fun n : ℕ ↦ C * Real.exp (-(-(w.re / 2)) * μ n)) :=
    (hμ.summable_exp_neg_mul hε).mul_left C
  have hsum : Summable (fun n : ℕ ↦ c n * Complex.exp ((μ n : ℂ) * w)) := by
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : ((μ n : ℂ) * w).re = μ n * w.re := by simp [Complex.mul_re]
    rw [hre]
    calc ‖c n‖ * Real.exp (μ n * w.re)
        ≤ (C * Real.exp (-(w.re / 2) * μ n)) * Real.exp (μ n * w.re) :=
          mul_le_mul_of_nonneg_right (hCbd n) (Real.exp_pos _).le
      _ = C * Real.exp (-(-(w.re / 2)) * μ n) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
  rw [hsum.hasSum_iff_tendsto_nat, Metric.tendsto_nhds]
  intro ε hε_pos
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hg.2 {w} isCompact_singleton (Set.singleton_subset_iff.mpr hw)) ε hε_pos
  filter_upwards [hunif] with N hN
  simpa [dist_comm] using hN w rfl

private lemma dirichlet_coeff_unique_of_eqOn {μ : ℕ → ℝ}
    (hμ : MeasureTheory.IsMuntzExpCondition μ) {c₁ c₂ : ℕ → ℂ} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : MeasureTheory.IsHalfPlaneDirichletSeries 0 μ c₁ g₁)
    (hg₂ : MeasureTheory.IsHalfPlaneDirichletSeries 0 μ c₂ g₂)
    (heq : Set.EqOn g₁ g₂ {z : ℂ | z.re < 0}) :
    c₁ = c₂ := by
  let d : ℕ → ℂ := fun n ↦ c₁ n - c₂ n
  obtain ⟨B₁, _, hB₁⟩ := coeff_exp_bound_of_dirichlet hg₁ (r := -1) (by norm_num)
  obtain ⟨B₂, _, hB₂⟩ := coeff_exp_bound_of_dirichlet hg₂ (r := -1) (by norm_num)
  let B : ℝ := B₁ + B₂
  have hd_bd : ∀ n : ℕ, ‖d n‖ ≤ B * Real.exp (μ n) := fun n ↦ by
    calc ‖c₁ n - c₂ n‖ ≤ ‖c₁ n‖ + ‖c₂ n‖ := norm_sub_le _ _
      _ ≤ B₁ * Real.exp (-(-1) * μ n) + B₂ * Real.exp (-(-1) * μ n) := add_le_add (hB₁ n) (hB₂ n)
      _ = B * Real.exp (μ n) := by simp [B, add_mul]
  have hB_nn : 0 ≤ B :=
    nonneg_of_mul_nonneg_left (le_trans (norm_nonneg (d 0)) (hd_bd 0)) (Real.exp_pos _)
  have hzero : ∀ u : ℝ, u < 0 →
      HasSum (fun n : ℕ ↦ d n * Complex.exp ((μ n : ℂ) * (u : ℂ))) 0 := fun u hu ↦ by
    have hu_mem : (u : ℂ) ∈ {z : ℂ | z.re < 0} := by simpa using hu
    have h1 := hasSum_of_dirichlet hμ hg₁ hu_mem
    have h2 := hasSum_of_dirichlet hμ hg₂ hu_mem
    have hsub := h1.sub h2
    rw [heq hu_mem, sub_self] at hsub
    refine hsub.congr_fun fun n ↦ ?_
    dsimp only [d]; ring
  obtain ⟨c_sep, hc_sep, hsep⟩ := hμ.exists_sep
  have hsep_add : ∀ n k : ℕ, c_sep ≤ μ (n + 1 + k) - μ n := fun n k ↦ by
    induction k with
    | zero => simpa using hsep n
    | succ k ih =>
        have hstep := hsep (n + 1 + k)
        have hassoc : n + 1 + (k + 1) = n + 1 + k + 1 := (Nat.add_assoc (n + 1) k 1).symm
        rw [hassoc]
        linarith
  have htail_sum : Summable (fun m : ℕ ↦ Real.exp (-μ m)) := by
    simpa [neg_one_mul] using hμ.summable_exp_neg_mul one_pos
  have hd_zero : ∀ n : ℕ, d n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [← norm_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
      rw [zero_add]
      let S : ℝ := ∑' k : ℕ, Real.exp (-μ (n + 1 + k))
      have hS_sum : Summable (fun k : ℕ ↦ Real.exp (-μ (n + 1 + k))) := by
        simpa [Nat.add_comm] using (summable_nat_add_iff (n + 1)).mpr htail_sum
      have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
      let K : ℝ := B * Real.exp (2 * μ n) * S + 1
      have hK_pos : 0 < K := by
        have hB0 : 0 ≤ B * Real.exp (2 * μ n) * S := by positivity
        linarith
      let u : ℝ := min (-2) (Real.log (ε / (2 * K)) / c_sep - 2)
      have hu2 : u ≤ -2 := min_le_left _ _
      have hu_lt : u < 0 := by linarith
      have hhs := hzero u hu_lt
      have hsplit := hhs.summable.sum_add_tsum_nat_add (n + 1)
      rw [hhs.tsum_eq] at hsplit
      have hfin : (∑ m ∈ Finset.range (n + 1), d m * Complex.exp ((μ m : ℂ) * (u : ℂ))) =
          d n * Complex.exp ((μ n : ℂ) * (u : ℂ)) := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun m hm ↦ by
          rw [ih m (Finset.mem_range.mp hm), zero_mul]), zero_add]
      rw [hfin] at hsplit
      have hsplit' : d n * Complex.exp ((μ n : ℂ) * (u : ℂ)) +
          ∑' k : ℕ, d (n + 1 + k) * Complex.exp ((μ (n + 1 + k) : ℂ) * (u : ℂ)) = 0 := by
        simpa [Nat.add_comm] using hsplit
      have hdn_eq : d n = -∑' k : ℕ, d (n + 1 + k) *
          Complex.exp (((μ (n + 1 + k) - μ n : ℝ) : ℂ) * (u : ℂ)) := by
        have h1 : d n * Complex.exp ((μ n : ℂ) * (u : ℂ)) =
            -∑' k : ℕ, d (n + 1 + k) * Complex.exp ((μ (n + 1 + k) : ℂ) * (u : ℂ)) :=
          eq_neg_of_add_eq_zero_left hsplit'
        have h2 := congrArg (fun x ↦ x * Complex.exp (-((μ n : ℂ) * (u : ℂ)))) h1
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, neg_mul,
          ← tsum_mul_right] at h2
        rw [h2]
        congr 1
        refine tsum_congr fun k ↦ ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hterm_bd : ∀ k : ℕ, ‖d (n + 1 + k) *
          Complex.exp (((μ (n + 1 + k) - μ n : ℝ) : ℂ) * (u : ℂ))‖ ≤
          (B * Real.exp (2 * μ n) * Real.exp (c_sep * (u + 2))) *
            Real.exp (-μ (n + 1 + k)) := fun k ↦ by
        rw [norm_mul, Complex.norm_exp]
        have hre : (((μ (n + 1 + k) - μ n : ℝ) : ℂ) * (u : ℂ)).re =
            (μ (n + 1 + k) - μ n) * u := by simp
        rw [hre]
        have hgap : (μ (n + 1 + k) - μ n) * (u + 2) ≤ c_sep * (u + 2) :=
          mul_le_mul_of_nonpos_right (hsep_add n k) (by linarith)
        have hexp_id : Real.exp (μ (n + 1 + k)) * Real.exp ((μ (n + 1 + k) - μ n) * u) =
            Real.exp (2 * μ n) * Real.exp ((μ (n + 1 + k) - μ n) * (u + 2)) *
              Real.exp (-μ (n + 1 + k)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        calc ‖d (n + 1 + k)‖ * Real.exp ((μ (n + 1 + k) - μ n) * u)
            ≤ (B * Real.exp (μ (n + 1 + k))) * Real.exp ((μ (n + 1 + k) - μ n) * u) :=
              mul_le_mul_of_nonneg_right (hd_bd _) (Real.exp_pos _).le
          _ = B * (Real.exp (μ (n + 1 + k)) * Real.exp ((μ (n + 1 + k) - μ n) * u)) := by ring
          _ = B * (Real.exp (2 * μ n) * Real.exp ((μ (n + 1 + k) - μ n) * (u + 2)) *
                Real.exp (-μ (n + 1 + k))) := by rw [hexp_id]
          _ ≤ B * (Real.exp (2 * μ n) * Real.exp (c_sep * (u + 2)) *
                Real.exp (-μ (n + 1 + k))) := by gcongr
          _ = (B * Real.exp (2 * μ n) * Real.exp (c_sep * (u + 2))) *
                Real.exp (-μ (n + 1 + k)) := by ring
      have hdom_k : Summable (fun k : ℕ ↦
          (B * Real.exp (2 * μ n) * Real.exp (c_sep * (u + 2))) * Real.exp (-μ (n + 1 + k))) :=
        hS_sum.mul_left _
      have hsum_norm : Summable (fun k : ℕ ↦
          ‖d (n + 1 + k) * Complex.exp (((μ (n + 1 + k) - μ n : ℝ) : ℂ) * (u : ℂ))‖) :=
        hdom_k.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
      have hexp_u : Real.exp (c_sep * (u + 2)) ≤ ε / (2 * K) := by
        have hu_le : u ≤ Real.log (ε / (2 * K)) / c_sep - 2 := min_le_right _ _
        have hmul : c_sep * (u + 2) ≤ Real.log (ε / (2 * K)) := by
          have h1 : u + 2 ≤ Real.log (ε / (2 * K)) / c_sep := by linarith
          calc c_sep * (u + 2) ≤ c_sep * (Real.log (ε / (2 * K)) / c_sep) :=
                mul_le_mul_of_nonneg_left h1 hc_sep.le
            _ = Real.log (ε / (2 * K)) := mul_div_cancel₀ _ hc_sep.ne'
        calc Real.exp (c_sep * (u + 2)) ≤ Real.exp (Real.log (ε / (2 * K))) :=
              Real.exp_le_exp.mpr hmul
          _ = ε / (2 * K) := Real.exp_log (div_pos hε (by linarith))
      calc ‖d n‖
          = ‖∑' k : ℕ, d (n + 1 + k) *
              Complex.exp (((μ (n + 1 + k) - μ n : ℝ) : ℂ) * (u : ℂ))‖ := by
            rw [hdn_eq, norm_neg]
        _ ≤ ∑' k : ℕ, ‖d (n + 1 + k) *
              Complex.exp (((μ (n + 1 + k) - μ n : ℝ) : ℂ) * (u : ℂ))‖ :=
            norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' k : ℕ, (B * Real.exp (2 * μ n) * Real.exp (c_sep * (u + 2))) *
              Real.exp (-μ (n + 1 + k)) :=
            hsum_norm.tsum_le_tsum hterm_bd hdom_k
        _ = (B * Real.exp (2 * μ n) * S) * Real.exp (c_sep * (u + 2)) := by
            rw [tsum_mul_left]; dsimp only [S]; ring
        _ ≤ K * (ε / (2 * K)) := by
            have hK1 : B * Real.exp (2 * μ n) * S ≤ K := by dsimp only [K]; linarith
            exact mul_le_mul hK1 hexp_u (Real.exp_pos _).le hK_pos.le
        _ = ε / 2 := by field_simp
        _ ≤ ε := by linarith
  ext n
  exact sub_eq_zero.mp (hd_zero n)

/-- **Clarkson--Erdős--Schwartz Phenomenon (subset form)**: every `f ∈ muntzSubSpanClosure Λ _ S`
admits coefficients `c` (supported on `S`) with `‖c n‖ ≤ M_ε (1 + ε)^Λ_n` such that the series
`∑' n, c n * z ^ Λ_n` is analytic on `openSlitDisk`, converges uniformly on every compact subset of
`paperSlitDisk` (including `0`), has `HasSum` on `paperSlitDisk`, and agrees with `f` almost
everywhere on `(0, 1)`. -/
theorem clarksonErdosSchwartz_sub {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {S : Set ℕ} {f : Lp ℂ 2 unitOpenMeasure}
    (hf : f ∈ muntzSubSpanClosure Λ (fun k ↦ by linarith [hΛ.pos k]) S) :
    ∃ (c : ℕ → ℂ) (F : ℂ → ℂ), (∀ n ∉ S, c n = 0) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ M > 0, ∀ n : ℕ, ‖c n‖ ≤ M * (1 + ε) ^ Λ n) ∧
      AnalyticOnNhd ℂ F openSlitDisk ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ paperSlitDisk →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n : ℂ)) F atTop K) ∧
      (∀ z ∈ paperSlitDisk, HasSum (fun n : ℕ ↦ c n * z ^ (Λ n : ℂ)) (F z)) ∧
      (f : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ F (t : ℂ) := by
  let hΛpos : ∀ k : ℕ, -1 / 2 < Λ k := fun k ↦ by linarith [hΛ.pos k]
  let μ : ℕ → ℝ := fun k ↦ Λ k + 1 / 2
  have hμ := isMuntzExpCondition_add_half hΛ
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by dsimp only [a]; positivity
  have ha_le : ∀ k : ℕ, a k ≤ 1 / 2 := fun k ↦ by
    dsimp only [a]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hmem_exp : ∀ k : ℕ, expWeightedPullback (a k) (ha_pos k)
      (restrictUnitToSubInterval (a k) (ha_pos k).le f) ∈
      MeasureTheory.expIntervalSubSpanClosure (Real.log (a k)) 0 μ S := fun k ↦
    restrict_mem_expIntervalSubSpanClosure (ha_pos k) hΛpos hf
  have hdir_k : ∀ k : ℕ, ∃ (ck : ℕ → ℂ) (gk : ℂ → ℂ), (∀ n ∉ S, ck n = 0) ∧
      MeasureTheory.IsHalfPlaneDirichletSeries 0 μ ck gk ∧
      (expWeightedPullback (a k) (ha_pos k)
          (restrictUnitToSubInterval (a k) (ha_pos k).le f) : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioo (Real.log (a k)) 0)] fun u : ℝ ↦ gk (u : ℂ) := fun k ↦
    (MeasureTheory.mem_expIntervalSubSpanClosure_iff (Real.log_neg (ha_pos k)
      (lt_of_le_of_lt (ha_le k) (by norm_num))) hμ S _).mp (hmem_exp k)
  choose ck gk hck_supp hgk_dir hgk_ae using hdir_k
  let c : ℕ → ℂ := ck 0
  let g₀ : ℂ → ℂ := gk 0
  have hgk_eq : ∀ k : ℕ, Set.EqOn (gk k) g₀ {z : ℂ | z.re < 0} := fun k ↦ by
    have ha_le0 : a k ≤ a 0 := (ha_le k).trans (by norm_num [a])
    have hlog_le : Real.log (a k) ≤ Real.log (a 0) := Real.log_le_log (ha_pos k) ha_le0
    have hae_0 := ae_log_of_ae (ha_pos 0) (hgk_ae 0)
    have hae_fk : (fun t : ℝ ↦ ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (f : ℝ → ℂ) t) =ᵐ[
        volume.restrict (Set.Ioo (a 0) 1)] fun t : ℝ ↦ gk k (Real.log t : ℂ) := by
      have hae_fk_sub := ae_log_of_ae (ha_pos 0)
        (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hlog_le)
          (hgk_ae k))
      have hae_p0 := ae_log_of_ae (ha_pos 0)
        (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hlog_le)
          (coeFn_expWeightedPullback_ae (a k) (ha_pos k)
            (restrictUnitToSubInterval (a k) (ha_pos k).le f)))
      have hae_res := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left ha_le0)
        (coeFn_restrictUnitToSubInterval_ae (a k) (ha_pos k).le f)
      filter_upwards [hae_fk_sub, hae_p0, hae_res, ae_restrict_mem measurableSet_Ioo]
        with t htk htp htr ht_mem
      have ht0 : 0 < t := lt_trans (ha_pos 0) ht_mem.1
      rw [← htk, htp, Real.exp_log ht0]
      have hpow : Real.exp (Real.log t / 2) = t ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos ht0]; ring_nf
      rw [hpow, htr]
    have hae_f0 : (fun t : ℝ ↦ ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (f : ℝ → ℂ) t) =ᵐ[
        volume.restrict (Set.Ioo (a 0) 1)] fun t : ℝ ↦ g₀ (Real.log t : ℂ) := by
      have hae_p0 := ae_log_of_ae (ha_pos 0)
        (coeFn_expWeightedPullback_ae (a 0) (ha_pos 0)
          (restrictUnitToSubInterval (a 0) (ha_pos 0).le f))
      have hae_res := coeFn_restrictUnitToSubInterval_ae (a 0) (ha_pos 0).le f
      filter_upwards [hae_0, hae_p0, hae_res, ae_restrict_mem measurableSet_Ioo]
        with t ht0_ae htp htr ht_mem
      have ht0 : 0 < t := lt_trans (ha_pos 0) ht_mem.1
      dsimp only [g₀]
      rw [← ht0_ae, htp, Real.exp_log ht0]
      have hpow : Real.exp (Real.log t / 2) = t ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos ht0]; ring_nf
      rw [hpow, htr]
    have hae_u : (fun u : ℝ ↦ gk k (u : ℂ)) =ᵐ[volume.restrict (Set.Ioo (Real.log (a 0)) 0)]
        fun u : ℝ ↦ g₀ (u : ℂ) := by
      filter_upwards [ae_exp_of_ae (ha_pos 0) (hae_fk.symm.trans hae_f0)] with u hu
      simpa [Real.log_exp u] using hu
    exact eqOn_halfPlane_of_ae_eq_Ioo (Real.log_neg (ha_pos 0) (by norm_num [a]))
      (hgk_dir k).1 (hgk_dir 0).1 hae_u
  let G : ℂ → ℂ := fun w ↦ Complex.exp (-((1 / 2 : ℂ)) * w) * g₀ w
  have hG_dir : MeasureTheory.IsHalfPlaneDirichletSeries 0 Λ c G := by
    have he_diff : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (-((1 / 2 : ℂ)) * w)) := by fun_prop
    refine ⟨(he_diff.differentiableOn.analyticOnNhd isOpen_univ |>.mono
      (Set.subset_univ _)).mul (hgk_dir 0).1, ?_⟩
    intro K hK hK_sub
    let e : ℂ → ℂ := fun w ↦ Complex.exp (-((1 / 2 : ℂ)) * w)
    have he_cont : Continuous e := by fun_prop
    have hunif0 := (hgk_dir 0).2 K hK hK_sub
    rw [Metric.tendstoUniformlyOn_iff] at hunif0 ⊢
    intro ε hε
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Eventually.of_forall fun _ _ hw ↦ hw.elim
    · obtain ⟨M, hM⟩ := hK.bddAbove_image he_cont.continuousOn.norm
      let M' : ℝ := max M 1
      have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      filter_upwards [hunif0 (ε / M') (div_pos hε hM')] with N hN w hwK
      have hsum_eq : (∑ n ∈ Finset.range N, c n * Complex.exp ((Λ n : ℂ) * w)) =
          e w * ∑ n ∈ Finset.range N, ck 0 n * Complex.exp ((μ n : ℂ) * w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [e, c]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; push_cast [μ]; ring
      rw [hsum_eq, show G w = e w * g₀ w from rfl, Complex.dist_eq, ← mul_sub, norm_mul]
      have hew : ‖e w‖ ≤ M' := (hM ⟨w, hwK, rfl⟩).trans (le_max_left _ _)
      have hNw := hN w hwK
      rw [Complex.dist_eq] at hNw
      calc ‖e w‖ * ‖g₀ w - ∑ n ∈ Finset.range N, ck 0 n * Complex.exp ((μ n : ℂ) * w)‖
          < M' * (ε / M') := by
            by_cases he0 : ‖e w‖ = 0
            · rw [he0, zero_mul]; exact mul_pos hM' (div_pos hε hM')
            · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hew (norm_nonneg _))
                (mul_lt_mul_of_pos_left hNw hM')
        _ = ε := mul_div_cancel₀ ε hM'.ne'
  have hc_bd : ∀ {ε : ℝ}, 0 < ε → ∃ M > 0, ∀ n : ℕ, ‖c n‖ ≤ M * (1 + ε) ^ Λ n := by
    intro ε hε
    let r : ℝ := -Real.log (1 + ε)
    have hr : r < 0 := neg_neg_iff_pos.mpr (Real.log_pos (by linarith))
    obtain ⟨M, hM, hbd⟩ := coeff_exp_bound_of_dirichlet hG_dir hr
    refine ⟨M, hM, fun n ↦ ?_⟩
    have hpow : (1 + ε) ^ Λ n = Real.exp (-r * Λ n) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      congr 1; dsimp only [r]; ring
    simpa [hpow] using hbd n
  let F : ℂ → ℂ := fun z ↦ ∑' n : ℕ, c n * z ^ (Λ n : ℂ)
  have hunif_paper : ∀ K : Set ℂ, IsCompact K → K ⊆ paperSlitDisk →
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n : ℂ)) F atTop K := by
    intro K hK hK_sub
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      have hz₀_lt : ‖z₀‖ < 1 := (mem_paperSlitDiskOfRadius_iff.mp (hK_sub hz₀K)).1
      by_cases h0 : ‖z₀‖ = 0
      · refine tendstoUniformlyOn_tsum_nat (summable_zero) fun n z hzK ↦ ?_
        have hz_norm0 : ‖z‖ = 0 := le_antisymm ((hz₀max hzK).trans_eq h0) (norm_nonneg _)
        have hz_eq0 : z = 0 := norm_eq_zero.mp hz_norm0
        rw [hz_eq0, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (hΛ.pos n).ne'), mul_zero,
          norm_zero]
      · have hz₀_pos : 0 < ‖z₀‖ := lt_of_le_of_ne (norm_nonneg z₀) (Ne.symm h0)
        let ρ : ℝ := (1 + ‖z₀‖) / 2
        have hρ0 : 0 < ρ := by positivity
        have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
        let ε : ℝ := (1 - ‖z₀‖) / (2 * ‖z₀‖)
        have hε : 0 < ε := div_pos (by linarith) (mul_pos two_pos hz₀_pos)
        obtain ⟨M, hM, hMbd⟩ := hc_bd hε
        have hu_sum : Summable (fun n : ℕ ↦ M * Real.exp (-(-Real.log ρ) * Λ n)) :=
          (hΛ.summable_exp_neg_mul (neg_pos.mpr (Real.log_neg hρ0 hρ1))).mul_left M
        refine tendstoUniformlyOn_tsum_nat hu_sum fun n z hzK ↦ ?_
        have hρ_eq : (1 + ε) * ‖z₀‖ = ρ := by
          dsimp only [ε, ρ]; field_simp; ring
        have hpow_ρ : M * Real.exp (-(-Real.log ρ) * Λ n) = M * ρ ^ Λ n := by
          rw [Real.rpow_def_of_pos hρ0]
          congr 2; ring
        rw [hpow_ρ, norm_mul, Complex.norm_cpow_real]
        calc ‖c n‖ * ‖z‖ ^ Λ n
            ≤ (M * (1 + ε) ^ Λ n) * ‖z₀‖ ^ Λ n :=
              mul_le_mul (hMbd n) (Real.rpow_le_rpow (norm_nonneg z) (hz₀max hzK)
                (hΛ.pos n).le) (Real.rpow_nonneg (norm_nonneg z) _)
                (mul_nonneg hM.le (Real.rpow_nonneg (by positivity) _))
          _ = M * ((1 + ε) * ‖z₀‖) ^ Λ n := by
              rw [mul_assoc, ← Real.mul_rpow (by positivity) (norm_nonneg z₀)]
          _ = M * ρ ^ Λ n := by rw [hρ_eq]
  have hopen : IsOpen openSlitDisk := isOpen_openSlitDiskOfRadius 1
  have hloc : TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n : ℂ)) F atTop openSlitDisk :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mpr fun K hK_sub hK ↦
      hunif_paper K hK (hK_sub.trans (openSlitDiskOfRadius_subset_paperSlitDiskOfRadius 1))
  have hFdiff : ∀ᶠ N : ℕ in atTop, DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n : ℂ)) openSlitDisk :=
    Eventually.of_forall fun N ↦ by
      refine DifferentiableOn.fun_sum fun n _ ↦ ?_
      exact (analyticOnNhd_const.mul (analyticOnNhd_id.cpow analyticOnNhd_const fun z hz ↦
        (mem_openSlitDiskOfRadius_iff.mp hz).1)).differentiableOn
  have hF_ana : AnalyticOnNhd ℂ F openSlitDisk :=
    (hloc.differentiableOn hFdiff hopen).analyticOnNhd hopen
  have hhasSum : ∀ z ∈ paperSlitDisk, HasSum (fun n : ℕ ↦ c n * z ^ (Λ n : ℂ)) (F z) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := (mem_paperSlitDiskOfRadius_iff.mp hz).1
    have hsum_z : Summable (fun n : ℕ ↦ c n * z ^ (Λ n : ℂ)) := by
      by_cases hz0 : z = 0
      · subst hz0
        refine (summable_zero (α := ℂ)).congr fun n ↦ ?_
        rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (hΛ.pos n).ne'), mul_zero]
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        let ρ : ℝ := (1 + ‖z‖) / 2
        have hρ0 : 0 < ρ := by positivity
        have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
        let ε : ℝ := (1 - ‖z‖) / (2 * ‖z‖)
        have hε : 0 < ε := div_pos (by linarith) (mul_pos two_pos hz_pos)
        obtain ⟨M, hM, hMbd⟩ := hc_bd hε
        have hu_sum : Summable (fun n : ℕ ↦ M * Real.exp (-(-Real.log ρ) * Λ n)) :=
          (hΛ.summable_exp_neg_mul (neg_pos.mpr (Real.log_neg hρ0 hρ1))).mul_left M
        refine Summable.of_norm_bounded hu_sum fun n ↦ ?_
        have hρ_eq : (1 + ε) * ‖z‖ = ρ := by dsimp only [ε, ρ]; field_simp; ring
        have hpow_ρ : M * Real.exp (-(-Real.log ρ) * Λ n) = M * ρ ^ Λ n := by
          rw [Real.rpow_def_of_pos hρ0]; congr 2; ring
        rw [hpow_ρ, norm_mul, Complex.norm_cpow_real]
        calc ‖c n‖ * ‖z‖ ^ Λ n
            ≤ (M * (1 + ε) ^ Λ n) * ‖z‖ ^ Λ n :=
              mul_le_mul_of_nonneg_right (hMbd n) (Real.rpow_nonneg (norm_nonneg z) _)
          _ = M * ((1 + ε) * ‖z‖) ^ Λ n := by
              rw [mul_assoc, ← Real.mul_rpow (by positivity) (norm_nonneg z)]
          _ = M * ρ ^ Λ n := by rw [hρ_eq]
    rw [hsum_z.hasSum_iff_tendsto_nat, Metric.tendsto_nhds]
    intro η hη
    have hunif_z := Metric.tendstoUniformlyOn_iff.mp
      (hunif_paper {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)) η hη
    filter_upwards [hunif_z] with N hN
    simpa [dist_comm] using hN z rfl
  have hF_ae_k : ∀ k : ℕ, (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (a k) 1)]
      fun t : ℝ ↦ F (t : ℂ) := fun k ↦ by
    have hae_pull := ae_log_of_ae (ha_pos k) (coeFn_expWeightedPullback_ae (a k) (ha_pos k)
      (restrictUnitToSubInterval (a k) (ha_pos k).le f))
    have hae_gk := ae_log_of_ae (ha_pos k) (hgk_ae k)
    have hae_res := coeFn_restrictUnitToSubInterval_ae (a k) (ha_pos k).le f
    filter_upwards [hae_pull, hae_gk, hae_res, ae_restrict_mem measurableSet_Ioo]
      with t htp htk htr ht_mem
    have ht0 : 0 < t := lt_trans (ha_pos k) ht_mem.1
    have hlog_neg : (Real.log t : ℂ).re < 0 := by
      simpa using Real.log_neg ht0 ht_mem.2
    have hpow_pos : Real.exp (Real.log t / 2) = t ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos ht0]; ring_nf
    have hpow_neg : Complex.exp (-((1 / 2 : ℂ)) * (Real.log t : ℂ)) =
        (((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
      rw [Real.rpow_def_of_pos ht0, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have hgk_val : gk k (Real.log t : ℂ) =
        ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (f : ℝ → ℂ) t := by
      rw [← htk, htp, Real.exp_log ht0, hpow_pos, htr]
    have hG_eq : G (Real.log t : ℂ) = (f : ℝ → ℂ) t := by
      dsimp only [G]
      rw [← hgk_eq k hlog_neg, hgk_val, hpow_neg, ← mul_assoc, ← Complex.ofReal_mul]
      have h1 : t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero]
      rw [h1, Complex.ofReal_one, one_mul]
    have hG_hasSum := hasSum_of_dirichlet hΛ hG_dir hlog_neg
    have hF_hasSum : HasSum (fun n : ℕ ↦ c n * (t : ℂ) ^ (Λ n : ℂ)) (G (Real.log t : ℂ)) := by
      refine hG_hasSum.congr_fun fun n ↦ ?_
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
        ← Complex.ofReal_log ht0.le, mul_comm (Real.log t : ℂ) (Λ n : ℂ)]
    exact hG_eq.symm.trans hF_hasSum.tsum_eq.symm
  have hunion : (⋃ k : ℕ, Set.Ioo (a k) 1) = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨k, hak, ht1⟩
      exact ⟨lt_trans (ha_pos k) hak, ht1⟩
    · rintro ⟨ht0, ht1⟩
      obtain ⟨k, hk⟩ := exists_nat_gt t⁻¹
      refine ⟨k, ?_, ht1⟩
      dsimp only [a]
      have hk' : t⁻¹ < (k : ℝ) + 2 := lt_trans hk (by linarith)
      have hpos_k : 0 < (k : ℝ) + 2 := by positivity
      simpa using (inv_lt_comm₀ hpos_k ht0).mpr hk'
  have hae_full : (f : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ F (t : ℂ) := by
    have hU : (f : ℝ → ℂ) =ᵐ[volume.restrict (⋃ k : ℕ, Set.Ioo (a k) 1)]
        fun t : ℝ ↦ F (t : ℂ) :=
      (ae_restrict_iUnion_iff (fun k ↦ Set.Ioo (a k) 1)
        (fun t ↦ (f : ℝ → ℂ) t = F (t : ℂ))).mpr hF_ae_k
    rwa [hunion] at hU
  exact ⟨c, F, hck_supp 0, hc_bd, hF_ana, hunif_paper, hhasSum, hae_full⟩

/-- **Clarkson--Erdős--Schwartz Phenomenon** for `f ∈ muntzSpanClosure Λ`: `f` extends
analytically on `openSlitDisk` as `∑' n, c n * z ^ Λ_n` with `‖c n‖ ≤ M_ε (1 + ε)^Λ_n`,
converging uniformly on compact subsets of `paperSlitDisk` and agreeing with `f` a.e. on
`(0, 1)`. -/
theorem clarksonErdosSchwartz {Λ : ℕ → ℝ} (hΛ : MeasureTheory.IsMuntzExpCondition Λ)
    {f : Lp ℂ 2 unitOpenMeasure}
    (hf : f ∈ muntzSpanClosure Λ (fun k ↦ by linarith [hΛ.pos k])) :
    ∃ (c : ℕ → ℂ) (F : ℂ → ℂ),
      (∀ {ε : ℝ}, 0 < ε → ∃ M > 0, ∀ n : ℕ, ‖c n‖ ≤ M * (1 + ε) ^ Λ n) ∧
      AnalyticOnNhd ℂ F openSlitDisk ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ paperSlitDisk →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n : ℂ)) F atTop K) ∧
      (∀ z ∈ paperSlitDisk, HasSum (fun n : ℕ ↦ c n * z ^ (Λ n : ℂ)) (F z)) ∧
      (f : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ F (t : ℂ) := by
  rw [muntzSpanClosure_def] at hf
  obtain ⟨c, F, -, hbd, hana, hunif, hsum, hae⟩ := clarksonErdosSchwartz_sub hΛ hf
  exact ⟨c, F, hbd, hana, hunif, hsum, hae⟩

/-- **Clarkson--Erdős--Schwartz Phenomenon (integer-exponent form)**: when `Λ : ℕ → ℕ` satisfies
`IsNatLKCondition Λ`, every `f ∈ muntzSpanClosure` extends to a holomorphic power series
`F(z) = ∑' n, c n * z ^ Λ_n` on the entire open unit disk `Metric.ball 0 1`, converging uniformly
on all compact subsets of `Metric.ball 0 1`. -/
theorem clarksonErdosSchwartz_nat {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Lp ℂ 2 unitOpenMeasure}
    (hf : f ∈ muntzSpanClosure (fun k : ℕ ↦ (Λ k : ℝ))
      (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k])) :
    ∃ (c : ℕ → ℂ) (F : ℂ → ℂ),
      (∀ {ε : ℝ}, 0 < ε → ∃ M > 0, ∀ n : ℕ, ‖c n‖ ≤ M * (1 + ε) ^ (Λ n : ℝ)) ∧
      AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n)) F atTop K) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ (Λ n)) (F z)) ∧
      (f : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ F (t : ℂ) := by
  have hΛR := hΛ.isMuntzExpCondition
  obtain ⟨c, F_slit, hbd, _, _, hhas_slit, hae⟩ := clarksonErdosSchwartz hΛR hf
  let F : ℂ → ℂ := fun z ↦ ∑' n : ℕ, c n * z ^ (Λ n)
  have hunif : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n)) F atTop K := by
    intro K hK hK_sub
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hK_sub hz₀K)
      by_cases h0 : ‖z₀‖ = 0
      · refine tendstoUniformlyOn_tsum_nat (summable_zero) fun n z hzK ↦ ?_
        have hz_eq0 : z = 0 :=
          norm_eq_zero.mp (le_antisymm ((hz₀max hzK).trans_eq h0) (norm_nonneg _))
        rw [hz_eq0, zero_pow (hΛ.pos n).ne', mul_zero, norm_zero]
      · have hz₀_pos : 0 < ‖z₀‖ := lt_of_le_of_ne (norm_nonneg z₀) (Ne.symm h0)
        let ρ : ℝ := (1 + ‖z₀‖) / 2
        have hρ0 : 0 < ρ := by positivity
        have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
        let ε : ℝ := (1 - ‖z₀‖) / (2 * ‖z₀‖)
        have hε : 0 < ε := div_pos (by linarith) (mul_pos two_pos hz₀_pos)
        obtain ⟨M, hM, hMbd⟩ := hbd hε
        have hu_sum : Summable (fun n : ℕ ↦ M * Real.exp (-(-Real.log ρ) * (Λ n : ℝ))) :=
          (hΛR.summable_exp_neg_mul (neg_pos.mpr (Real.log_neg hρ0 hρ1))).mul_left M
        refine tendstoUniformlyOn_tsum_nat hu_sum fun n z hzK ↦ ?_
        have hρ_eq : (1 + ε) * ‖z₀‖ = ρ := by dsimp only [ε, ρ]; field_simp; ring
        have hpow_ρ : M * Real.exp (-(-Real.log ρ) * (Λ n : ℝ)) = M * ρ ^ (Λ n : ℝ) := by
          rw [Real.rpow_def_of_pos hρ0]; congr 2; ring
        rw [hpow_ρ, norm_mul, norm_pow, ← Real.rpow_natCast ‖z‖]
        calc ‖c n‖ * ‖z‖ ^ (Λ n : ℝ)
            ≤ (M * (1 + ε) ^ (Λ n : ℝ)) * ‖z₀‖ ^ (Λ n : ℝ) :=
              mul_le_mul (hMbd n) (Real.rpow_le_rpow (norm_nonneg z) (hz₀max hzK)
                (hΛR.pos n).le) (Real.rpow_nonneg (norm_nonneg z) _)
                (mul_nonneg hM.le (Real.rpow_nonneg (by positivity) _))
          _ = M * ((1 + ε) * ‖z₀‖) ^ (Λ n : ℝ) := by
              rw [mul_assoc, ← Real.mul_rpow (by positivity) (norm_nonneg z₀)]
          _ = M * ρ ^ (Λ n : ℝ) := by rw [hρ_eq]
  have hloc : TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n))
      F atTop (Metric.ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mpr fun K hK_sub hK ↦
      hunif K hK hK_sub
  have hFdiff : ∀ᶠ N : ℕ in atTop, DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ (Λ n)) (Metric.ball (0 : ℂ) 1) :=
    Eventually.of_forall fun N ↦
      (Differentiable.fun_sum fun n _ ↦ by fun_prop).differentiableOn
  have hF_ana : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1) :=
    (hloc.differentiableOn hFdiff Metric.isOpen_ball).analyticOnNhd Metric.isOpen_ball
  have hhasSum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c n * z ^ (Λ n)) (F z) := fun z hz ↦ by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsum_z : Summable (fun n : ℕ ↦ c n * z ^ (Λ n)) := by
      by_cases hz0 : z = 0
      · subst hz0
        refine (summable_zero (α := ℂ)).congr fun n ↦ ?_
        rw [zero_pow (hΛ.pos n).ne', mul_zero]
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        let ρ : ℝ := (1 + ‖z‖) / 2
        have hρ0 : 0 < ρ := by positivity
        have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
        let ε : ℝ := (1 - ‖z‖) / (2 * ‖z‖)
        have hε : 0 < ε := div_pos (by linarith) (mul_pos two_pos hz_pos)
        obtain ⟨M, hM, hMbd⟩ := hbd hε
        have hu_sum : Summable (fun n : ℕ ↦ M * Real.exp (-(-Real.log ρ) * (Λ n : ℝ))) :=
          (hΛR.summable_exp_neg_mul (neg_pos.mpr (Real.log_neg hρ0 hρ1))).mul_left M
        refine Summable.of_norm_bounded hu_sum fun n ↦ ?_
        have hρ_eq : (1 + ε) * ‖z‖ = ρ := by dsimp only [ε, ρ]; field_simp; ring
        have hpow_ρ : M * Real.exp (-(-Real.log ρ) * (Λ n : ℝ)) = M * ρ ^ (Λ n : ℝ) := by
          rw [Real.rpow_def_of_pos hρ0]; congr 2; ring
        rw [hpow_ρ, norm_mul, norm_pow, ← Real.rpow_natCast ‖z‖]
        calc ‖c n‖ * ‖z‖ ^ (Λ n : ℝ)
            ≤ (M * (1 + ε) ^ (Λ n : ℝ)) * ‖z‖ ^ (Λ n : ℝ) :=
              mul_le_mul_of_nonneg_right (hMbd n) (Real.rpow_nonneg (norm_nonneg z) _)
          _ = M * ((1 + ε) * ‖z‖) ^ (Λ n : ℝ) := by
              rw [mul_assoc, ← Real.mul_rpow (by positivity) (norm_nonneg z)]
          _ = M * ρ ^ (Λ n : ℝ) := by rw [hρ_eq]
    rw [hsum_z.hasSum_iff_tendsto_nat, Metric.tendsto_nhds]
    intro η hη
    have hunif_z := Metric.tendstoUniformlyOn_iff.mp
      (hunif {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)) η hη
    filter_upwards [hunif_z] with N hN
    simpa [dist_comm] using hN z rfl
  have hae_F : (f : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ F (t : ℂ) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    rw [ht]
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_mem.1]
      exact ht_mem.2
    have hslit := hhas_slit (t : ℂ) (ofReal_mem_paperSlitDisk ⟨ht_mem.1.le, ht_mem.2⟩)
    refine (hslit.unique ?_)
    exact (hhasSum (t : ℂ) ht_ball).congr_fun fun n ↦ by
      rw [Complex.ofReal_natCast, Complex.cpow_natCast]
  exact ⟨c, F, hbd, hF_ana, hunif, hhasSum, hae_F⟩

end ClarksonErdosSchwartz

end Papers.arxiv_2505_24761
