module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Fiedler, Alessandro Scagliotti,
   "Towards optimal control of ensembles of discrete-time systems", arXiv:2511.04230,
   https://arxiv.org/abs/2511.04230. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04230.Continuity
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Counterexamples for Source Discrepancies in `arXiv:2511.04230`

This module formalizes compiling counterexamples on genuine carriers under standard Lean axioms
for three mathematical discrepancies in Fiedler and Scagliotti, *Towards optimal control of
ensembles of discrete-time systems* (`arXiv:2511.04230`):

1. **Example 1 (`\label{ex:dteco:ecc:coercivity}`, `main.tex:334-338`)**: the paper asserts that
   `z ↦ C * dist z z₀ ^ q` is coercive on every locally compact metric space `(Z, d_Z)`. On the
   locally compact open interval `Z = Set.Ioo (0 : ℝ) 1` with `z₀ = 1 / 2` and `C = q = 1`, the
   strict sublevel `{z | 1 * dist z z₀ ^ 1 < 2}` is all of `Z`, whose closure `Z` is not compact.
2. **Lemma 3 (`\label{eq:ecc:continuityFinalCost}`, `main.tex:266, 272-276`)**: the terminal-cost
   continuity bound sums up to `m = M` (`∑_{m=0}^M γ̃_m(d_U(u(m), u'(m)))`) for `u, u' ∈ U^M`,
   evaluating `u(M)` and `u'(M)` outside their domain `Fin M = {0, ..., M - 1}` (already for
   `M = 1`, `m = 1` violates `1 < 1`), whereas `terminalCost_dist_le_sum` holds over `Fin M`.
3. **Corollary 1 (`\label{cor:ecc:convOfMin}`, `main.tex:621-629`)**: under `Assumptions 1–6` and
   `μ_k → μ`, a sequence `(u^{(k)})_k` of global minimizers of `u ↦ J̄_N(x̄₀, u, μ_k)` need not
   be precompact when `J̄_N(x̄₀, ·, μ) ≡ +∞` (which occurs when `μ` lacks first moments even
   though `Assumption 6` holds trivially for constant `μ_k = μ`).

## Main declarations

* `Papers.arxiv_2511_04230.counterexample_example1_locallyCompact_not_coercive`
* `Papers.arxiv_2511_04230.counterexample_lemma3_upper_index_boundary`
* `Papers.arxiv_2511_04230.counterexample_corollary1_unbounded_minimizers`

## Source correspondence

* `main.tex` (`arXiv:2511.04230`):
  - `\label{ex:dteco:ecc:coercivity}` (`main.tex:334-338`):
    `counterexample_example1_locallyCompact_not_coercive`
  - `\label{lem:dteoc:ecc:continuityCosts}`, `\label{eq:ecc:continuityFinalCost}`
    (`main.tex:266, 272-276`): `counterexample_lemma3_upper_index_boundary`
  - `\label{cor:ecc:convOfMin}` (`main.tex:621-629`):
    `counterexample_corollary1_unbounded_minimizers`
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04230

/-! ### Erratum 1: Non-Coercivity on Non-Proper Locally Compact Metric Spaces -/

section ErratumExample1

/-- **Counterexample to Example 1** (`\label{ex:dteco:ecc:coercivity}`, `main.tex:334-338`):
the open unit interval `Z = Set.Ioo (0 : ℝ) 1` is a locally compact metric space, yet for
`z₀ = 1 / 2` and `C = q = 1`, the distance-power functional `z ↦ C * dist z z₀ ^ q` fails
strict-sublevel coercivity (`IsPaperCoercive`). -/
theorem counterexample_example1_locallyCompact_not_coercive :
    LocallyCompactSpace (Set.Ioo (0 : ℝ) 1) ∧
      ¬ IsPaperCoercive
        (fun z : Set.Ioo (0 : ℝ) 1 ↦
          ENNReal.ofReal ((1 : ℝ) * dist z ⟨1 / 2, by norm_num⟩ ^ (1 : ℝ))) := by
  refine ⟨isOpen_Ioo.locallyCompactSpace, fun hcoerc ↦ ?_⟩
  let z₀ : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hcomp2 := hcoerc 2
  have hsub_univ :
      {z : Set.Ioo (0 : ℝ) 1 |
        ENNReal.ofReal ((1 : ℝ) * dist z z₀ ^ (1 : ℝ)) < ENNReal.ofReal 2} = Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Real.rpow_one, one_mul]
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hz0 : 0 < z.1 := z.2.1
    have hz1 : z.1 < 1 := z.2.2
    have hz₀_val : z₀.1 = 1 / 2 := rfl
    rw [hz₀_val]
    constructor <;> linarith
  rw [hsub_univ, closure_univ] at hcomp2
  have hcompact_ioo : IsCompact (Set.Ioo (0 : ℝ) 1) := by
    have himg := hcomp2.image continuous_subtype_val
    simpa only [Set.image_univ, Subtype.range_coe] using himg
  have hclosed_ioo : IsClosed (Set.Ioo (0 : ℝ) 1) := hcompact_ioo.isClosed
  have h0_mem_closure : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  rw [hclosed_ioo.closure_eq] at h0_mem_closure
  exact lt_irrefl (0 : ℝ) h0_mem_closure.1

end ErratumExample1

/-! ### Erratum 2: Out-of-Bounds Control Summation Index in Lemma 3 -/

section ErratumLemma3

/-- **Counterexample to Lemma 3** (`\label{eq:ecc:continuityFinalCost}`, `main.tex:266, 272-276`):
for horizon `M = 1`, finite-horizon controls `u, u' : Fin 1 → ℝ` are indexed solely by
`Fin 1 = {0}`, so the paper's upper summation index `m = M = 1` lies outside the control domain
(`¬ (1 < 1)`), whereas the repaired terminal-cost continuity bound (`terminalCost_dist_le_sum`)
sums over `Fin M` (`0 ≤ m ≤ M - 1`). -/
theorem counterexample_lemma3_upper_index_boundary :
    (∀ m : Fin 1, m = ⟨0, Nat.one_pos⟩) ∧
      ¬ ((1 : ℕ) < 1) ∧
      ∀ {f : ℝ → ℝ → ℝ → ℝ} {ℓ₀ : ℝ → ℝ → ℝ → ℝ} {ℓu : ℝ → ℝ} {F_N : ℝ → ℝ → ℝ},
        TransitionContinuityAssump f →
        LossContinuityAssump ℓ₀ ℓu F_N →
        ∃ γ : Fin 1 → (ℝ → ℝ), (∀ m, ODE.IsClassKInf (γ m)) ∧
          ∀ (x₀ θ : ℝ) (u u' : Fin 1 → ℝ),
            |F_N (stateTrajectory Nat.one_pos f u x₀ θ 1) θ -
              F_N (stateTrajectory Nat.one_pos f u' x₀ θ 1) θ| ≤
                ∑ m : Fin 1, γ m (dist (u m) (u' m)) := by
  refine ⟨fun m ↦ Fin.ext (Nat.lt_one_iff.mp m.2), Nat.lt_irrefl 1, ?_⟩
  intro f ℓ₀ ℓu F_N hf hℓ
  exact terminalCost_dist_le_sum Nat.one_pos hf hℓ

end ErratumLemma3

/-! ### Erratum 3: Non-Precompact Minimizer Sequences in Corollary 1 -/

section ErratumCorollary1

/-- Heavy-tailed discrete Borel measure `∑_{m=0}^∞ 2^{-(m+1)} δ_{2^{m+1}}` on `ℝ`. -/
private noncomputable def tailHeavyMeasure : Measure ℝ :=
  Measure.sum fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • Measure.dirac ((2 : ℝ) ^ (m + 1))

private theorem tailHeavyMeasure_univ : tailHeavyMeasure Set.univ = 1 := by
  rw [tailHeavyMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm :
      (fun m : ℕ ↦
        (((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • Measure.dirac ((2 : ℝ) ^ (m + 1))) Set.univ) =
        fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ m := by
    ext m
    simp [pow_succ']
  rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    calc
      (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹) - (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_two_add_inv_two]
      _ = (2 : ℝ≥0∞)⁻¹ := ENNReal.add_sub_cancel_right (by simp)
  rw [hsub]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

private theorem isProbabilityMeasure_tailHeavyMeasure :
    IsProbabilityMeasure tailHeavyMeasure where
  measure_univ := tailHeavyMeasure_univ

private theorem lintegral_abs_tailHeavyMeasure :
    ∫⁻ θ, ENNReal.ofReal |θ| ∂tailHeavyMeasure = ⊤ := by
  have hmeas : Measurable (fun θ : ℝ ↦ ENNReal.ofReal |θ|) :=
    continuous_abs.measurable.ennreal_ofReal
  rw [tailHeavyMeasure, lintegral_sum_measure]
  have hterm :
      (fun m : ℕ ↦
        ∫⁻ θ, ENNReal.ofReal |θ| ∂
          (((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • Measure.dirac ((2 : ℝ) ^ (m + 1)))) =
        fun _ : ℕ ↦ (1 : ℝ≥0∞) := by
    ext m
    rw [lintegral_smul_measure, lintegral_dirac' _ hmeas]
    have hpos : 0 ≤ (2 : ℝ) ^ (m + 1) := by positivity
    rw [abs_of_nonneg hpos, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [smul_eq_mul, ← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow]
  rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- **Counterexample to Corollary 1** (`\label{cor:ecc:convOfMin}`, `main.tex:621-629`): on
`X = U = Θ = ℝ` with horizon `N = 1`, `f(x, u, θ) = x + u`, `x̄₀(θ) = θ`, `ℓ₀(x, u, θ) = |x|`,
`ℓ_u(u) = |u|`, `F_N(x, θ) = 0`, and constant probability measure sequence
`μ_k = μ = Measure.sum (fun m ↦ 2^{-(m+1)} • dirac (2^{m+1}))`, all standing assumptions
(`Assumptions 1–6`) and weak convergence `μ_k → μ` hold, yet `J̄_1(x̄₀, u, μ) = +∞` for every
`u ∈ ℝ^1`, so the unbounded sequence `u^{(k)} = (k)` consists of global minimizers whose closure
is not compact. -/
theorem counterexample_corollary1_unbounded_minimizers :
    ∃ μ : ProbabilityMeasure ℝ,
      (μ : Measure ℝ) =
        Measure.sum (fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • Measure.dirac ((2 : ℝ) ^ (m + 1))) ∧
      let hN : 0 < 1 := Nat.one_pos
      let f : ℝ → ℝ → ℝ → ℝ := fun x u _ ↦ x + u
      let xBar₀ : ℝ → ℝ := fun θ ↦ θ
      let ℓ₀ : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ |x|
      let ℓu : ℝ → ℝ := fun u ↦ |u|
      let F_N : ℝ → ℝ → ℝ := fun _ _ ↦ 0
      let μ_seq : ℕ → ProbabilityMeasure ℝ := fun _ ↦ μ
      let u_seq : ℕ → (Fin 1 → ℝ) := fun k _ ↦ (k : ℝ)
      TransitionContinuityAssump f ∧
      LossContinuityAssump ℓ₀ ℓu F_N ∧
      MeasurabilityAssump f ℓ₀ F_N ∧
      StageCostCoercivityAssump ℓ₀ ℓu ∧
      AdditionalContinuityAssump f ℓ₀ F_N xBar₀ ∧
      IntegralTermsConvergenceAssump hN f ℓ₀ F_N xBar₀ μ_seq μ ∧
      Tendsto μ_seq atTop (𝓝 μ) ∧
      (∀ k : ℕ, ∀ u : Fin 1 → ℝ,
        avgCost hN f ℓ₀ ℓu F_N xBar₀ (u_seq k) (μ_seq k) ≤
          avgCost hN f ℓ₀ ℓu F_N xBar₀ u (μ_seq k)) ∧
      ¬ IsCompact (closure (Set.range u_seq)) := by
  let μ : ProbabilityMeasure ℝ := ⟨tailHeavyMeasure, isProbabilityMeasure_tailHeavyMeasure⟩
  refine ⟨μ, rfl, ?_⟩
  let hN : 0 < 1 := Nat.one_pos
  let f : ℝ → ℝ → ℝ → ℝ := fun x u _ ↦ x + u
  let xBar₀ : ℝ → ℝ := fun θ ↦ θ
  let ℓ₀ : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ |x|
  let ℓu : ℝ → ℝ := fun u ↦ |u|
  let F_N : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let μ_seq : ℕ → ProbabilityMeasure ℝ := fun _ ↦ μ
  let u_seq : ℕ → (Fin 1 → ℝ) := fun k _ ↦ (k : ℝ)
  have hAssump1 : TransitionContinuityAssump f := by
    refine ⟨id, id, ODE.isClassKInf_id, ODE.isClassKInf_id, fun x x' u u' _ ↦ ?_⟩
    simp only [f, id_eq, Real.dist_eq]
    calc
      |(x + u) - (x' + u')| = |(x - x') + (u - u')| := by ring_nf
      _ ≤ |x - x'| + |u - u'| := abs_add_le _ _
  have hAssump2 : LossContinuityAssump ℓ₀ ℓu F_N := by
    refine ⟨⟨id, id, ODE.isClassKInf_id, ODE.isClassKInf_id, fun x x' u u' _ ↦ ?_⟩,
      continuous_abs.lowerSemicontinuous, ⟨id, ODE.isClassKInf_id, fun x x' _ ↦ ?_⟩⟩
    · simp only [ℓ₀, id_eq]
      exact (abs_abs_sub_abs_le_abs_sub x x').trans (le_add_of_nonneg_right dist_nonneg)
    · simp [F_N, dist_nonneg]
  have hAssump3 : MeasurabilityAssump f ℓ₀ F_N := by
    refine ⟨fun u ↦ ?_, fun _ ↦ ?_, measurable_const⟩
    · exact (continuous_fst.add continuous_const).measurable
    · exact (continuous_abs.comp continuous_fst).measurable
  have hAssump4 : StageCostCoercivityAssump ℓ₀ ℓu := by
    refine ⟨fun u ↦ |u|, abs_nonneg, ?_, fun x u _ ↦ le_add_of_nonneg_right (abs_nonneg x)⟩
    have hcoerc := isCoerciveFunctional_ofReal_mul_dist_rpow (0 : ℝ) zero_lt_one zero_lt_one
    have heq :
        (fun u : ℝ ↦ ENNReal.ofReal (1 * dist u 0 ^ (1 : ℝ))) =
          fun u : ℝ ↦ ENNReal.ofReal |u| := by
      ext u
      simp
    rwa [heq] at hcoerc
  have hAssump5 : AdditionalContinuityAssump f ℓ₀ F_N xBar₀ :=
    ⟨continuous_id, continuous_fst.add (continuous_fst.comp continuous_snd),
      continuous_abs.comp continuous_fst, continuous_const⟩
  have hAssump6 : IntegralTermsConvergenceAssump hN f ℓ₀ F_N xBar₀ μ_seq μ :=
    fun _ ↦ ⟨fun _ ↦ tendsto_const_nhds, tendsto_const_nhds⟩
  have hTendsto : Tendsto μ_seq atTop (𝓝 μ) := tendsto_const_nhds
  have hAvgTop : ∀ u : Fin 1 → ℝ, avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ = ⊤ := by
    intro u
    rw [avgCost_def]
    have hintegrand :
        (fun θ : ℝ ↦ ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ)) =
          fun θ : ℝ ↦ ENNReal.ofReal |u ⟨0, hN⟩| + ENNReal.ofReal |θ| := by
      ext θ
      simp only [totalCost_def, Fin.sum_univ_one, xBar₀, ℓ₀, ℓu, F_N, add_zero]
      exact ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    rw [hintegrand, lintegral_add_left measurable_const]
    have htail : (μ : Measure ℝ) = tailHeavyMeasure := rfl
    rw [htail, lintegral_abs_tailHeavyMeasure, add_top]
  have hMin :
      ∀ k : ℕ, ∀ u : Fin 1 → ℝ,
        avgCost hN f ℓ₀ ℓu F_N xBar₀ (u_seq k) (μ_seq k) ≤
          avgCost hN f ℓ₀ ℓu F_N xBar₀ u (μ_seq k) := by
    intro k u
    simp only [μ_seq, hAvgTop, le_rfl]
  have hNotCompact : ¬ IsCompact (closure (Set.range u_seq)) := by
    intro hcomp
    have hcomp_img :
        IsCompact ((fun u : Fin 1 → ℝ ↦ u ⟨0, Nat.one_pos⟩) '' closure (Set.range u_seq)) :=
      hcomp.image (continuous_apply (⟨0, Nat.one_pos⟩ : Fin 1))
    obtain ⟨C, hC⟩ := hcomp_img.isBounded.exists_norm_le
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hmem :
        u_seq k ⟨0, Nat.one_pos⟩ ∈
          (fun u : Fin 1 → ℝ ↦ u ⟨0, Nat.one_pos⟩) '' closure (Set.range u_seq) :=
      ⟨u_seq k, subset_closure (Set.mem_range_self k), rfl⟩
    have hle := hC _ hmem
    have hval : ‖u_seq k ⟨0, Nat.one_pos⟩‖ = (k : ℝ) := by
      simp [u_seq]
    linarith
  exact ⟨hAssump1, hAssump2, hAssump3, hAssump4, hAssump5, hAssump6, hTendsto, hMin, hNotCompact⟩

end ErratumCorollary1

end Papers.arxiv_2511_04230
