module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences
public import Papers.arxiv_2507_11387.EnergyFourier
public import Papers.arxiv_2507_11387.NegEnergyFourier

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2507_11387.ProuhetTarryEscott

/-! # Fourier–Energy Comparisons and Dominated Differentiability
Formalization of Section 7.1.3 Fourier–energy comparison corollaries and dominated
differentiability (`arXiv:2507.11387v1`), under standard Lean axioms (see `GaussianShiftDiff`,
`NegEnergyUStat`, and `NegEnergyComplexity` for Gaussian shift differentiability,
unbiased-gradient repairs, and negative-power complexity). -/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators
namespace Papers.arxiv_2507_11387

private lemma derivWithin_eqOn_nhds {f g : ℝ → ℝ} {I s : Set ℝ} {θ : ℝ} (hs : s ∈ 𝓝[I] θ)
    (hθ : θ ∈ s) (h : ∀ t ∈ s, f t = g t) : derivWithin f I θ = derivWithin g I θ :=
  Filter.EventuallyEq.derivWithin_eq (eventually_of_mem hs h) (h θ hθ)
private lemma fiber_eq_moments {n k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) ≤ α)
    (hk' : α < 2 * (k : ℝ) + 2) {μ₀ ρ η : ProbMeasure n} (hρ : ρ ∈ energyMomentFiber n α μ₀)
    (hη : η ∈ energyMomentFiber n α μ₀) : EqualMomentsUpTo k ρ η := by
  simpa only [floor_half_toNat_eq hk hk'] using hρ.2.trans hη.2.symm

/-! ### Section 1: Fourier–Metric Comparison Corollaries -/

/-- For `α > 0`, `fourierDiv (n + α)` is `(α / 2)`-scale sensitive on finite-`ℱ_{n+α}` laws. -/
theorem isScaleSensitiveOn_fourierDiv_add (n : ℕ) {α : ℝ} (hα : 0 < α) (μ₀ : ProbMeasure n) :
    IsScaleSensitiveOn (fourierDiv ((n : ℝ) + α) (n := n)) (α / 2)
      {μ : ProbMeasure n | fourierSqEDist ((n : ℝ) + α) μ μ₀ < ⊤} := by
  rw [show α / 2 = ((n : ℝ) + α - (n : ℝ)) / 2 by ring]
  exact isScaleSensitiveOn_fourierDiv (n := n) (s := (n : ℝ) + α) (by linarith) μ₀

/-- `fourierDiv (n + α)` (`0 < α < 2(l + 1)`) is `(α / 2)`-scale sensitive on moment fibers. -/
theorem isScaleSensitiveOn_fourierDiv_add_momentFiber (n l : ℕ) [NeZero n] {α : ℝ} (hα : 0 < α)
    (hal : α < 2 * (l + 1 : ℝ)) (μ₀ : ProbMeasure n) :
    IsScaleSensitiveOn (fourierDiv ((n : ℝ) + α) (n := n)) (α / 2)
      {μ : ProbMeasure n | HasRealMoment (l + 1 : ℝ) μ ∧ EqualMomentsUpTo l μ μ₀} := by
  rw [show α / 2 = ((n : ℝ) + α - (n : ℝ)) / 2 by ring]
  exact isScaleSensitiveOn_fourierDiv_momentFiber (n := n) (l := l) (s := (n : ℝ) + α)
    (by linarith) (by linarith) μ₀

/-- `energyDiv α` (`0 < α < 2`, `n ≥ 1`) is not scale-invariant on `{μ | HasRealMoment α μ}`. -/
theorem not_isScaleInvariantOn_energyDiv_pos (n : ℕ) [NeZero n] {α : ℝ} (h0 : 0 < α) (h2 : α < 2) :
    ¬ IsScaleInvariantOn (energyDiv α) {μ : ProbMeasure n | HasRealMoment α μ} := by
  intro hI; let μ : ProbMeasure n := probDirac (EuclideanSpace.single 0 1)
  have hμ : HasRealMoment α μ :=
    hasRealMoment_iff.mpr (probDirac_toMeasure _ ▸ integrable_dirac eNorm_lt_top)
  refine not_isDivMetricOn_and_isScaleInvariantOn_of_exists ⟨μ, hμ, fun _ ↦ 2,
    isPosDiag_const zero_lt_two, by simpa [probDiagScale_const] using hμ.probScale h0.le 2,
    fun heq ↦ ?_⟩ ⟨isDivMetricOn_energyDiv_pos h0 h2, hI⟩
  have h := congrArg (fun ρ : ProbMeasure n ↦ (∫ z : EuclidVec n, z ∂(ρ : Measure _)) 0) heq
  rw [probDiagScale_const, probScale_toMeasure, probDirac_toMeasure, Measure.map_dirac'
    (continuous_const_smul 2).measurable, integral_dirac, integral_dirac] at h; simp at h

/-- `energyDiv (-β)` (`0 < β < n`) is not scale-invariant on its `L^p` density domain. -/
theorem not_isScaleInvariantOn_energyDiv_neg (n : ℕ) [NeZero n] {β : ℝ}
    (hβ0 : 0 < β) (hβn : β < n) :
    ¬ IsScaleInvariantOn (energyDiv (-β))
      {μ : ProbMeasure n | HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) μ} := by
  intro hI
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (negEnergyExponent n β) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_lt_negEnergyExponent hβ0 hβn).le
  have hμ := stdGaussianProb_hasDensityInLp n hp1
  exact not_isDivMetricOn_and_isScaleInvariantOn_of_exists
    ⟨stdGaussianProb n, hμ, fun _ ↦ 2, isPosDiag_const zero_lt_two,
      by rw [probDiagScale_const]; exact hμ.probScale two_ne_zero,
      probDiagScale_nontrivial⟩
    ⟨isDivMetricOn_energyDiv_neg hβ0 hβn, hI⟩

/-- `fourierDiv (n + α)` (`0 < α < 2`) is not scale-invariant on its finite `probDirac 0` domain. -/
theorem not_isScaleInvariantOn_fourierDiv_add (n : ℕ) [NeZero n] {α : ℝ}
    (h0 : 0 < α) (h2 : α < 2) :
    ¬ IsScaleInvariantOn (fourierDiv ((n : ℝ) + α))
      {μ : ProbMeasure n | fourierSqEDist ((n : ℝ) + α) μ (probDirac 0) < ⊤} := by
  intro hI
  let μ : ProbMeasure n := probDirac (EuclideanSpace.single 0 1)
  have hdir (x : EuclidVec n) : HasRealMoment 1 (probDirac x) := by
    rw [hasRealMoment_iff, probDirac_toMeasure]; exact integrable_dirac eNorm_lt_top
  have hmem {ρ : ProbMeasure n} (hρ : HasRealMoment 1 ρ) :
      fourierSqEDist ((n : ℝ) + α) ρ (probDirac 0) < ⊤ :=
    fourierSqEDist_lt_top_of_equalMomentsUpTo (l := 0) (r := 1) (by linarith) (by linarith)
      (by norm_num) (by norm_num) (equalMomentsUpTo_zero ρ (probDirac 0)) hρ (hdir 0)
  have hμ1 : HasRealMoment 1 μ := hdir (EuclideanSpace.single 0 1)
  refine not_isDivMetricOn_and_isScaleInvariantOn_of_exists ⟨μ, hmem hμ1, fun _ ↦ 2,
    isPosDiag_const zero_lt_two,
    by rw [probDiagScale_const]; exact hmem (hμ1.probScale zero_le_one 2),
    fun heq ↦ ?_⟩ ⟨isDivMetricOn_fourierDiv ((n : ℝ) + α) (probDirac 0), hI⟩
  have h := congrArg (fun ρ : ProbMeasure n ↦ (∫ z : EuclidVec n, z ∂(ρ : Measure _)) 0) heq
  rw [probDiagScale_const, probScale_toMeasure, probDirac_toMeasure, Measure.map_dirac'
    (continuous_const_smul 2).measurable, integral_dirac, integral_dirac] at h; simp at h

/-- For `α > 0` and `n ≥ 1`, `fourierDiv (n + α)` is not globally scale-invariant. -/
theorem not_isScaleInvariant_fourierDiv_add (n : ℕ) [NeZero n] {α : ℝ} (hα : 0 < α) :
    ¬ IsScaleInvariant (fourierDiv ((n : ℝ) + α) (n := n)) := by
  intro hI
  let l : ℕ := Int.toNat (Int.floor (α / 2))
  have hl_nonneg : 0 ≤ Int.floor (α / 2) := Int.floor_nonneg.mpr (half_pos hα).le
  have hl_cast : (l : ℝ) = (Int.floor (α / 2) : ℝ) := by
    dsimp only [l]; exact_mod_cast Int.toNat_of_nonneg hl_nonneg
  have h_lt : α < 2 * (l + 1 : ℝ) := by
    rw [hl_cast]; linarith [Int.lt_floor_add_one (α / 2)]
  let μ : ProbMeasure n := pteMeasA n l
  let ν : ProbMeasure n := pteMeasB n l
  have hμ_mom : HasRealMoment (l + 1 : ℝ) μ := by
    dsimp only [μ]; rw [pteMeasA_def]
    exact hasRealMoment_empiricalMeasureN (l + 1 : ℝ) (by positivity) _
  have hν_mom : HasRealMoment (l + 1 : ℝ) ν := by
    dsimp only [ν]; rw [pteMeasB_def]
    exact hasRealMoment_empiricalMeasureN (l + 1 : ℝ) (by positivity) _
  have heq_mom : EqualMomentsUpTo l μ ν := equalMomentsUpTo_pteMeas n l
  have hfin : fourierSqEDist ((n : ℝ) + α) μ ν < ⊤ :=
    fourierSqEDist_lt_top_of_equalMomentsUpTo (l := l) (r := l + 1)
      (by linarith) (by linarith) (by linarith) le_rfl heq_mom hμ_mom hν_mom
  have hM := isDivMetricOn_fourierDiv_momentFiber (n := n) (l := l) (s := (n : ℝ) + α)
    (by linarith) (by linarith) μ
  have hμ_mem : μ ∈ {ρ : ProbMeasure n | HasRealMoment (l + 1 : ℝ) ρ ∧ EqualMomentsUpTo l ρ μ} :=
    ⟨hμ_mom, EqualMomentsUpTo.refl l μ heq_mom.1⟩
  have hν_mem : ν ∈ {ρ : ProbMeasure n | HasRealMoment (l + 1 : ℝ) ρ ∧ EqualMomentsUpTo l ρ μ} :=
    ⟨hν_mom, heq_mom.symm⟩
  have hnz : fourierDiv ((n : ℝ) + α) μ ν ≠ 0 := fun h ↦
    pteMeasA_ne_pteMeasB n l ((hM.eq_zero_iff μ hμ_mem ν hν_mem).mp h)
  have hpos : 0 < fourierDiv ((n : ℝ) + α) μ ν :=
    lt_of_le_of_ne (fourierDiv_nonneg _ _ _) hnz.symm
  have hinv := hI (isPosDiag_const (n := n) zero_lt_two) (isPosDiag_const (n := n) zero_lt_two)
    μ (mem_univ _) ν (mem_univ _)
  rw [probDiagScale_const 2 μ, probDiagScale_const 2 ν,
    fourierDiv_probScale_ne_zero ((n : ℝ) + α) two_ne_zero μ ν hfin,
    abs_of_pos zero_lt_two, show ((n : ℝ) + α - (n : ℝ)) / 2 = α / 2 by ring] at hinv
  have hpow : (1 : ℝ) < (2 : ℝ) ^ (α / 2) := Real.one_lt_rpow one_lt_two (half_pos hα)
  linarith [mul_lt_mul_of_pos_right hpow hpos]

/-- `fourierDiv s` (`s ≥ n + 2`) is convex-convolution sub-additive on matching moment fibers. -/
theorem isConvexConvSubadditiveOn_fourierDiv_momentFiber {n l : ℕ} [NeZero n] {s : ℝ}
    (hs : (n : ℝ) + 2 ≤ s) (hsl : s - n < 2 * (l + 1 : ℝ)) (μ₀ : ProbMeasure n) :
    IsConvexConvSubadditiveOn (fourierDiv s)
      {μ : ProbMeasure n | HasRealMoment (l + 1 : ℝ) μ ∧ EqualMomentsUpTo l μ μ₀} := by
  intro lam hlam μ hμ ν hν ρ hρ η hη
  have h1 := Real.sqrt_pos.mpr hlam.1; have h2 := Real.sqrt_pos.mpr (sub_pos.mpr hlam.2)
  have hfin {a b : ProbMeasure n} (ha : HasRealMoment (l + 1 : ℝ) a ∧ EqualMomentsUpTo l a μ₀)
      (hb : HasRealMoment (l + 1 : ℝ) b ∧ EqualMomentsUpTo l b μ₀) (c : ℝ) :=
    fourierSqEDist_lt_top_of_equalMomentsUpTo (s := s) (by linarith) hsl (by linarith) le_rfl
      ((ha.2.trans hb.2.symm).probScale (√c)) (ha.1.probScale (by positivity) _)
      (hb.1.probScale (by positivity) _)
  have hp {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :=
    (rpow_le_rpow_of_exponent_ge hc hc1 (by linarith : 1 ≤ (s - n) / 2)).trans_eq (rpow_one c)
  refine (fourierDiv_probConv_le (hfin hμ hν lam) (hfin hρ hη (1 - lam))).trans ?_
  rw [fourierDiv_probScale_ne_zero s h1.ne' μ ν (by simpa using hfin hμ hν 1),
    fourierDiv_probScale_ne_zero s h2.ne' ρ η (by simpa using hfin hρ hη 1),
    abs_of_pos h1, abs_of_pos h2]
  exact add_le_add (mul_le_mul_of_nonneg_right (hp h1 (sqrt_le_one.mpr hlam.2.le))
    (fourierDiv_nonneg _ _ _)) (mul_le_mul_of_nonneg_right (hp h2 (sqrt_le_one.mpr
    (by linarith [hlam.1]))) (fourierDiv_nonneg _ _ _))

private lemma differentiableWithinAt_iff_of_eqOn_mul {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    {I : Set ℝ} {θ : ℝ} (hθ : θ ∈ I) (heq : EqOn g (fun t ↦ c * f t) I) :
    DifferentiableWithinAt ℝ f I θ ↔ DifferentiableWithinAt ℝ g I θ :=
  ⟨fun hd ↦ (hd.const_mul c).congr heq (heq hθ), fun hd ↦ (hd.const_mul c⁻¹).congr
    (fun _ ht ↦ by rw [heq ht, inv_mul_cancel_left₀ hc.ne'])
    (by rw [heq hθ, inv_mul_cancel_left₀ hc.ne'])⟩

/-- In `2k < α < 2k + 2`, differentiability of `fourierDiv (n + α)` and `energyDiv α` agree. -/
theorem differentiableWithinAt_fourierDiv_iff_energyDiv_pos {n k : ℕ} {α : ℝ}
    (hk : 2 * (k : ℝ) < α) (hk' : α < 2 * (k : ℝ) + 2) {μ₀ Q : ProbMeasure n}
    {P : ℝ → ProbMeasure n} {I : Set ℝ} {θ : ℝ} (hQ : Q ∈ energyMomentFiber n α μ₀)
    (hP : ∀ t ∈ I, P t ∈ energyMomentFiber n α μ₀) (hθ : θ ∈ I) :
    DifferentiableWithinAt ℝ (fun t ↦ fourierDiv ((n : ℝ) + α) (P t) Q) I θ ↔
      DifferentiableWithinAt ℝ (fun t ↦ energyDiv α (P t) Q) I θ :=
  differentiableWithinAt_iff_of_eqOn_mul (Real.sqrt_pos.mpr (invEnergyFourierConst_pos (n := n)
    hk hk')) hθ fun t ht ↦ invEnergyFourierConst_def n α ▸ higherEnergyFourier_eq hk hk'
    (hP t ht).1 hQ.1 (fiber_eq_moments hk.le hk' (hP t ht) hQ)

/-- For `0 < β < n`, differentiability of `fourierDiv (n - β)` and `energyDiv (-β)` agree. -/
theorem differentiableWithinAt_fourierDiv_iff_energyDiv_neg {n : ℕ} [NeZero n] {β : ℝ}
    (hβ0 : 0 < β) (hβn : β < n) {Q : ProbMeasure n} {P : ℝ → ProbMeasure n} {I : Set ℝ} {θ : ℝ}
    (hQ : HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) Q)
    (hP : ∀ t ∈ I, HasDensityInLp (ENNReal.ofReal (negEnergyExponent n β)) (P t)) (hθ : θ ∈ I) :
    DifferentiableWithinAt ℝ (fun t ↦ fourierDiv ((n : ℝ) - β) (P t) Q) I θ ↔
      DifferentiableWithinAt ℝ (fun t ↦ energyDiv (-β) (P t) Q) I θ :=
  differentiableWithinAt_iff_of_eqOn_mul (Real.sqrt_pos.mpr (negEnergyFourierConst_pos hβ0 hβn))
    hθ fun t ht ↦ energyDiv_neg_eq_fourier hβ0 hβn (hP t ht) hQ

private lemma hasUnbiasedGradientOn_of_eq_mul {n : ℕ} {D₁ D₂ : ProbDiv n}
    {S : Set (ProbMeasure n)} {c : ℝ} (hc : c ≠ 0) (hrel : ∀ μ ∈ S, ∀ ν ∈ S, D₁ μ ν = c * D₂ μ ν)
    (hD₂ : HasUnbiasedGradientOn D₂ S) : HasUnbiasedGradientOn D₁ S := by
  intro N _ μ hμ ν I θ hθ hν hemp hx_diff hμ_diff hint
  have hrew (ρ) (hρ : ρ ∈ S) : (fun t ↦ D₂ ρ (ν t)) =ᶠ[𝓝[I] θ] fun t ↦ c⁻¹ * D₁ ρ (ν t) :=
    eventually_nhdsWithin_of_forall fun t ht ↦ by dsimp; rw [hrel ρ hρ _ (hν t ht),
      inv_mul_cancel_left₀ hc]
  have h0 (ρ) (hρ : ρ ∈ S) : D₂ ρ (ν θ) = c⁻¹ * D₁ ρ (ν θ) := by
    rw [hrel ρ hρ _ (hν θ hθ), inv_mul_cancel_left₀ hc]
  have hd (ρ) (hρ : ρ ∈ S) := ((hrew ρ hρ).derivWithin_eq (h0 ρ hρ)).trans
    (derivWithin_const_mul_field (v := fun t ↦ D₁ ρ (ν t)) c⁻¹)
  have res := hD₂ N μ hμ ν I θ hθ hν hemp (fun x ↦ ((hx_diff x).const_mul _).congr_of_eventuallyEq
    (hrew _ (hemp x)) (h0 _ (hemp x))) ((hμ_diff.const_mul _).congr_of_eventuallyEq (hrew μ hμ)
    (h0 μ hμ)) (by simp_rw [hd _ (hemp _)]; exact hint.const_mul _)
  simp_rw [hd _ (hemp _), hd μ hμ] at res; rw [integral_const_mul] at res
  exact mul_left_cancel₀ (inv_ne_zero hc) res
private lemma fourierSq_eq_mul_energySq {n k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) < α)
    (hk' : α < 2 * (k : ℝ) + 2) {ρ η : ProbMeasure n} (hρ : HasRealMoment α ρ)
    (hη : HasRealMoment α η) (heq : EqualMomentsUpTo k ρ η) :
    (fourierDiv ((n : ℝ) + α) ρ η) ^ 2 = energyFourierConst n α * energySq α ρ η := by
  have hc := energyFourierConst_pos (n := n) hk hk'
  have hpos := congrArg (· ^ 2) (higherEnergyFourier_eq hk hk' hρ hη heq)
  rw [mul_pow, sq_sqrt (inv_nonneg.mpr hc.le), energyDiv_sq] at hpos
  rw [hpos, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
private lemma derivWithin_fourierSq_eq {n k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) < α)
    (hk' : α < 2 * (k : ℝ) + 2) {ρ : ProbMeasure n} {ν : ℝ → ProbMeasure n} {I s : Set ℝ}
    {θ : ℝ} (hs_mem : s ∈ 𝓝[I] θ) (hθs : θ ∈ s) (hρ : HasRealMoment α ρ)
    (hν : ∀ t ∈ s, HasRealMoment α (ν t)) (heq : ∀ t ∈ s, EqualMomentsUpTo k ρ (ν t)) :
    derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + α) ρ (ν t)) ^ 2) I θ =
      energyFourierConst n α * derivWithin (fun t ↦ energySq α ρ (ν t)) I θ := by
  rw [derivWithin_eqOn_nhds hs_mem hθs fun t ht ↦ fourierSq_eq_mul_energySq hk hk' hρ
    (hν t ht) (heq t ht), derivWithin_const_mul_field]

/-- Equivalence of `HasUnbiasedGradientOn` for `(fourierDiv (n + α)) ^ 2` and `energySq α`. -/
theorem hasUnbiasedGradientOn_fourierSq_iff_energySq {n : ℕ} {α : ℝ} (h0 : 0 < α) (h2 : α < 2)
    {S : Set (ProbMeasure n)} (hS : ∀ μ ∈ S, HasRealMoment α μ) :
    HasUnbiasedGradientOn (fun μ ν ↦ (fourierDiv ((n : ℝ) + α) μ ν) ^ 2) S ↔
      HasUnbiasedGradientOn (energySq α) S := by
  have hc := energyFourierConst_pos (n := n) (k := 0) (by simpa using h0) (by simpa using h2)
  have hrel (ρ hρ η hη) := fourierSq_eq_mul_energySq (k := 0) (by simpa using h0)
    (by simpa using h2) (hS ρ hρ) (hS η hη) (equalMomentsUpTo_zero ρ η)
  exact ⟨fun h ↦ hasUnbiasedGradientOn_of_eq_mul (inv_ne_zero hc.ne')
    (fun ρ hρ η hη ↦ by rw [hrel ρ hρ η hη, inv_mul_cancel_left₀ hc.ne']) h,
    hasUnbiasedGradientOn_of_eq_mul hc.ne' hrel⟩

/-- For `0 < α < 2`, `(fourierDiv (n + α)) ^ 2` has unbiased empirical gradients. -/
theorem fourierSq_unbiasedGradient {n N : ℕ} [NeZero N] {α : ℝ} (h0 : 0 < α) (h2 : α < 2)
    {μ : ProbMeasure n} (hμ : HasRealMoment α μ) {ν : ℝ → ProbMeasure n}
    {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s) (hν : ∀ t ∈ s, HasRealMoment α (ν t))
    (hF_diff : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s, HasDerivWithinAt
      (fun r ↦ energyCrossIntegral α (probDirac u) (ν r)) (F' t u) s t)
    (hF'_meas : AEStronglyMeasurable (F' θ) (μ : Measure _))
    (h_bound : ∀ᵐ u ∂(μ : Measure _), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (μ : Measure _))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (ν t) (ν t)) I θ) :
    ∫ x : Fin N → EuclidVec n, derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + α)
        (empiricalMeasureN x) (ν t)) ^ 2) I θ
      ∂(Measure.pi fun _ : Fin N ↦ (μ : Measure (EuclidVec n))) =
      derivWithin (fun t ↦ (fourierDiv ((n : ℝ) + α) μ (ν t)) ^ 2) I θ := by
  have hd (ρ) (hρ : HasRealMoment α ρ) := derivWithin_fourierSq_eq (k := 0) (by simpa using h0)
    (by simpa using h2) hs_mem hθs hρ hν fun t _ ↦ equalMomentsUpTo_zero ρ (ν t)
  simp_rw [hd _ (hasRealMoment_empiricalMeasureN α h0.le _), hd μ hμ, integral_const_mul,
    energySq_unbiasedGradient h0 h2 hμ hs_mem hs_conv hθs hν hF_diff hF'_meas h_bound hbound_int
      hself_diff]

/-! ### Section 2: Positive Differentiability Theorems -/

/-- Dominated diff. of cross and self terms yields differentiability of `energySq α`. -/
theorem differentiableWithinAt_energySq_of_dominated {n k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) < α)
    (hk' : α < 2 * (k : ℝ) + 2) {μ₀ Q : ProbMeasure n} {P : ℝ → ProbMeasure n}
    {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s) (hQ : Q ∈ energyMomentFiber n α μ₀)
    (hP : ∀ t ∈ s, P t ∈ energyMomentFiber n α μ₀) (hF_diff : ∀ᵐ u ∂(Q : Measure _), ∀ t ∈ s,
      HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (P r)) (F' t u) s t)
    (hF'_meas : AEStronglyMeasurable (F' θ) (Q : Measure _))
    (h_bound : ∀ᵐ u ∂(Q : Measure _), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (Q : Measure _))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (P t) (P t)) I θ) :
    DifferentiableWithinAt ℝ (fun t ↦ energySq α (P t) Q) I θ := by
  have hcross : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (P t) Q) I θ := by
    simpa only [energyCrossIntegral_symm α _ Q] using (hasDerivWithinAt_energyCrossIntegral_left
      (lt_of_le_of_lt (by positivity) hk).le hQ.1 hs_mem hs_conv hθs (fun t ht ↦ (hP t ht).1)
      hF_diff hF'_meas h_bound hbound_int).2.differentiableWithinAt
  have heq (t) (ht : t ∈ s) := energySq_eq_rawEnergyQuadForm_of_equalMomentsUpTo hk hk'
    (hP t ht).1 hQ.1 (fiber_eq_moments hk.le hk' (hP t ht) hQ)
  refine (by simp_rw [rawEnergyQuadForm_def]; exact (((hcross.const_mul 2).sub hself_diff).sub
    (differentiableWithinAt_const _)).const_mul _ : DifferentiableWithinAt ℝ
      (fun t ↦ rawEnergyQuadForm α (P t) Q) I θ).congr_of_eventuallyEq
    (eventually_of_mem hs_mem heq) (heq θ hθs)

/-- Away from `P θ = Q`, dominated differentiability yields differentiability of `energyDiv α`. -/
theorem differentiableWithinAt_energyDiv_of_dominated {n k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) < α)
    (hk' : α < 2 * (k : ℝ) + 2) {μ₀ Q : ProbMeasure n} {P : ℝ → ProbMeasure n}
    {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s) (hQ : Q ∈ energyMomentFiber n α μ₀)
    (hP : ∀ t ∈ s, P t ∈ energyMomentFiber n α μ₀) (hne : P θ ≠ Q) (hF_diff : ∀ᵐ u ∂(Q :
      Measure _), ∀ t ∈ s, HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (P r))
      (F' t u) s t) (hF'_meas : AEStronglyMeasurable (F' θ) (Q : Measure _))
    (h_bound : ∀ᵐ u ∂(Q : Measure _), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (Q : Measure _))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (P t) (P t)) I θ) :
    DifferentiableWithinAt ℝ (fun t ↦ energyDiv α (P t) Q) I θ := by
  simp_rw [energyDiv_def]
  exact (differentiableWithinAt_energySq_of_dominated hk hk' hs_mem hs_conv hθs hQ hP hF_diff
    hF'_meas h_bound hbound_int hself_diff).sqrt fun h ↦ hne (((isDivMetricOn_energyDiv_momentFiber
      hk hk' μ₀).eq_zero_iff (P θ) (hP θ hθs) Q hQ).mp (by rw [energyDiv_def, h, sqrt_zero]))

/-- Away from `P θ = Q`, dominated differentiability yields diff. of `fourierDiv (n + α)`. -/
theorem differentiableWithinAt_fourierDiv_of_dominated {n k : ℕ} {α : ℝ} (hk : 2 * (k : ℝ) < α)
    (hk' : α < 2 * (k : ℝ) + 2) {μ₀ Q : ProbMeasure n} {P : ℝ → ProbMeasure n}
    {F' : ℝ → EuclidVec n → ℝ} {bound : EuclidVec n → ℝ} {I s : Set ℝ} {θ : ℝ}
    (hs_mem : s ∈ 𝓝[I] θ) (hs_conv : Convex ℝ s) (hθs : θ ∈ s) (hQ : Q ∈ energyMomentFiber n α μ₀)
    (hP : ∀ t ∈ s, P t ∈ energyMomentFiber n α μ₀) (hne : P θ ≠ Q) (hF_diff : ∀ᵐ u ∂(Q :
      Measure _), ∀ t ∈ s, HasDerivWithinAt (fun r ↦ energyCrossIntegral α (probDirac u) (P r))
      (F' t u) s t) (hF'_meas : AEStronglyMeasurable (F' θ) (Q : Measure _))
    (h_bound : ∀ᵐ u ∂(Q : Measure _), ∀ t ∈ s, ‖F' t u‖ ≤ bound u)
    (hbound_int : Integrable bound (Q : Measure _))
    (hself_diff : DifferentiableWithinAt ℝ (fun t ↦ energyCrossIntegral α (P t) (P t)) I θ) :
    DifferentiableWithinAt ℝ (fun t ↦ fourierDiv ((n : ℝ) + α) (P t) Q) I θ := by
  have heq (t) (ht : t ∈ s) : fourierDiv ((n : ℝ) + α) (P t) Q =
      (√(invEnergyFourierConst n α))⁻¹ * energyDiv α (P t) Q := by
    rw [invEnergyFourierConst_def, higherEnergyFourier_eq hk hk' (hP t ht).1 hQ.1
      (fiber_eq_moments hk.le hk' (hP t ht) hQ), ← invEnergyFourierConst_def,
      inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (invEnergyFourierConst_pos (n := n) hk hk')).ne']
  exact ((differentiableWithinAt_energyDiv_of_dominated hk hk' hs_mem hs_conv hθs hQ hP hne
    hF_diff hF'_meas h_bound hbound_int hself_diff).const_mul _).congr_of_eventuallyEq
    (eventually_of_mem hs_mem heq) (heq θ hθs)

end Papers.arxiv_2507_11387
