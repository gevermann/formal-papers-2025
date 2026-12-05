module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22784/README.md.
-/

public import Papers.arxiv_2503_22784.Duality
public import Papers.arxiv_2503_22784.DualGraphDecomposition

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed

/-!
# Converse Dual Master ODE, Canonical `Λ`-Free Duality, and Coalescing Equilibria

This module completes the duality-to-ODE equivalence, provides canonical `Λ`-free and `C¹`
`K`-free interfaces for dynamical duality and the master proximity ODE, and proves the coalescing
Laplace-transform representation of proximity equilibria together with its transitivity and
two-population specializations:

1. **Converse dual derivation of the master proximity ODE (`cor:ODE`, `eq:LinSysGenProx`)**:
   `hasDerivWithinAt_of_dualRel` and `hasDerivAt_of_dualRel`, differentiating any continuous
   trajectory satisfying the dynamical duality identity via backward semigroup shift-invariance.
2. **Canonical `Λ`-free uniformization rate and `C¹` `K`-free duality interfaces**:
   `canonicalPairUnifRate`, `canonicalAncestralLineagePair`, `canonicalCoalescenceTime`,
   `moranProximityFlow_eq_canonicalDualRel`, `moranProximityFlow_eq_canonicalDualRel_of_det`,
   `hasDerivWithinAt_of_canonicalDualRel`, `hasDerivAt_of_canonicalDualRel`, and
   `ContDiffOn ℝ 1 h (Set.Icc 0 1)` specializations with zero auxiliary uniformization or
   Lipschitz binders (`moranProximityFlow_eq_canonicalDualRel_of_contDiffOn`,
   `moranProximityFlow_eq_canonicalDualRel_of_det_contDiffOn`,
   `hasDerivAt_moranProximityFlow_of_contDiffOn`).
3. **Coalescing fixed-point theorem (`thm:FixPtPb`, `app:FxPtPb`) and probabilistic transitivity
   (`rem:transitivity`)**:
   `equilibriumPairUnifRate`, `equilibriumLineagePair`, `equilibriumCoalescenceTime`,
   `equilibriumProximity_eq_expect_exp_coalescenceTime`, and
   `pos_of_equilibriumCoalescenceTime_lt_top_pos`.
4. **Two-population coalescing Laplace fixed-point formula (`sec:2pop`, `eq:FxPtPb_dim2`)**:
   `twoPopMigration`, `departureRate_coalescingPairGenerator_twoPop`,
   `integral_exp_equilibriumCoalescenceTime_twoPop`, and `equilibrium_twoPop_eq_div`.

## Source correspondence

- `main.tex` (`arXiv:2503.22784v3`):
  - Section `\label{sec:2pop}` (lines 654–668): `\eqref{eq:FxPtPb_dim2}`
    (`integral_exp_equilibriumCoalescenceTime_twoPop`, `equilibrium_twoPop_eq_div`).
  - Section `\label{chap:with_threshold}` (line 721) and Section `\label{sec:eq_stab}`
    (lines 1852–1867): Theorem `\ref{thm:FixPtPb}` (`\eqref{app:FxPtPb}`,
    `equilibriumProximity_eq_expect_exp_coalescenceTime`) and Remark `\ref{rem:transitivity}`
    (`pos_of_equilibriumCoalescenceTime_lt_top_pos`).
  - Section `\label{sec:duality}` (lines 1710–1832): Proposition `\ref{prop:DynDual}`
    (`moranProximityFlow_eq_canonicalDualRel_of_contDiffOn`) and Corollary `\ref{cor:ODE}`
    (`hasDerivWithinAt_of_dualRel`, `hasDerivAt_of_dualRel`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2503_22784

/-! ### 1. Converse Dual Derivation of the Master Proximity ODE (`cor:ODE`, `eq:LinSysGenProx`) -/

section DualDerivationMasterODE

private lemma clampTime_mem_Icc' {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    min (max (t - s) 0) (max t 0) ∈ Set.Icc (0 : ℝ) t := by
  rw [max_eq_left ht]; exact ⟨le_min (le_max_right _ _) ht, min_le_right _ _⟩

private lemma clampTime_eq_sub' {t s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    min (max (t - s) 0) (max t 0) = t - s := by
  rw [max_eq_left (hs0.trans hst), max_eq_left (sub_nonneg.mpr hst), min_eq_left (by linarith)]

private lemma clampTime_shift {t r u : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    min (max ((t + r) - (r + u)) 0) (max (t + r) 0) = min (max (t - u) 0) (max t 0) := by
  rw [show t + r - (r + u) = t - u by ring, max_eq_left (add_nonneg ht hr), max_eq_left ht,
    min_eq_left (max_le (by linarith) (add_nonneg ht hr)), min_eq_left (max_le (by linarith) ht)]

open scoped Matrix.Norms.Operator in
private lemma markovEvolution_backward_shift {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ}
    {P : ℝ → Matrix (Fin N) (Fin N) ℝ} {t₁ r u : ℝ} (ht₁ : 0 ≤ t₁) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (h1 : Matrix.IsLocallyIntegrableGenerator (backwardCoalescingGeneratorOf M h P (t₁ + r)))
    (h2 : Matrix.IsLocallyIntegrableGenerator (backwardCoalescingGeneratorOf M h P t₁)) :
    Matrix.markovEvolution (backwardCoalescingGeneratorOf M h P (t₁ + r)) r (r + u) =
      Matrix.markovEvolution (backwardCoalescingGeneratorOf M h P t₁) 0 u := by
  have hshift := Matrix.markovEvolution_shiftGenerator h1 hr le_rfl hu
  rw [add_zero] at hshift; rw [← hshift]
  refine (Matrix.eqOn_markovEvolution_of_eq_integral h2 le_rfl hu
    (Matrix.continuousOn_markovEvolution (h1.shiftGenerator hr) le_rfl hu)
    fun s hs ↦ ?_) ⟨hu, le_rfl⟩
  rw [Matrix.markovEvolution_eq_one_add_integral (h1.shiftGenerator hr) le_rfl hs.1]
  congr 1; refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hs.1] at hx; congr 1
  rw [Matrix.shiftGenerator_apply, backwardCoalescingGeneratorOf_def,
    backwardCoalescingGeneratorOf_def]
  congr 1; ext a k; simp only [backwardCoalescingRate_apply, clampTime_shift ht₁ hr hx.1]

/-- Dual derivation of the master proximity ODE: any continuous symmetric unit-diagonal
`[0, 1]`-valued trajectory `P` satisfying the dynamical duality identity for all `t ≥ 0` solves
the master proximity ODE on `[0, ∞)`. -/
theorem hasDerivWithinAt_of_dualRel {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ}
    {P : ℝ → Matrix (Fin N) (Fin N) ℝ} {Λ : ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_cont : ContinuousOn P (Set.Ici (0 : ℝ))) (hP_diag : ∀ u, 0 ≤ u → ∀ i, P u i i = 1)
    (hP_symm : ∀ u, 0 ≤ u → ∀ i j, P u i j = P u j i)
    (hP_mem : ∀ u, 0 ≤ u → ∀ i j, P u i j ∈ Set.Icc (0 : ℝ) 1) (hΛ : 0 < Λ)
    (hΛ_bound : ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → ∀ p,
      Matrix.departureRate (backwardCoalescingGeneratorOf M h P t s) p ≤ Λ)
    (hdual : ∀ t, 0 ≤ t → ∀ i j : Fin N, P t i j =
      (∫ ω : DualSample, (if coalescenceTimeOf M h P Λ t (i, j) ω ≤ ENNReal.ofReal t then
          Real.exp (-(2 * μ * (coalescenceTimeOf M h P Λ t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * ∫ ω : DualSample,
          (if ENNReal.ofReal t < coalescenceTimeOf M h P Λ t (i, j) ω then
            P 0 (ancestralLineagePairOf M h P Λ t (i, j) t ω).1
              (ancestralLineagePairOf M h P Λ t (i, j) t ω).2 else 0) ∂dualSampleMeasure)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    HasDerivWithinAt (fun u ↦ P u i j) (proximityDrift μ M h (P t) i j) (Set.Ici 0) t := by
  by_cases hij : i = j
  · subst hij; rw [proximityDrift_diag]
    exact (hasDerivWithinAt_const t (Set.Ici 0) (1 : ℝ)).congr
      (fun u hu ↦ hP_diag u hu i) (hP_diag t ht i)
  let Q := fun τ s ↦ backwardCoalescingGeneratorOf M h P τ s
  let Φ := fun τ s ↦ Matrix.markovEvolution (Q τ) 0 s
  let d_ind : Fin N × Fin N → ℝ := fun q ↦ if q.1 = q.2 then 1 else 0
  let f : ℝ → ℝ → Fin N × Fin N → ℝ :=
    fun τ s p ↦ 2 * μ * Real.exp (-(2 * μ * s)) * ∑ q, Φ τ s p q * d_ind q
  have hQ_cont (τ : ℝ) (hτ : 0 ≤ τ) := continuous_backwardCoalescingGeneratorOf M hτ hh_cont
    (hP_cont.mono fun u hu ↦ hu.1) (fun u hu a b ↦ hP_mem u hu.1 a b)
  have hQ_gen (τ : ℝ) (hτ : 0 ≤ τ) (s : ℝ) (_ : 0 ≤ s) :=
    isMarkovGenerator_backwardCoalescingGeneratorOf hτ hM hh_nn (fun u hu a b ↦ hP_mem u hu.1 a b) s
  have hQ_li (τ : ℝ) (hτ : 0 ≤ τ) :=
    isLocallyIntegrableGenerator_backwardCoalescingGeneratorOf hτ hM hh_cont hh_nn
      (hP_cont.mono fun u hu ↦ hu.1) (fun u hu a b ↦ hP_mem u hu.1 a b) (hΛ_bound τ hτ)
  have habs (τ s : ℝ) (_ : 0 ≤ s) (a : Fin N × Fin N) (ha : a ∈ pairDiagonal N)
      (b : Fin N × Fin N) (hb : b ∉ pairDiagonal N) : Q τ s a b = 0 := by
    dsimp only [Q]; rw [backwardCoalescingGeneratorOf_def]
    exact coalescingPairGenerator_absorbing_diagonal _ ha hb
  have hf_cont (τ : ℝ) (hτ : 0 ≤ τ) (p : Fin N × Fin N) :
      ContinuousOn (fun s ↦ f τ s p) (Set.Icc 0 τ) :=
    (continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).continuousOn).mul
      (continuousOn_finsetSum _ fun q _ ↦ ((continuous_apply_apply p q).comp_continuousOn
        (Matrix.continuousOn_markovEvolution (hQ_li τ hτ) le_rfl hτ)).mul continuousOn_const)
  have hrep (τ : ℝ) (hτ : 0 ≤ τ) (p : Fin N × Fin N) :
      P τ p.1 p.2 = Real.exp (-(2 * μ * τ)) * (∑ q, Φ τ τ p q * P 0 q.1 q.2) +
        ∫ s in (0 : ℝ)..τ, f τ s p := by
    rw [hdual τ hτ p.1 p.2]; simp_rw [coalescenceTimeOf_def, ancestralLineagePairOf_def]
    have hprob (s : ℝ) (hs : 0 ≤ s) := real_uniformizedJumpPath_mem_eq_sum_markovEvolution
      (Q := Q τ) hΛ (hQ_cont τ hτ).measurable (hQ_gen τ hτ) (hΛ_bound τ hτ) (pairDiagonal N) hs p
    change (∫ ω, (if hittingTime (Q τ) Λ (pairDiagonal N) p ω ≤ ENNReal.ofReal τ then
        Real.exp (-(2 * μ * (hittingTime (Q τ) Λ (pairDiagonal N) p ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * τ)) * ∫ ω,
        (if ENNReal.ofReal τ < hittingTime (Q τ) Λ (pairDiagonal N) p ω then
          P 0 (uniformizedJumpPath (Q τ) Λ p τ ω).1 (uniformizedJumpPath (Q τ) Λ p τ ω).2
        else 0) ∂dualSampleMeasure = _
    rw [integral_exp_hittingTime_le (Q := Q τ) hΛ (hQ_cont τ hτ).measurable (habs τ) p
        (by linarith : 0 ≤ 2 * μ) hτ, hprob τ hτ,
      integral_of_lt_hittingTime_eq_sum_markovEvolution (Q := Q τ) hΛ (hQ_cont τ hτ).measurable
        (hQ_gen τ hτ) (hΛ_bound τ hτ) (habs τ) p (fun q ↦ P 0 q.1 q.2) hτ]
    have hbdry : ∑ q, (pairDiagonal N).indicator (fun q ↦ Φ τ τ p q) q +
        ∑ q, (pairDiagonal N)ᶜ.indicator (fun q ↦ Φ τ τ p q * P 0 q.1 q.2) q =
        ∑ q, Φ τ τ p q * P 0 q.1 q.2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : q ∈ pairDiagonal N
      · have hq' : q.1 = q.2 := hq; simp [Set.indicator, hq, hq', hP_diag 0 le_rfl q.2]
      · simp [Set.indicator, hq]
    rw [show (∫ s in (0 : ℝ)..τ, 2 * μ * Real.exp (-(2 * μ * s)) *
          dualSampleMeasure.real {ω | uniformizedJumpPath (Q τ) Λ p s ω ∈ pairDiagonal N}) =
        ∫ s in (0 : ℝ)..τ, f τ s p from intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hτ] at hs; rw [hprob s hs.1]; dsimp only [f]; congr 1
      exact Finset.sum_congr rfl fun q _ ↦ by by_cases hq : q.1 = q.2 <;>
        simp [Set.indicator, d_ind, mem_pairDiagonal_iff, Φ, hq]]
    linear_combination Real.exp (-(2 * μ * τ)) * hbdry
  have hstep (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
      let r := t₂ - t₁
      P t₂ i j - P t₁ i j = (Real.exp (-(2 * μ * r)) - 1) * P t₁ i j + Real.exp (-(2 * μ * r)) *
          (∫ s in (0 : ℝ)..r, ∑ q, (Φ t₂ s * Q t₂ s) (i, j) q * P t₁ q.1 q.2) +
        ∫ s in (0 : ℝ)..r, f t₂ s (i, j) := by
    intro r; have hr : 0 ≤ r := sub_nonneg.mpr h12; have ht₂ : 0 ≤ t₂ := ht₁.trans h12
    have ht₂_eq : t₁ + r = t₂ := by dsimp only [r]; ring
    have hrt2 : r ≤ t₂ := by dsimp only [r]; linarith
    have hcomp_shift (u : ℝ) (hu : 0 ≤ u) : Φ t₂ (r + u) = Φ t₂ r * Φ t₁ u := by
      have hc := Matrix.markovEvolution_comp (hQ_li t₂ ht₂) le_rfl hr (by linarith : r ≤ r + u)
      have hs : Matrix.markovEvolution (Q t₂) r (r + u) = Φ t₁ u := by
        simpa only [ht₂_eq, Q, Φ] using
          markovEvolution_backward_shift ht₁ hr hu (ht₂_eq.symm ▸ hQ_li t₂ ht₂) (hQ_li t₁ ht₁)
      dsimp only [Φ, Q]; rw [← hc, hs]
    have hmat_sum (u : ℝ) (hu : 0 ≤ u) (v : Fin N × Fin N → ℝ) :
        ∑ q, Φ t₂ (r + u) (i, j) q * v q = ∑ p', Φ t₂ r (i, j) p' * ∑ q, Φ t₁ u p' q * v q := by
      rw [hcomp_shift u hu]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p' _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    have hsplit : (∫ s in (0 : ℝ)..t₂, f t₂ s (i, j)) =
        (∫ s in (0 : ℝ)..r, f t₂ s (i, j)) + ∫ s in r..t₂, f t₂ s (i, j) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (((hf_cont t₂ ht₂ (i, j)).mono
          (Set.Icc_subset_Icc_right hrt2)).intervalIntegrable_of_Icc hr)
        (((hf_cont t₂ ht₂ (i, j)).mono
          (Set.Icc_subset_Icc_left hr)).intervalIntegrable_of_Icc hrt2)).symm
    have htail : (∫ s in r..t₂, f t₂ s (i, j)) = Real.exp (-(2 * μ * r)) *
        ∑ p', Φ t₂ r (i, j) p' * ∫ u in (0 : ℝ)..t₁, f t₁ u p' := by
      have hsub := intervalIntegral.integral_comp_add_left
        (fun s ↦ f t₂ s (i, j)) r (a := 0) (b := t₁)
      rw [add_zero, show r + t₁ = t₂ by dsimp only [r]; ring] at hsub; rw [← hsub]
      let term : (Fin N × Fin N) → ℝ → ℝ :=
        fun p' u ↦ (Real.exp (-(2 * μ * r)) * Φ t₂ r (i, j) p') * f t₁ u p'
      have hcongr : (∫ u in (0 : ℝ)..t₁, f t₂ (r + u) (i, j)) =
          ∫ u in (0 : ℝ)..t₁, ∑ p', term p' u :=
        intervalIntegral.integral_congr fun u hu ↦ by
          have hu0 : 0 ≤ u := (Set.uIcc_of_le ht₁ ▸ hu).1
          dsimp only [f, term]
          rw [hmat_sum u hu0 d_ind, show -(2 * μ * (r + u)) = -(2 * μ * r) + -(2 * μ * u) by ring,
            Real.exp_add, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p' _ ↦ by ring
      have hsum_int : (∫ u in (0 : ℝ)..t₁, ∑ p', term p' u) =
          ∑ p', ∫ u in (0 : ℝ)..t₁, term p' u :=
        intervalIntegral.integral_finsetSum fun p' _ ↦
          (continuousOn_const.mul (hf_cont t₁ ht₁ p')).intervalIntegrable_of_Icc ht₁
      rw [hcongr, hsum_int, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p' _ ↦ by
        dsimp only [term]; rw [intervalIntegral.integral_const_mul]; ring
    have hhead : Real.exp (-(2 * μ * t₂)) * (∑ q, Φ t₂ t₂ (i, j) q * P 0 q.1 q.2) =
        Real.exp (-(2 * μ * r)) * ∑ p', Φ t₂ r (i, j) p' *
          (Real.exp (-(2 * μ * t₁)) * ∑ q, Φ t₁ t₁ p' q * P 0 q.1 q.2) := by
      have hms := hmat_sum t₁ ht₁ (fun q ↦ P 0 q.1 q.2)
      rw [show r + t₁ = t₂ by dsimp only [r]; ring] at hms
      rw [hms, show -(2 * μ * t₂) = -(2 * μ * r) + -(2 * μ * t₁) by dsimp only [r]; ring,
        Real.exp_add, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p' _ ↦ by ring
    have hstep1 : P t₂ i j =
        Real.exp (-(2 * μ * r)) * (∑ p', Φ t₂ r (i, j) p' * P t₁ p'.1 p'.2) +
        ∫ s in (0 : ℝ)..r, f t₂ s (i, j) := by
      rw [hrep t₂ ht₂ (i, j), hsplit, hhead, htail]
      rw [show ∑ p', Φ t₂ r (i, j) p' * P t₁ p'.1 p'.2 =
          (∑ p', Φ t₂ r (i, j) p' * (Real.exp (-(2 * μ * t₁)) * ∑ q, Φ t₁ t₁ p' q * P 0 q.1 q.2)) +
          ∑ p', Φ t₂ r (i, j) p' * ∫ u in (0 : ℝ)..t₁, f t₁ u p' by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p' _ ↦ by rw [hrep t₁ ht₁ p', mul_add]]; ring
    have hkolm : ∑ q, Φ t₂ r (i, j) q * P t₁ q.1 q.2 = P t₁ i j +
        ∫ s in (0 : ℝ)..r, ∑ q, (Φ t₂ s * Q t₂ s) (i, j) q * P t₁ q.1 q.2 := by
      have hΦ_cont2 : ContinuousOn (Φ t₂) (Set.Icc 0 r) :=
        (Matrix.continuousOn_markovEvolution (hQ_li t₂ ht₂) le_rfl ht₂).mono
          (Set.Icc_subset_Icc_right hrt2)
      let kterm : (Fin N × Fin N) → ℝ → ℝ :=
        fun q s ↦ (Φ t₂ s * Q t₂ s) (i, j) q * P t₁ q.1 q.2
      have hkint : (∫ s in (0 : ℝ)..r, ∑ q, kterm q s) = ∑ q, ∫ s in (0 : ℝ)..r, kterm q s :=
        intervalIntegral.integral_finsetSum fun q _ ↦ (ContinuousOn.mul (by
          simp_rw [Matrix.mul_apply]; exact continuousOn_finsetSum _ fun p' _ ↦
            ((continuous_apply_apply (i, j) p').comp_continuousOn hΦ_cont2).mul
              ((continuous_apply_apply p' q).comp (hQ_cont t₂ ht₂)).continuousOn)
          continuousOn_const).intervalIntegrable_of_Icc hr
      change _ = P t₁ i j + ∫ s in (0 : ℝ)..r, ∑ q, kterm q s; rw [hkint]
      have h1 : ∑ q, Φ t₂ r (i, j) q * P t₁ q.1 q.2 =
          ∑ q, ((1 : Matrix _ _ ℝ) (i, j) q * P t₁ q.1 q.2 + ∫ s in (0 : ℝ)..r, kterm q s) :=
        Finset.sum_congr rfl fun q _ ↦ by
          dsimp only [Φ, Q, kterm]
          rw [Matrix.markovEvolution_apply_eq_one_add_integral (hQ_li t₂ ht₂) le_rfl hr (i, j) q,
            add_mul, intervalIntegral.integral_mul_const]
      rw [h1, Finset.sum_add_distrib, Finset.sum_eq_single (i, j)
        (fun q _ hq ↦ by simp [Matrix.one_apply_ne (Ne.symm hq)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    rw [hstep1, hkolm]; ring
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let G : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
    fun A ↦ coalescingPairGenerator (fun a k ↦ M k a * h (A k a))
  let S₀ : ℝ := ∑ q, G (P t) (i, j) q * P t q.1 q.2
  have hQ0_eq (τ s : ℝ) (hs0 : 0 ≤ s) (hsτ : s ≤ τ) : Q τ s = G (P (τ - s)) := by
    dsimp only [Q, G]; rw [backwardCoalescingGeneratorOf_def]
    congr 1; ext a k; simp only [backwardCoalescingRate_apply, clampTime_eq_sub' hs0 hsτ]
  have hL_eq : proximityDrift μ M h (P t) i j = -(2 * μ) * P t i j + S₀ + 0 := by
    have hmul := coalescingPairGenerator_mulVec_of_ne (fun a k ↦ M k a * h (P t k a))
      (fun q ↦ P t q.1 q.2) hij
    rw [proximityDrift_eq_sum_sub μ M h (P t) hij, show S₀ = ∑ k : Fin N,
        (M k i * h (P t k i) * (P t k j - P t i j) + M k j * h (P t k j) * (P t k i - P t i j)) by
      change (coalescingPairGenerator _ *ᵥ _) (i, j) = _; rw [hmul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hP_symm t ht i k]]; ring
  let t₁ : ℝ → ℝ := fun u ↦ min u t; let t₂ : ℝ → ℝ := fun u ↦ max u t
  let r : ℝ → ℝ := fun u ↦ |u - t|
  let S₁ : ℝ → ℝ := fun u ↦ ∑ q, G (P t) (i, j) q * P (t₁ u) q.1 q.2
  let I₂ : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..(r u),
    ∑ q, (Φ (t₂ u) s * Q (t₂ u) s) (i, j) q * P (t₁ u) q.1 q.2
  let I₃ : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..(r u), f (t₂ u) s (i, j)
  let F := 𝓝[Set.Ici (0 : ℝ) \ {t}] t
  have hr_tend : Tendsto r F (𝓝 0) := by
    have hc : ContinuousAt r t := (continuous_id.sub continuous_const).abs.continuousAt
    simpa [r] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ) \ {t}))
  have ht₁_tend : Tendsto t₁ F (𝓝[Set.Ici 0] t) := tendsto_nhdsWithin_iff.mpr
    ⟨by have hc : ContinuousAt t₁ t := (continuous_id.min continuous_const).continuousAt
        simpa [t₁] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ) \ {t})),
     eventually_nhdsWithin_of_forall fun u hu ↦ le_min hu.1 ht⟩
  have hP₁_tend (a b : Fin N) : Tendsto (fun u ↦ P (t₁ u) a b) F (𝓝 (P t a b)) :=
    ((continuous_apply_apply a b).continuousAt.comp_continuousWithinAt (hP_cont t ht)).tendsto.comp
      ht₁_tend
  have hT1 : Tendsto (fun u ↦ (r u)⁻¹ * (Real.exp (-(2 * μ * r u)) - 1) * P (t₁ u) i j) F
      (𝓝 (-(2 * μ) * P t i j)) := by
    have hd : HasDerivAt (fun x ↦ Real.exp (-(2 * μ * x))) (-(2 * μ)) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * μ)).neg).exp).congr_deriv (by simp)
    have hne : Tendsto r F (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨hr_tend, eventually_nhdsWithin_of_forall fun u hu ↦ abs_ne_zero.mpr (sub_ne_zero.mpr hu.2)⟩
    simpa [slope, sub_zero, Real.exp_zero, smul_eq_mul] using
      ((hasDerivAt_iff_tendsto_slope.mp hd).comp hne).mul (hP₁_tend i j)
  let C : ℝ := (Fintype.card (Fin N × Fin N) : ℝ)
  have hT2_err : Tendsto (fun u ↦ (r u)⁻¹ * I₂ u - S₁ u) F (𝓝 0) := by
    have hW_cont : ContinuousWithinAt (fun x ↦ fun a k : Fin N ↦ M k a * h (P x k a))
        (Set.Ici 0) t := by
      refine continuousWithinAt_pi.mpr fun a ↦ continuousWithinAt_pi.mpr fun k ↦ ?_
      have hPka : ContinuousWithinAt (fun x ↦ P x k a) (Set.Ici 0) t :=
        (continuous_apply_apply k a).continuousAt.comp_continuousWithinAt (hP_cont t ht)
      exact continuousWithinAt_const.mul (ContinuousWithinAt.comp (f := fun x ↦ P x k a)
        (hh_cont (P t k a) (hP_mem t ht k a)) hPka fun u hu ↦ hP_mem u hu k a)
    have hGP_cont : ContinuousWithinAt (fun x ↦ ∑ q, |G (P x) (i, j) q - G (P t) (i, j) q|)
        (Set.Ici 0) t := tendsto_finsetSum (Finset.univ : Finset (Fin N × Fin N)) fun q _ ↦
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt
        |>.comp_continuousWithinAt
        ((((continuous_apply_apply (i, j) q).comp continuous_coalescingPairGenerator).continuousAt)
          |>.comp_continuousWithinAt hW_cont)
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.tendsto_nhdsWithin_nhds.mp hGP_cont (ε / 2) (by linarith)
    let M₂ : ℝ := C ^ 2 * Λ ^ 2 + 1; have hM₂ : 0 < M₂ := by positivity
    refine ⟨min δ₁ (ε / (2 * M₂)), lt_min hδ₁ (by positivity), fun u hu hdist ↦ ?_⟩
    have hr_pos : 0 < r u := abs_pos.mpr (sub_ne_zero.mpr hu.2)
    have ht₁_nn : 0 ≤ t₁ u := le_min hu.1 ht; have ht₂_nn : 0 ≤ t₂ u := le_max_of_le_right ht
    have hrt₂ : r u = t₂ u - t₁ u := by
      dsimp only [r, t₁, t₂]; rcases le_total u t with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    have hr_le_t₂ : r u ≤ t₂ u := by linarith
    let gu : ℝ → ℝ := fun s ↦ ∑ q, (Φ (t₂ u) s * Q (t₂ u) s) (i, j) q * P (t₁ u) q.1 q.2
    have hgu_cont : ContinuousOn gu (Set.Icc 0 (r u)) := by
      have hΦ2 := (Matrix.continuousOn_markovEvolution (hQ_li (t₂ u) ht₂_nn) le_rfl ht₂_nn).mono
        (Set.Icc_subset_Icc_right hr_le_t₂)
      refine continuousOn_finsetSum _ fun q _ ↦ ContinuousOn.mul ?_ continuousOn_const
      simp_rw [Matrix.mul_apply]; exact continuousOn_finsetSum _ fun p' _ ↦
        ((continuous_apply_apply (i, j) p').comp_continuousOn hΦ2).mul
          ((continuous_apply_apply p' q).comp (hQ_cont (t₂ u) ht₂_nn)).continuousOn
    have hpt (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (r u)) :
        |gu s - S₁ u| ≤ C ^ 2 * Λ ^ 2 * r u + ε / 2 := by
      have hdecomp : gu s - S₁ u = (∑ q, (∑ p',
            (Φ (t₂ u) s (i, j) p' - (1 : Matrix _ _ ℝ) (i, j) p') * Q (t₂ u) s p' q) *
            P (t₁ u) q.1 q.2) +
          ∑ q, (Q (t₂ u) s (i, j) q - G (P t) (i, j) q) * P (t₁ u) q.1 q.2 := by
        simp only [gu, S₁, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have h1q : ∑ p', (1 : Matrix _ _ ℝ) (i, j) p' * Q (t₂ u) s p' q = Q (t₂ u) s (i, j) q := by
          rw [Finset.sum_eq_single (i, j)
            (fun p' _ hp' ↦ by simp [Matrix.one_apply_ne (Ne.symm hp')])
            (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
        simp only [Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, h1q]; ring
      rw [hdecomp]
      have hA : |∑ q, (∑ p', (Φ (t₂ u) s (i, j) p' - (1 : Matrix _ _ ℝ) (i, j) p') *
            Q (t₂ u) s p' q) * P (t₁ u) q.1 q.2| ≤ C ^ 2 * Λ ^ 2 * r u := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _q : Fin N × Fin N, C * Λ ^ 2 * r u := Finset.sum_le_sum fun q _ ↦ by
              rw [abs_mul, abs_of_nonneg (hP_mem (t₁ u) ht₁_nn q.1 q.2).1]
              refine (mul_le_of_le_one_right (abs_nonneg _) (hP_mem (t₁ u) ht₁_nn q.1 q.2).2).trans
                ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
              calc _ ≤ ∑ _p' : Fin N × Fin N, (r u * Λ) * Λ := Finset.sum_le_sum fun p' _ ↦ by
                    rw [abs_mul]; exact mul_le_mul ((abs_markovEvolution_sub_one_le
                      (hQ_li (t₂ u) ht₂_nn) (hΛ_bound (t₂ u) ht₂_nn) hs.1 (i, j) p').trans
                      (mul_le_mul_of_nonneg_right hs.2 hΛ.le)) (abs_entry_le_of_departureRate_le
                      (hQ_gen (t₂ u) ht₂_nn s hs.1) (hΛ_bound (t₂ u) ht₂_nn s hs.1) p' q)
                      (abs_nonneg _) (by positivity)
                _ = C * Λ ^ 2 * r u := by simp [C]; ring
          _ = C ^ 2 * Λ ^ 2 * r u := by simp [C]; ring
      have hB : |∑ q, (Q (t₂ u) s (i, j) q - G (P t) (i, j) q) * P (t₁ u) q.1 q.2| ≤ ε / 2 := by
        have hx_dist : dist (t₂ u - s) t < δ₁ := by
          have hle : |t₂ u - s - t| ≤ r u := by
            have hs2 : s ≤ |u - t| := hs.2; dsimp only [r, t₂]; rcases le_total u t with h | h
            · rw [max_eq_right h]; rw [abs_of_nonpos (sub_nonpos.mpr h)] at hs2 ⊢
              rw [abs_of_nonpos (by linarith [hs.1])]; linarith
            · rw [max_eq_left h]; rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs2 ⊢
              rw [abs_le]; exact ⟨by linarith, by linarith [hs.1]⟩
          rw [Real.dist_eq]
          exact hle.trans_lt ((by simpa [r, Real.dist_eq] using hdist : r u < _).trans_le
            (min_le_left _ _))
        have hsum_lt := hδ₁_le (by linarith [hs.2] : 0 ≤ t₂ u - s) hx_dist
        simp only [sub_self, abs_zero, Finset.sum_const_zero, Real.dist_eq, sub_zero] at hsum_lt
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hsum_lt
        rw [hQ0_eq (t₂ u) s hs.1 (hs.2.trans hr_le_t₂)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun q _ ↦ ?_).trans hsum_lt.le)
        rw [abs_mul, abs_of_nonneg (hP_mem (t₁ u) ht₁_nn q.1 q.2).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hP_mem (t₁ u) ht₁_nn q.1 q.2).2
      exact (abs_add_le _ _).trans (add_le_add hA hB)
    have heq_sub : (r u)⁻¹ * I₂ u - S₁ u = (r u)⁻¹ * ∫ s in (0 : ℝ)..(r u), (gu s - S₁ u) := by
      rw [intervalIntegral.integral_sub (hgu_cont.intervalIntegrable_of_Icc hr_pos.le)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_sub]
      congr 1; field_simp [hr_pos.ne']
    rw [Real.dist_eq, sub_zero, heq_sub, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
    calc (r u)⁻¹ * |∫ s in (0 : ℝ)..(r u), (gu s - S₁ u)|
        ≤ (r u)⁻¹ * ∫ s in (0 : ℝ)..(r u), |gu s - S₁ u| := mul_le_mul_of_nonneg_left
          (intervalIntegral.abs_integral_le_integral_abs hr_pos.le) (inv_nonneg.mpr hr_pos.le)
      _ ≤ (r u)⁻¹ * ∫ _s in (0 : ℝ)..(r u), (C ^ 2 * Λ ^ 2 * r u + ε / 2) :=
          mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr_pos.le
            ((hgu_cont.sub continuousOn_const).abs.intervalIntegrable_of_Icc hr_pos.le)
            intervalIntegrable_const hpt) (inv_nonneg.mpr hr_pos.le)
      _ = C ^ 2 * Λ ^ 2 * r u + ε / 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [hr_pos.ne']
      _ < ε := by
          have hr_lt : r u < ε / (2 * M₂) := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist)
            (min_le_right _ _)
          have h1 : C ^ 2 * Λ ^ 2 * r u < M₂ * (ε / (2 * M₂)) := lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right (by dsimp only [M₂]; linarith) hr_pos.le)
            (mul_lt_mul_of_pos_left hr_lt hM₂)
          rw [show M₂ * (ε / (2 * M₂)) = ε / 2 by field_simp [hM₂.ne']] at h1; linarith
  have hT2 : Tendsto (fun u ↦ Real.exp (-(2 * μ * r u)) * ((r u)⁻¹ * I₂ u)) F (𝓝 S₀) := by
    have hI₂ : Tendsto (fun u ↦ (r u)⁻¹ * I₂ u) F (𝓝 S₀) := by
      simpa [S₁, S₀] using hT2_err.add (tendsto_finsetSum (Finset.univ : Finset (Fin N × Fin N))
        fun q _ ↦ (hP₁_tend q.1 q.2).const_mul (G (P t) (i, j) q))
    have hc : ContinuousAt (fun x : ℝ ↦ Real.exp (-(2 * μ * x))) 0 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt
    simpa using (by simpa [Function.comp_def] using hc.tendsto.comp hr_tend :
      Tendsto (fun u ↦ Real.exp (-(2 * μ * r u))) F (𝓝 1)).mul hI₂
  have hT3 : Tendsto (fun u ↦ (r u)⁻¹ * I₃ u) F (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u ↦ 2 * μ * C * Λ * r u)
      (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
      (by simpa using hr_tend.const_mul (2 * μ * C * Λ))
    have hr_pos : 0 < r u := abs_pos.mpr (sub_ne_zero.mpr hu.2)
    have ht₂_nn : 0 ≤ t₂ u := le_max_of_le_right ht
    have hr_le_t₂ : r u ≤ t₂ u := by
      dsimp only [r, t₂]; rcases le_total u t with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; linarith [show 0 ≤ u from hu.1]
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
    have hpt3 (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (r u)) :
        |f (t₂ u) s (i, j)| ≤ 2 * μ * C * Λ * r u := by
      dsimp only [f]; rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum : |∑ q, Φ (t₂ u) s (i, j) q * d_ind q| ≤ C * Λ * r u := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _q : Fin N × Fin N, r u * Λ := Finset.sum_le_sum fun q _ ↦ by
              by_cases hq : q.1 = q.2
              · have hne : (i, j) ≠ q :=
                  fun h ↦ hij (by rw [(Prod.mk.inj h).1, hq, ← (Prod.mk.inj h).2])
                simp only [d_ind, ite_eq_left_iff.mpr fun h ↦ absurd hq h, mul_one]
                have hsub := abs_markovEvolution_sub_one_le (hQ_li (t₂ u) ht₂_nn)
                  (hΛ_bound (t₂ u) ht₂_nn) hs.1 (i, j) q
                rw [Matrix.one_apply_ne hne, sub_zero] at hsub
                exact hsub.trans (mul_le_mul_of_nonneg_right hs.2 hΛ.le)
              · simp only [d_ind, ite_eq_right_iff.mpr fun h ↦ absurd h hq, mul_zero, abs_zero]
                positivity
          _ = C * Λ * r u := by simp [C]; ring
      calc 2 * μ * Real.exp (-(2 * μ * s)) * |∑ q, Φ (t₂ u) s (i, j) q * d_ind q|
          ≤ 2 * μ * 1 * (C * Λ * r u) := mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])) (by linarith)) hsum (abs_nonneg _)
            (by positivity)
        _ = 2 * μ * C * Λ * r u := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
    calc (r u)⁻¹ * |I₃ u| ≤ (r u)⁻¹ * ∫ s in (0 : ℝ)..(r u), |f (t₂ u) s (i, j)| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hr_pos.le)
            (inv_nonneg.mpr hr_pos.le)
      _ ≤ (r u)⁻¹ * ∫ _s in (0 : ℝ)..(r u), (2 * μ * C * Λ * r u) := mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hr_pos.le (((hf_cont (t₂ u) ht₂_nn (i, j)).mono
            (Set.Icc_subset_Icc_right hr_le_t₂)).abs.intervalIntegrable_of_Icc hr_pos.le)
            intervalIntegrable_const hpt3) (inv_nonneg.mpr hr_pos.le)
      _ = 2 * μ * C * Λ * r u := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [hr_pos.ne']
  rw [hL_eq]; refine ((hT1.add hT2).add hT3).congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
  have hst := hstep (t₁ u) (t₂ u) (le_min hu.1 ht) min_le_max
  have hrt : t₂ u - t₁ u = r u := by
    dsimp only [r, t₁, t₂]; rcases le_total u t with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  rw [show slope (fun x ↦ P x i j) t u = (r u)⁻¹ * (P (t₂ u) i j - P (t₁ u) i j) by
    rw [slope_def_field]; dsimp only [r, t₁, t₂]; rcases lt_or_gt_of_ne hu.2 with h | h
    · rw [min_eq_left h.le, max_eq_right h.le, abs_of_neg (sub_neg.mpr h)]
      field_simp [sub_ne_zero.mpr h.ne]; ring
    · rw [min_eq_right h.le, max_eq_left h.le, abs_of_pos (sub_pos.mpr h)]
      field_simp [sub_ne_zero.mpr h.ne']]
  dsimp only at hst; rw [hrt] at hst; rw [hst]; dsimp only [I₂, I₃]; ring

/-- Interior two-sided derivative form of `hasDerivWithinAt_of_dualRel` for `t > 0`. -/
theorem hasDerivAt_of_dualRel {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ}
    {P : ℝ → Matrix (Fin N) (Fin N) ℝ} {Λ : ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_cont : ContinuousOn P (Set.Ici (0 : ℝ))) (hP_diag : ∀ u, 0 ≤ u → ∀ i, P u i i = 1)
    (hP_symm : ∀ u, 0 ≤ u → ∀ i j, P u i j = P u j i)
    (hP_mem : ∀ u, 0 ≤ u → ∀ i j, P u i j ∈ Set.Icc (0 : ℝ) 1) (hΛ : 0 < Λ)
    (hΛ_bound : ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → ∀ p,
      Matrix.departureRate (backwardCoalescingGeneratorOf M h P t s) p ≤ Λ)
    (hdual : ∀ t, 0 ≤ t → ∀ i j : Fin N, P t i j =
      (∫ ω : DualSample, (if coalescenceTimeOf M h P Λ t (i, j) ω ≤ ENNReal.ofReal t then
          Real.exp (-(2 * μ * (coalescenceTimeOf M h P Λ t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * ∫ ω : DualSample,
          (if ENNReal.ofReal t < coalescenceTimeOf M h P Λ t (i, j) ω then
            P 0 (ancestralLineagePairOf M h P Λ t (i, j) t ω).1
              (ancestralLineagePairOf M h P Λ t (i, j) t ω).2 else 0) ∂dualSampleMeasure)
    {t : ℝ} (ht : 0 < t) (i j : Fin N) :
    HasDerivAt (fun u ↦ P u i j) (proximityDrift μ M h (P t) i j) t :=
  (hasDerivWithinAt_of_dualRel hμ hM hh_cont hh_nn hP_cont hP_diag hP_symm hP_mem hΛ hΛ_bound
    hdual ht.le i j).hasDerivAt (Ici_mem_nhds ht)

end DualDerivationMasterODE

/-! ### 2. Canonical `Λ`-Free Uniformization Rate and `C¹` `K`-Free Duality Interfaces -/

section CanonicalUnifDuality

/-- Canonical intrinsic uniformization rate dominating all backward coalescing departure rates for
any `[0, 1]`-valued proximity trajectory driven by `(M, h)`. -/
noncomputable def canonicalPairUnifRate {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) : ℝ :=
  1 + 2 * (∑ a : Fin N, ∑ b : Fin N, |M a b|) * max (sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) 0

/-- Definitional expansion of `canonicalPairUnifRate`. -/
theorem canonicalPairUnifRate_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) :
    canonicalPairUnifRate M h = 1 + 2 * (∑ a : Fin N, ∑ b : Fin N, |M a b|) *
      max (sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) 0 := by rfl

/-- Strict positivity `0 < canonicalPairUnifRate M h`. -/
theorem canonicalPairUnifRate_pos {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) :
    0 < canonicalPairUnifRate M h := by
  rw [canonicalPairUnifRate_def]
  have hsum : 0 ≤ ∑ a : Fin N, ∑ b : Fin N, |M a b| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hmax : 0 ≤ max (sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) 0 := le_max_right _ _
  positivity

/-- Uniform bound on the departure rate of `backwardCoalescingGeneratorOf M h P t s` by
`canonicalPairUnifRate M h` whenever `h` is continuous on `[0, 1]` and `P` takes values in
`[0, 1]` on `[0, t]`. -/
theorem departureRate_backwardCoalescingGeneratorOf_le_canonicalPairUnifRate {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hP_mem : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ i j, P u i j ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) (p : Fin N × Fin N) :
    Matrix.departureRate (backwardCoalescingGeneratorOf M h P t s) p ≤
      canonicalPairUnifRate M h := by
  let Bh : ℝ := max (sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) 0
  have hbdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hh_cont)).bddAbove
  have hBh_nn : 0 ≤ Bh := le_max_right _ _
  have hh_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : |h x| ≤ Bh :=
    (le_csSup hbdd ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  let B : ℝ := (∑ a : Fin N, ∑ b : Fin N, |M a b|) * Bh
  have hB_nn : 0 ≤ B :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hBh_nn
  have hrow (a : Fin N) :
      ∑ k ∈ Finset.univ.erase a, backwardCoalescingRate M h P t s a k ≤ B := by
    have hcl := clampTime_mem_Icc' ht s
    calc ∑ k ∈ Finset.univ.erase a, backwardCoalescingRate M h P t s a k
        ≤ ∑ k ∈ Finset.univ.erase a, |M k a| * Bh := Finset.sum_le_sum fun k _ ↦ by
            rw [backwardCoalescingRate_apply]
            exact (le_abs_self _).trans (by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hh_le _ (hP_mem _ hcl k a)) (abs_nonneg _))
      _ ≤ ∑ k : Fin N, |M k a| * Bh :=
          Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_nonneg (abs_nonneg _) hBh_nn
      _ = (∑ k : Fin N, |M k a|) * Bh := (Finset.sum_mul _ _ _).symm
      _ ≤ B := mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ ↦
          Finset.single_le_sum (fun b _ ↦ abs_nonneg (M k b)) (Finset.mem_univ a)) hBh_nn
  rw [backwardCoalescingGeneratorOf_def]
  exact (departureRate_coalescingPairGenerator_le hB_nn hrow p).trans
    (by rw [canonicalPairUnifRate_def]; dsimp only [B, Bh]; linarith)

/-- Canonical `Λ`-free unkilled backward coalescing ancestral lineage pair driven by `P`. -/
noncomputable def canonicalAncestralLineagePairOf {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) : Fin N × Fin N :=
  ancestralLineagePairOf M h P (canonicalPairUnifRate M h) t p₀ s ω

/-- Definitional expansion of `canonicalAncestralLineagePairOf`. -/
theorem canonicalAncestralLineagePairOf_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ) (ω : DualSample) :
    canonicalAncestralLineagePairOf M h P t p₀ s ω =
      ancestralLineagePairOf M h P (canonicalPairUnifRate M h) t p₀ s ω := by rfl

/-- Canonical `Λ`-free coalescence time driven by `P` at horizon `t`. -/
noncomputable def canonicalCoalescenceTimeOf {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (p₀ : Fin N × Fin N) (ω : DualSample) : ℝ≥0∞ :=
  coalescenceTimeOf M h P (canonicalPairUnifRate M h) t p₀ ω

/-- Definitional expansion of `canonicalCoalescenceTimeOf`. -/
theorem canonicalCoalescenceTimeOf_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (p₀ : Fin N × Fin N) (ω : DualSample) :
    canonicalCoalescenceTimeOf M h P t p₀ ω =
      coalescenceTimeOf M h P (canonicalPairUnifRate M h) t p₀ ω := by rfl

/-- Canonical `Λ`-free unkilled backward coalescing ancestral lineage pair driven by
`moranProximityFlow`. -/
noncomputable def canonicalAncestralLineagePair {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) : Fin N × Fin N :=
  ancestralLineagePair μ M h η₀ (canonicalPairUnifRate M h) t p₀ s ω

/-- Definitional expansion of `canonicalAncestralLineagePair`. -/
theorem canonicalAncestralLineagePair_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) :
    canonicalAncestralLineagePair μ M h η₀ t p₀ s ω =
      ancestralLineagePair μ M h η₀ (canonicalPairUnifRate M h) t p₀ s ω := by rfl

/-- Left canonical unkilled ancestral lineage `S_{(i,t)}`. -/
noncomputable def canonicalAncestralLineageLeft {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) : Fin N :=
  ancestralLineageLeft μ M h η₀ (canonicalPairUnifRate M h) t p₀ s ω

/-- Definitional expansion of `canonicalAncestralLineageLeft`. -/
theorem canonicalAncestralLineageLeft_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) :
    canonicalAncestralLineageLeft μ M h η₀ t p₀ s ω =
      ancestralLineageLeft μ M h η₀ (canonicalPairUnifRate M h) t p₀ s ω := by rfl

/-- Right canonical unkilled ancestral lineage `S_{(j,t)}`. -/
noncomputable def canonicalAncestralLineageRight {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) : Fin N :=
  ancestralLineageRight μ M h η₀ (canonicalPairUnifRate M h) t p₀ s ω

/-- Definitional expansion of `canonicalAncestralLineageRight`. -/
theorem canonicalAncestralLineageRight_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) :
    canonicalAncestralLineageRight μ M h η₀ t p₀ s ω =
      ancestralLineageRight μ M h η₀ (canonicalPairUnifRate M h) t p₀ s ω := by rfl

/-- Canonical `Λ`-free coalescence time `T_{(i,j),t}` driven by `moranProximityFlow`. -/
noncomputable def canonicalCoalescenceTime {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) (p₀ : Fin N × Fin N)
    (ω : DualSample) : ℝ≥0∞ :=
  coalescenceTime μ M h η₀ (canonicalPairUnifRate M h) t p₀ ω

/-- Definitional expansion of `canonicalCoalescenceTime`. -/
theorem canonicalCoalescenceTime_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) (p₀ : Fin N × Fin N) (ω : DualSample) :
    canonicalCoalescenceTime μ M h η₀ t p₀ ω =
      coalescenceTime μ M h η₀ (canonicalPairUnifRate M h) t p₀ ω := by rfl

/-- Canonical `Λ`-free ODE-to-duality identity for any continuous symmetric unit-diagonal
`[0, 1]`-valued solution `P` of the master proximity ODE on `[0, t]`. -/
theorem eq_canonicalDualRel_of_hasDerivAt {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℝ} {t : ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (ht : 0 ≤ t) (hP_cont : ContinuousOn P (Set.Icc (0 : ℝ) t))
    (hP_diag : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ i, P u i i = 1)
    (hP_symm : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ i j, P u i j = P u j i)
    (hP_mem : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ i j, P u i j ∈ Set.Icc (0 : ℝ) 1)
    (hP_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) t, ∀ i j,
      HasDerivAt (fun r ↦ P r i j) (proximityDrift μ M h (P u) i j) u)
    (i j : Fin N) :
    P t i j =
      (∫ ω : DualSample,
          (if canonicalCoalescenceTimeOf M h P t (i, j) ω ≤ ENNReal.ofReal t then
            Real.exp (-(2 * μ * (canonicalCoalescenceTimeOf M h P t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * ∫ ω : DualSample,
          (if ENNReal.ofReal t < canonicalCoalescenceTimeOf M h P t (i, j) ω then
            P 0 (canonicalAncestralLineagePairOf M h P t (i, j) t ω).1
              (canonicalAncestralLineagePairOf M h P t (i, j) t ω).2 else 0)
          ∂dualSampleMeasure :=
  eq_dualRel_of_hasDerivAt hμ hM hh_cont hh_nn ht hP_cont hP_diag hP_symm hP_mem hP_deriv
    (canonicalPairUnifRate_pos M h) (fun s _ ↦
      departureRate_backwardCoalescingGeneratorOf_le_canonicalPairUnifRate ht hh_cont hP_mem s) i j

/-- Canonical `Λ`-free dynamical duality representation of `moranProximityFlow` under Lipschitz
regularity of `h` on `[0, 1]`. -/
theorem moranProximityFlow_eq_canonicalDualRel {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    moranProximityFlow μ M h η₀ t i j =
      (∫ ω : DualSample,
          (if canonicalCoalescenceTime μ M h η₀ t (i, j) ω ≤ ENNReal.ofReal t then
            Real.exp (-(2 * μ * (canonicalCoalescenceTime μ M h η₀ t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * ∫ ω : DualSample,
          (if ENNReal.ofReal t < canonicalCoalescenceTime μ M h η₀ t (i, j) ω then
            blockProb (fun π ↦ η₀ π) (canonicalAncestralLineageLeft μ M h η₀ t (i, j) t ω)
              (canonicalAncestralLineageRight μ M h η₀ t (i, j) t ω) else 0)
          ∂dualSampleMeasure :=
  moranProximityFlow_eq_dualRel hμ hM hh_lip hh_nn hη₀ (canonicalPairUnifRate_pos M h) ht
    (fun s _ p ↦ by
      rw [backwardCoalescingGenerator_def]
      exact departureRate_backwardCoalescingGeneratorOf_le_canonicalPairUnifRate ht
        hh_lip.continuousOn (fun u hu a b ↦ moranProximityFlow_mem_Icc hμ hM hh_lip hh_nn hη₀
          hu.1 a b) s p) i j

/-- Canonical `Λ`-free dynamical duality representation of `moranProximityFlow` from a
deterministic initial allelic partition `σ₀`. -/
theorem moranProximityFlow_eq_canonicalDualRel_of_det {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (σ₀ : AllelicPartition N) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    let η₀ := EuclideanSpace.single σ₀ (1 : ℝ)
    moranProximityFlow μ M h η₀ t i j =
      (∫ ω : DualSample,
          (if canonicalCoalescenceTime μ M h η₀ t (i, j) ω ≤ ENNReal.ofReal t then
            Real.exp (-(2 * μ * (canonicalCoalescenceTime μ M h η₀ t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * dualSampleMeasure.real {ω |
          ENNReal.ofReal t < canonicalCoalescenceTime μ M h η₀ t (i, j) ω ∧
          sameBlock σ₀ (canonicalAncestralLineageLeft μ M h η₀ t (i, j) t ω)
            (canonicalAncestralLineageRight μ M h η₀ t (i, j) t ω)} := by
  dsimp only
  have hη₀ : (∀ π : AllelicPartition N, 0 ≤ EuclideanSpace.single σ₀ (1 : ℝ) π) ∧
      ∑ π : AllelicPartition N, EuclideanSpace.single σ₀ (1 : ℝ) π = 1 := by
    classical
    have hs (π : AllelicPartition N) :
        EuclideanSpace.single σ₀ (1 : ℝ) π = if π = σ₀ then 1 else 0 := by
      change Pi.single (M := fun _ ↦ ℝ) σ₀ (1 : ℝ) π = _; simp [Pi.single_apply]
    exact ⟨fun π ↦ by rw [hs]; split_ifs <;> norm_num, by simp_rw [hs]; simp⟩
  exact moranProximityFlow_eq_dualRel_of_det hμ hM hh_lip hh_nn σ₀
    (canonicalPairUnifRate_pos M h) ht (fun s _ p ↦ by
      rw [backwardCoalescingGenerator_def]
      exact departureRate_backwardCoalescingGeneratorOf_le_canonicalPairUnifRate ht
        hh_lip.continuousOn (fun u hu a b ↦ moranProximityFlow_mem_Icc hμ hM hh_lip hh_nn hη₀
          hu.1 a b) s p) i j

/-- Canonical `Λ`-free converse dual derivation of the master proximity ODE on `[0, ∞)`. -/
theorem hasDerivWithinAt_of_canonicalDualRel {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_cont : ContinuousOn P (Set.Ici (0 : ℝ))) (hP_diag : ∀ u, 0 ≤ u → ∀ i, P u i i = 1)
    (hP_symm : ∀ u, 0 ≤ u → ∀ i j, P u i j = P u j i)
    (hP_mem : ∀ u, 0 ≤ u → ∀ i j, P u i j ∈ Set.Icc (0 : ℝ) 1)
    (hdual : ∀ t, 0 ≤ t → ∀ i j : Fin N, P t i j =
      (∫ ω : DualSample,
          (if canonicalCoalescenceTimeOf M h P t (i, j) ω ≤ ENNReal.ofReal t then
            Real.exp (-(2 * μ * (canonicalCoalescenceTimeOf M h P t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * ∫ ω : DualSample,
          (if ENNReal.ofReal t < canonicalCoalescenceTimeOf M h P t (i, j) ω then
            P 0 (canonicalAncestralLineagePairOf M h P t (i, j) t ω).1
              (canonicalAncestralLineagePairOf M h P t (i, j) t ω).2 else 0)
          ∂dualSampleMeasure)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    HasDerivWithinAt (fun u ↦ P u i j) (proximityDrift μ M h (P t) i j) (Set.Ici 0) t :=
  hasDerivWithinAt_of_dualRel hμ hM hh_cont hh_nn hP_cont hP_diag hP_symm hP_mem
    (canonicalPairUnifRate_pos M h) (fun _ hτ s _ p ↦
      departureRate_backwardCoalescingGeneratorOf_le_canonicalPairUnifRate hτ hh_cont
        (fun u hu a b ↦ hP_mem u hu.1 a b) s p) hdual ht i j

/-- Canonical `Λ`-free interior derivative form of `hasDerivWithinAt_of_canonicalDualRel` for
`t > 0`. -/
theorem hasDerivAt_of_canonicalDualRel {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_cont : ContinuousOn P (Set.Ici (0 : ℝ))) (hP_diag : ∀ u, 0 ≤ u → ∀ i, P u i i = 1)
    (hP_symm : ∀ u, 0 ≤ u → ∀ i j, P u i j = P u j i)
    (hP_mem : ∀ u, 0 ≤ u → ∀ i j, P u i j ∈ Set.Icc (0 : ℝ) 1)
    (hdual : ∀ t, 0 ≤ t → ∀ i j : Fin N, P t i j =
      (∫ ω : DualSample,
          (if canonicalCoalescenceTimeOf M h P t (i, j) ω ≤ ENNReal.ofReal t then
            Real.exp (-(2 * μ * (canonicalCoalescenceTimeOf M h P t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * ∫ ω : DualSample,
          (if ENNReal.ofReal t < canonicalCoalescenceTimeOf M h P t (i, j) ω then
            P 0 (canonicalAncestralLineagePairOf M h P t (i, j) t ω).1
              (canonicalAncestralLineagePairOf M h P t (i, j) t ω).2 else 0)
          ∂dualSampleMeasure)
    {t : ℝ} (ht : 0 < t) (i j : Fin N) :
    HasDerivAt (fun u ↦ P u i j) (proximityDrift μ M h (P t) i j) t :=
  (hasDerivWithinAt_of_canonicalDualRel hμ hM hh_cont hh_nn hP_cont hP_diag hP_symm hP_mem hdual
    ht.le i j).hasDerivAt (Ici_mem_nhds ht)

/-- Every `C¹` feedback function `h` on `[0, 1]` is Lipschitz on `[0, 1]`. -/
theorem exists_lipschitzOnWith_of_contDiffOn_Icc {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1)) :
    ∃ K : ℝ≥0, LipschitzOnWith K h (Set.Icc (0 : ℝ) 1) :=
  hh.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc

/-- Simplex invariance of `moranPartitionFlow` under `ContDiffOn ℝ 1 h (Set.Icc 0 1)` (with zero
auxiliary Lipschitz binder). -/
theorem moranPartitionFlow_mem_simplex_of_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ π, 0 ≤ moranPartitionFlow μ M h η₀ t π) ∧ ∑ π, moranPartitionFlow μ M h η₀ t π = 1 := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  exact moranPartitionFlow_mem_simplex hμ hM hK hh_nn hη₀ ht

/-- Forward Kolmogorov ODE for `moranPartitionFlow` under `ContDiffOn ℝ 1 h (Set.Icc 0 1)` (with
zero auxiliary Lipschitz binder). -/
theorem hasDerivAt_moranPartitionFlow_of_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (moranPartitionFlow μ M h η₀)
      (Matrix.kolmogorovDrift (fun ξ ↦ partitionRateMatrix μ M h (fun π ↦ ξ π))
        (moranPartitionFlow μ M h η₀ t)) t := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  exact hasDerivAt_moranPartitionFlow hμ hM hK hh_nn hη₀ ht

/-- Master proximity ODE for `moranProximityFlow` under `ContDiffOn ℝ 1 h (Set.Icc 0 1)` (with
zero auxiliary Lipschitz or uniformization binders). -/
theorem hasDerivAt_moranProximityFlow_of_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    HasDerivAt (fun u ↦ moranProximityFlow μ M h η₀ u i j)
      (proximityDrift μ M h (moranProximityFlow μ M h η₀ t) i j) t := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  exact hasDerivAt_moranProximityFlow hμ hM hK hh_nn hη₀ ht i j

/-- **Dynamical duality under `C¹` feedback** (with zero auxiliary uniformization `{Λ : ℝ}` or
Lipschitz `{K : ℝ≥0}` binders): for `ContDiffOn ℝ 1 h (Set.Icc 0 1)` with `h ≥ 0` on `[0, 1]`,
`moranProximityFlow` equals the canonical coalescing lineage expectation. -/
theorem moranProximityFlow_eq_canonicalDualRel_of_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    moranProximityFlow μ M h η₀ t i j =
      (∫ ω : DualSample,
          (if canonicalCoalescenceTime μ M h η₀ t (i, j) ω ≤ ENNReal.ofReal t then
            Real.exp (-(2 * μ * (canonicalCoalescenceTime μ M h η₀ t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * ∫ ω : DualSample,
          (if ENNReal.ofReal t < canonicalCoalescenceTime μ M h η₀ t (i, j) ω then
            blockProb (fun π ↦ η₀ π) (canonicalAncestralLineageLeft μ M h η₀ t (i, j) t ω)
              (canonicalAncestralLineageRight μ M h η₀ t (i, j) t ω) else 0)
          ∂dualSampleMeasure := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  exact moranProximityFlow_eq_canonicalDualRel hμ hM hK hh_nn hη₀ ht i j

/-- **Deterministic-initial dynamical duality under `C¹` feedback** (with zero auxiliary
uniformization `{Λ : ℝ}` or Lipschitz `{K : ℝ≥0}` binders). -/
theorem moranProximityFlow_eq_canonicalDualRel_of_det_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (σ₀ : AllelicPartition N) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    let η₀ := EuclideanSpace.single σ₀ (1 : ℝ)
    moranProximityFlow μ M h η₀ t i j =
      (∫ ω : DualSample,
          (if canonicalCoalescenceTime μ M h η₀ t (i, j) ω ≤ ENNReal.ofReal t then
            Real.exp (-(2 * μ * (canonicalCoalescenceTime μ M h η₀ t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * dualSampleMeasure.real {ω |
          ENNReal.ofReal t < canonicalCoalescenceTime μ M h η₀ t (i, j) ω ∧
          sameBlock σ₀ (canonicalAncestralLineageLeft μ M h η₀ t (i, j) t ω)
            (canonicalAncestralLineageRight μ M h η₀ t (i, j) t ω)} := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  exact moranProximityFlow_eq_canonicalDualRel_of_det hμ hM hK hh_nn σ₀ ht i j

end CanonicalUnifDuality

/-! ### 3. Coalescing Equilibria (`thm:FixPtPb`) and Transitivity (`rem:transitivity`) -/

section EquilibriumCoalescence

/-- Intrinsic uniformization rate `1 + 2 * ∑_{a, b} M^{eq}_{a b}` for the time-homogeneous
coalescing ancestral lineage pair at equilibrium `P_eq`. -/
noncomputable def equilibriumPairUnifRate {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P_eq : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  1 + 2 * ∑ a : Fin N, ∑ b : Fin N, dualMigrationGraph M h P_eq a b

/-- Definitional expansion of `equilibriumPairUnifRate`. -/
theorem equilibriumPairUnifRate_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P_eq : Matrix (Fin N) (Fin N) ℝ) :
    equilibriumPairUnifRate M h P_eq =
      1 + 2 * ∑ a : Fin N, ∑ b : Fin N, dualMigrationGraph M h P_eq a b := by rfl

/-- Time-homogeneous unkilled ancestral lineage pair `(S_i, S_j)` evolving on
`dualMigrationGraph M h P_eq` starting from `p₀`. -/
noncomputable def equilibriumLineagePair {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P_eq : Matrix (Fin N) (Fin N) ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) : Fin N × Fin N :=
  uniformizedJumpPath (fun _ ↦ coalescingPairGenerator (dualMigrationGraph M h P_eq))
    (equilibriumPairUnifRate M h P_eq) p₀ s ω

/-- Definitional expansion of `equilibriumLineagePair`. -/
theorem equilibriumLineagePair_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P_eq : Matrix (Fin N) (Fin N) ℝ) (p₀ : Fin N × Fin N) (s : ℝ) (ω : DualSample) :
    equilibriumLineagePair M h P_eq p₀ s ω =
      uniformizedJumpPath (fun _ ↦ coalescingPairGenerator (dualMigrationGraph M h P_eq))
        (equilibriumPairUnifRate M h P_eq) p₀ s ω := by rfl

/-- Coalescence time `T_{i j} := inf { u > 0 : S_i(u) = S_j(u) }` of the equilibrium ancestral
lineage pair starting from `p₀`. -/
noncomputable def equilibriumCoalescenceTime {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P_eq : Matrix (Fin N) (Fin N) ℝ) (p₀ : Fin N × Fin N) (ω : DualSample) : ℝ≥0∞ :=
  hittingTime (fun _ ↦ coalescingPairGenerator (dualMigrationGraph M h P_eq))
    (equilibriumPairUnifRate M h P_eq) (pairDiagonal N) p₀ ω

/-- Definitional expansion of `equilibriumCoalescenceTime`. -/
theorem equilibriumCoalescenceTime_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P_eq : Matrix (Fin N) (Fin N) ℝ) (p₀ : Fin N × Fin N) (ω : DualSample) :
    equilibriumCoalescenceTime M h P_eq p₀ ω =
      hittingTime (fun _ ↦ coalescingPairGenerator (dualMigrationGraph M h P_eq))
        (equilibriumPairUnifRate M h P_eq) (pairDiagonal N) p₀ ω := by rfl

private lemma equilibriumPairUnifRate_pos {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ}
    {P_eq : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ a b, 0 ≤ M a b)
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P_eq a b ∈ Set.Icc (0 : ℝ) 1) :
    0 < equilibriumPairUnifRate M h P_eq := by
  rw [equilibriumPairUnifRate_def]
  have hsum : 0 ≤ ∑ a : Fin N, ∑ b : Fin N, dualMigrationGraph M h P_eq a b :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hM b a) (hh_nn _ (hP_mem a b))
  linarith

private lemma departureRate_dualMigrationGraph_le_equilibriumPairUnifRate {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {P_eq : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ a b, 0 ≤ M a b) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P_eq a b ∈ Set.Icc (0 : ℝ) 1) (p : Fin N × Fin N) :
    Matrix.departureRate (coalescingPairGenerator (dualMigrationGraph M h P_eq)) p ≤
      equilibriumPairUnifRate M h P_eq := by
  let B : ℝ := ∑ a : Fin N, ∑ b : Fin N, dualMigrationGraph M h P_eq a b
  have hW_nn (a b : Fin N) : 0 ≤ dualMigrationGraph M h P_eq a b :=
    mul_nonneg (hM b a) (hh_nn _ (hP_mem a b))
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hW_nn a b
  have hrow (a : Fin N) : ∑ k ∈ Finset.univ.erase a, dualMigrationGraph M h P_eq a k ≤ B :=
    (Finset.sum_le_univ_sum_of_nonneg (hW_nn a)).trans
      (Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun b _ ↦ hW_nn x b) (Finset.mem_univ a))
  exact (departureRate_coalescingPairGenerator_le hB_nn hrow p).trans
    (by rw [equilibriumPairUnifRate_def]; dsimp only [B]; linarith)

private lemma exists_continuous_nonneg_eq_on_finset (F : Finset ℝ) {h : ℝ → ℝ}
    (hh : ∀ x ∈ F, 0 ≤ h x) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ ∀ x ∈ F, g x = h x := by
  classical
  let D : Finset (ℝ × ℝ) := (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2
  let δ : ℝ := if hD : D.Nonempty then D.inf' hD (fun p ↦ |p.1 - p.2|) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hD
    · rw [Finset.lt_inf'_iff]
      exact fun p hp ↦ abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    · exact zero_lt_one
  let g : ℝ → ℝ := fun x ↦ ∑ a ∈ F, h a * max (1 - |x - a| / δ) 0
  refine ⟨g, continuous_finsetSum F fun a _ ↦ continuous_const.mul
    ((continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ)).max
      continuous_const),
    fun x ↦ Finset.sum_nonneg fun a ha ↦ mul_nonneg (hh a ha) (le_max_right _ _), fun b hb ↦ ?_⟩
  dsimp only [g]; rw [Finset.sum_eq_single b]
  · simp [sub_self, zero_div]
  · intro a ha hab
    have hmem : (b, a) ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hab.symm⟩
    have hδ_le : δ ≤ |b - a| := by
      dsimp only [δ]; split_ifs with hD
      · exact Finset.inf'_le _ hmem
      · exact absurd ⟨(b, a), hmem⟩ hD
    have hdiv : 1 ≤ |b - a| / δ := (one_le_div hδ_pos).mpr hδ_le
    rw [max_eq_right (by linarith), mul_zero]
  · intro hnot; exact absurd hb hnot

/-- **Coalescing Laplace-transform characterization of proximity equilibria**: at any
`[0, 1]`-valued proximity equilibrium `P_eq` under `0 < μ`, nonnegative migration `M`, and
nonnegative feedback `h` on `[0, 1]`, each entry `P_eq i j` equals the Laplace transform
`E[e^{-2 μ T_{i j}} 1_{T_{i j} < ∞}]` of the coalescence time of ancestral lineages evolving on
`dualMigrationGraph M h P_eq`. -/
theorem equilibriumProximity_eq_expect_exp_coalescenceTime {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {P_eq : Matrix (Fin N) (Fin N) ℝ}
    (hμ : 0 < μ) (hM : ∀ a b, 0 ≤ M a b) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P_eq a b ∈ Set.Icc (0 : ℝ) 1) (hP_eq : IsProximityEquilibrium μ M h P_eq)
    (i j : Fin N) :
    P_eq i j = ∫ ω : DualSample,
      (if equilibriumCoalescenceTime M h P_eq (i, j) ω < ⊤ then
        Real.exp (-(2 * μ * (equilibriumCoalescenceTime M h P_eq (i, j) ω).toReal)) else 0)
      ∂dualSampleMeasure := by
  let F : Finset ℝ := Finset.univ.image fun p : Fin N × Fin N ↦ P_eq p.1 p.2
  obtain ⟨g, hg_cont, hg_nn, hg_eq⟩ := exists_continuous_nonneg_eq_on_finset F fun x hx ↦ by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx; exact hh_nn _ (hP_mem p.1 p.2)
  have hg_P (a b : Fin N) : g (P_eq a b) = h (P_eq a b) :=
    hg_eq _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩)
  let W := dualMigrationGraph M h P_eq
  let Q₀ : ℝ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ := fun _ ↦ coalescingPairGenerator W
  let Λ := equilibriumPairUnifRate M h P_eq
  let T := equilibriumCoalescenceTime M h P_eq (i, j)
  let S := equilibriumLineagePair M h P_eq (i, j)
  have hΛ : 0 < Λ := equilibriumPairUnifRate_pos hM hh_nn hP_mem
  have hQ_bdd (s : ℝ) (_ : 0 ≤ s) (p : Fin N × Fin N) : Matrix.departureRate (Q₀ s) p ≤ Λ :=
    departureRate_dualMigrationGraph_le_equilibriumPairUnifRate hM hh_nn hP_mem p
  have hgen_eq (t : ℝ) : backwardCoalescingGeneratorOf M g (fun _ ↦ P_eq) t = Q₀ := by
    funext s; rw [backwardCoalescingGeneratorOf_def]; dsimp only [Q₀, W]
    congr 1; ext a k; rw [backwardCoalescingRate_apply, hg_P k a, hP_eq.2.1 k a,
      dualMigrationGraph_apply]
  have hdrift_eq (a b : Fin N) : proximityDrift μ M g P_eq a b = 0 := by
    by_cases hab : a = b
    · subst hab; exact proximityDrift_diag μ M g P_eq a
    · rw [proximityDrift_of_ne μ M g P_eq hab]
      simpa only [proximityDrift_of_ne μ M h P_eq hab, hg_P] using hP_eq.2.2 a b hab
  let I₁ : ℝ → ℝ := fun t ↦ ∫ ω : DualSample,
    (if T ω ≤ ENNReal.ofReal t then Real.exp (-(2 * μ * (T ω).toReal)) else 0) ∂dualSampleMeasure
  let R₂ : ℝ → ℝ := fun t ↦ Real.exp (-(2 * μ * t)) * ∫ ω : DualSample,
    (if ENNReal.ofReal t < T ω then P_eq (S t ω).1 (S t ω).2 else 0) ∂dualSampleMeasure
  have hident (t : ℝ) (ht : 0 ≤ t) : P_eq i j = I₁ t + R₂ t := by
    have hd := eq_dualRel_of_hasDerivAt (P := fun _ ↦ P_eq) (Λ := Λ) hμ.le hM
      hg_cont.continuousOn (fun x _ ↦ hg_nn x) ht continuousOn_const (fun _ _ ↦ hP_eq.1)
      (fun _ _ ↦ hP_eq.2.1) (fun _ _ ↦ hP_mem)
      (fun u _ a b ↦ by rw [hdrift_eq a b]; exact hasDerivAt_const u (P_eq a b)) hΛ
      (fun s hs p ↦ by rw [hgen_eq t]; exact hQ_bdd s hs p) i j
    have hT_eq : coalescenceTimeOf M g (fun _ ↦ P_eq) Λ t (i, j) = T := by
      funext ω; rw [coalescenceTimeOf_def, hgen_eq t]; rfl
    have hS_eq : ancestralLineagePairOf M g (fun _ ↦ P_eq) Λ t (i, j) t = S t := by
      funext ω; rw [ancestralLineagePairOf_def, hgen_eq t]; rfl
    simpa only [hT_eq, hS_eq, I₁, R₂] using hd
  have hI₁_tend : Tendsto I₁ atTop (𝓝 (∫ ω : DualSample,
      (if T ω < ⊤ then Real.exp (-(2 * μ * (T ω).toReal)) else 0) ∂dualSampleMeasure)) :=
    tendsto_integral_exp_hittingTime_le hΛ.le continuous_const.measurable (pairDiagonal N) (i, j)
      (by positivity : 0 ≤ 2 * μ)
  have hR₂_tend : Tendsto R₂ atTop (𝓝 0) := by
    have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * μ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * μ) tendsto_id)
    refine squeeze_zero_norm' (a := fun t ↦ Real.exp (-(2 * μ * t))) ?_ hexp_tend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    dsimp only [R₂]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    calc |∫ ω : DualSample, (if ENNReal.ofReal t < T ω then P_eq (S t ω).1 (S t ω).2 else 0)
            ∂dualSampleMeasure|
        ≤ ∫ ω : DualSample, |(if ENNReal.ofReal t < T ω then P_eq (S t ω).1 (S t ω).2 else 0)|
            ∂dualSampleMeasure := abs_integral_le_integral_abs
      _ ≤ ∫ _ω : DualSample, (1 : ℝ) ∂dualSampleMeasure := by
          let _ : MeasurableSpace (Fin N × Fin N) := ⊤
          have hSing : MeasurableSingletonClass (Fin N × Fin N) := ⟨fun _ ↦ trivial⟩
          have hmS : Measurable (S t) :=
            measurable_uniformizedJumpPath continuous_const.measurable Λ (i, j) t
          have hmT : Measurable T :=
            measurable_hittingTime hΛ.le continuous_const.measurable (pairDiagonal N) (i, j)
          have hmeas : Measurable (fun ω : DualSample ↦
              |(if ENNReal.ofReal t < T ω then P_eq (S t ω).1 (S t ω).2 else 0)|) :=
            continuous_abs.measurable.comp (Measurable.ite (measurableSet_lt measurable_const hmT)
              ((show Measurable fun p : Fin N × Fin N ↦ P_eq p.1 p.2 from measurable_of_finite _)
                |>.comp hmS) measurable_const)
          refine integral_mono (Integrable.mono' (integrable_const (1 : ℝ))
            hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)) (integrable_const 1)
            fun ω ↦ ?_
          · rw [Real.norm_eq_abs, abs_abs]
            split_ifs
            · rw [abs_of_nonneg (hP_mem _ _).1]; exact (hP_mem _ _).2
            · norm_num
          · split_ifs
            · rw [abs_of_nonneg (hP_mem _ _).1]; exact (hP_mem _ _).2
            · norm_num
      _ = 1 := by simp
  have hsum_tend : Tendsto (fun t ↦ I₁ t + R₂ t) atTop (𝓝 (∫ ω : DualSample,
      (if T ω < ⊤ then Real.exp (-(2 * μ * (T ω).toReal)) else 0) ∂dualSampleMeasure)) := by
    simpa using hI₁_tend.add hR₂_tend
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hident t ht)) hsum_tend

/-- **Probabilistic positivity criterion for equilibrium genetic proximity**: if the equilibrium
ancestral lineages starting from `(i, j)` coalesce in finite time with strictly positive
probability, then `0 < P_eq i j`. -/
theorem pos_of_equilibriumCoalescenceTime_lt_top_pos {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {P_eq : Matrix (Fin N) (Fin N) ℝ}
    (hμ : 0 < μ) (hM : ∀ a b, 0 ≤ M a b) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ a b, P_eq a b ∈ Set.Icc (0 : ℝ) 1) (hP_eq : IsProximityEquilibrium μ M h P_eq)
    {i j : Fin N}
    (hcoal : 0 < dualSampleMeasure {ω | equilibriumCoalescenceTime M h P_eq (i, j) ω < ⊤}) :
    0 < P_eq i j := by
  rw [equilibriumProximity_eq_expect_exp_coalescenceTime hμ hM hh_nn hP_mem hP_eq i j]
  let T := equilibriumCoalescenceTime M h P_eq (i, j)
  let f : DualSample → ℝ := fun ω ↦ if T ω < ⊤ then Real.exp (-(2 * μ * (T ω).toReal)) else 0
  have hΛ : 0 < equilibriumPairUnifRate M h P_eq := equilibriumPairUnifRate_pos hM hh_nn hP_mem
  have hmT : Measurable T :=
    measurable_hittingTime hΛ.le continuous_const.measurable (pairDiagonal N) (i, j)
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt hmT measurable_const)
      (Real.measurable_exp.comp (measurable_const.mul hmT.ennreal_toReal).neg) measurable_const
  have hf_int : Integrable f dualSampleMeasure :=
    Integrable.mono' (integrable_const (1 : ℝ)) hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp only [f]; rw [Real.norm_eq_abs]; split_ifs
        · rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [ENNReal.toReal_nonneg (a := T ω)])
        · norm_num)
  have hf_nn : 0 ≤ f := fun ω ↦ by
    dsimp only [f]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  change 0 < ∫ ω : DualSample, f ω ∂dualSampleMeasure
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hf_nn hf_int]
  have hsupp : Function.support f = {ω | T ω < ⊤} := by
    ext ω; simp [Function.mem_support, f, (Real.exp_pos _).ne']
  rwa [hsupp]

end EquilibriumCoalescence

/-! ### 4. Two-Population Coalescing Fixed-Point Formula (`sec:2pop`, `eq:FxPtPb_dim2`) -/

section TwoPopCoalescence

/-- Symmetric two-population migration matrix `!![0, m; m, 0]` on `Fin 2`. -/
def twoPopMigration (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, m], ![m, 0]]

/-- Definitional expansion of `twoPopMigration`. -/
theorem twoPopMigration_def (m : ℝ) :
    twoPopMigration m = Matrix.of ![![0, m], ![m, 0]] := by rfl

/-- Entrywise evaluation of `twoPopMigration`. -/
@[simp] theorem twoPopMigration_zero_zero (m : ℝ) : twoPopMigration m 0 0 = 0 := by rfl

/-- Off-diagonal entry `(0, 1)` of `twoPopMigration`. -/
@[simp] theorem twoPopMigration_zero_one (m : ℝ) : twoPopMigration m 0 1 = m := by rfl

/-- Off-diagonal entry `(1, 0)` of `twoPopMigration`. -/
@[simp] theorem twoPopMigration_one_zero (m : ℝ) : twoPopMigration m 1 0 = m := by rfl

/-- Diagonal entry `(1, 1)` of `twoPopMigration`. -/
@[simp] theorem twoPopMigration_one_one (m : ℝ) : twoPopMigration m 1 1 = 0 := by rfl

/-- In the symmetric two-population model (`M 0 1 = M 1 0 = m`), the coalescing departure rate from
`(0, 1) : Fin 2 × Fin 2` into the diagonal `{(0, 0), (1, 1)}` equals `2 * m * h p`. -/
theorem departureRate_coalescingPairGenerator_twoPop {m p : ℝ} {M P : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ℝ → ℝ) (hM01 : M 0 1 = m) (hM10 : M 1 0 = m) (hP01 : P 0 1 = p) (hP10 : P 1 0 = p) :
    Matrix.departureRate (coalescingPairGenerator (dualMigrationGraph M h P)) (0, 1) =
      2 * m * h p := by
  rw [departureRate_coalescingPairGenerator_of_ne _ (by decide : (0 : Fin 2) ≠ 1),
    show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    show Finset.univ.erase (1 : Fin 2) = {0} by decide,
    Finset.sum_singleton, Finset.sum_singleton, dualMigrationGraph_apply,
    dualMigrationGraph_apply, hM10, hM01, hP01, hP10]
  ring

/-- **Explicit Laplace transform of the two-population coalescence time**: for any symmetric
zero-diagonal two-population migration matrix `M` (`M 0 1 = M 1 0 = m ≥ 0`, `M 0 0 = M 1 1 = 0`),
`0 < μ`, and `P 0 1 = P 1 0 = p` with `0 ≤ h p`, the Laplace transform
`E[e^{-2 μ T_{0 1}} 1_{T_{0 1} < ∞}]` equals `(m * h p) / (μ + m * h p)`. -/
theorem integral_exp_equilibriumCoalescenceTime_twoPop {μ m p : ℝ} {M P : Matrix (Fin 2) (Fin 2) ℝ}
    {h : ℝ → ℝ} (hμ : 0 < μ) (hm : 0 ≤ m) (hhp : 0 ≤ h p)
    (hM_diag : ∀ i : Fin 2, M i i = 0) (hM01 : M 0 1 = m) (hM10 : M 1 0 = m)
    (hP01 : P 0 1 = p) (hP10 : P 1 0 = p) :
    ∫ ω : DualSample,
        (if equilibriumCoalescenceTime M h P (0, 1) ω < ⊤ then
          Real.exp (-(2 * μ * (equilibriumCoalescenceTime M h P (0, 1) ω).toReal)) else 0)
        ∂dualSampleMeasure =
      (m * h p) / (μ + m * h p) := by
  let g : ℝ → ℝ := fun _ ↦ h p
  have hden : 0 < μ + m * h p := by positivity
  let q_star : ℝ := (m * h p) / (μ + m * h p)
  have hq_mem : q_star ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (mul_nonneg hm hhp) hden.le,
    (div_le_one hden).mpr (by linarith [mul_nonneg hm hhp])⟩
  let Q_eq : Matrix (Fin 2) (Fin 2) ℝ := pairToMatrix (fun _ : SymPair 2 ↦ q_star)
  have hQ_mem (a b : Fin 2) : Q_eq a b ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [Q_eq]; by_cases hab : a = b
    · subst hab; rw [pairToMatrix_diag]; exact ⟨zero_le_one, le_rfl⟩
    · rw [pairToMatrix_apply_of_ne _ hab]; exact hq_mem
  have hM_nn (a b : Fin 2) : 0 ≤ M a b :=
    match a, b with
    | 0, 0 => (hM_diag 0).ge
    | 0, 1 => hM01 ▸ hm
    | 1, 0 => hM10 ▸ hm
    | 1, 1 => (hM_diag 1).ge
  have hQ_eq : IsProximityEquilibrium μ M g Q_eq := by
    rw [isProximityEquilibrium_iff_pairDrift_eq_zero]
    refine ⟨pairToMatrix_diag _, pairToMatrix_symm _, ?_⟩
    ext e
    rw [matrixToPair_pairToMatrix, pairDrift_twoPop μ m M g hM01 hM10 _ e]
    simp only [Pi.zero_apply, g, q_star]
    field_simp [hden.ne']; ring
  have hgraph : dualMigrationGraph M g Q_eq = dualMigrationGraph M h P := by
    ext a b; rw [dualMigrationGraph_apply, dualMigrationGraph_apply]
    match a, b with
    | 0, 0 => simp [hM_diag 0]
    | 0, 1 => simp [hM10, hP01, g]
    | 1, 0 => simp [hM01, hP10, g]
    | 1, 1 => simp [hM_diag 1]
  have hT_eq : equilibriumCoalescenceTime M g Q_eq (0, 1) =
      equilibriumCoalescenceTime M h P (0, 1) := by
    funext ω
    simp only [equilibriumCoalescenceTime_def, equilibriumPairUnifRate_def, hgraph]
  have hlap := equilibriumProximity_eq_expect_exp_coalescenceTime hμ hM_nn (fun _ _ ↦ hhp)
    hQ_mem hQ_eq 0 1
  have hQ01 : Q_eq 0 1 = (m * h p) / (μ + m * h p) :=
    pairToMatrix_of_lt (fun _ : SymPair 2 ↦ q_star) (by decide)
  rw [hQ01, hT_eq] at hlap
  exact hlap.symm

/-- Specialization of `integral_exp_equilibriumCoalescenceTime_twoPop` to `twoPopMigration m`. -/
theorem integral_exp_equilibriumCoalescenceTime_twoPopMigration {μ m p : ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} {h : ℝ → ℝ} (hμ : 0 < μ) (hm : 0 ≤ m) (hhp : 0 ≤ h p)
    (hP01 : P 0 1 = p) (hP10 : P 1 0 = p) :
    ∫ ω : DualSample,
        (if equilibriumCoalescenceTime (twoPopMigration m) h P (0, 1) ω < ⊤ then
          Real.exp (-(2 * μ *
            (equilibriumCoalescenceTime (twoPopMigration m) h P (0, 1) ω).toReal)) else 0)
        ∂dualSampleMeasure =
      (m * h p) / (μ + m * h p) :=
  integral_exp_equilibriumCoalescenceTime_twoPop hμ hm hhp
    (fun i ↦ match i with | 0 => rfl | 1 => rfl) rfl rfl hP01 hP10

/-- **Two-population coalescing fixed-point equation**: combining the general coalescing equilibrium
theorem with the explicit two-population Laplace transform recovers
`P_eq 0 1 = (m * h (P_eq 0 1)) / (μ + m * h (P_eq 0 1))`. -/
theorem equilibrium_twoPop_eq_div {μ m : ℝ} {M P_eq : Matrix (Fin 2) (Fin 2) ℝ} {h : ℝ → ℝ}
    (hμ : 0 < μ) (hm : 0 ≤ m) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hM_diag : ∀ i : Fin 2, M i i = 0) (hM01 : M 0 1 = m) (hM10 : M 1 0 = m)
    (hP_mem : ∀ a b : Fin 2, P_eq a b ∈ Set.Icc (0 : ℝ) 1)
    (hP_eq : IsProximityEquilibrium μ M h P_eq) :
    P_eq 0 1 = (m * h (P_eq 0 1)) / (μ + m * h (P_eq 0 1)) := by
  have hM_nn (a b : Fin 2) : 0 ≤ M a b :=
    match a, b with
    | 0, 0 => (hM_diag 0).ge
    | 0, 1 => hM01 ▸ hm
    | 1, 0 => hM10 ▸ hm
    | 1, 1 => (hM_diag 1).ge
  exact (equilibriumProximity_eq_expect_exp_coalescenceTime hμ hM_nn hh_nn hP_mem hP_eq 0 1).trans
    (integral_exp_equilibriumCoalescenceTime_twoPop hμ hm (hh_nn _ (hP_mem 0 1)) hM_diag hM01
      hM10 rfl (hP_eq.2.1 1 0))

end TwoPopCoalescence

end Papers.arxiv_2503_22784
