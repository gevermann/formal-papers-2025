module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Michel, "Wasserstein error bounds for aggregations of continuous-time Markov chains",
arXiv:2512.16634 (2025-12-18), https://arxiv.org/abs/2512.16634. Original paper copyright (c)
2025 Fabian Michel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2512_16634.Preliminaries
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Danskin Right-Derivative Formula for the Finite $1$-Wasserstein Distance

This module formalizes Section 3.1 (`\label{lem:wdderivative}`) of Fabian Michel,
*"Wasserstein error bounds for aggregations of continuous-time Markov chains"* (`arXiv:2512.16634`),
establishing the right-hand derivative formula for the $1$-Wasserstein distance between
time-dependent probability distributions $p_u, q_u$ on a finite pseudometric state space:
$$\left.\frac{\mathrm{d}}{\mathrm{d} u}\right|_{u = t^+} W_1(p_u, q_u)
  = \max_{f \in M(p_t, q_t)} (\dot{p}_t^{\top} - \dot{q}_t^{\top}) f,$$
where $M(p, q)$ is the compact set of bounded $1$-Lipschitz Kantorovich potentials attaining
$W_1(p, q)$. In this finite-dimensional linear pairing setting, existence of the right-hand
derivative of $p_u$ and $q_u$ at the basepoint $t$ suffices for uniform convergence of slopes
over the compact potential set, so extra continuity or local boundedness hypotheses on
$(t, \infty)$ are not needed.

## Main declarations

* `Papers.«arxiv-2512.16634».optimalPotentials`,
  `Papers.«arxiv-2512.16634».optimalPotentials_def`,
  `Papers.«arxiv-2512.16634».mem_optimalPotentials_iff`,
  `Papers.«arxiv-2512.16634».optimalPotentials_subset_isBoundedLipPot`,
  `Papers.«arxiv-2512.16634».optimalPotentials_nonempty`,
  `Papers.«arxiv-2512.16634».isClosed_optimalPotentials`,
  `Papers.«arxiv-2512.16634».isCompact_optimalPotentials`,
  `Papers.«arxiv-2512.16634».optimalPotentials_self`.
* `Papers.«arxiv-2512.16634».optimalPotentialsDerivSup`,
  `Papers.«arxiv-2512.16634».optimalPotentialsDerivSup_def`,
  `Papers.«arxiv-2512.16634».dotProduct_le_optimalPotentialsDerivSup`,
  `Papers.«arxiv-2512.16634».exists_mem_optimalPotentials_eq_optimalPotentialsDerivSup`,
  `Papers.«arxiv-2512.16634».optimalPotentialsDerivSup_le_sSup_isBoundedLipPot`,
  `Papers.«arxiv-2512.16634».optimalPotentialsDerivSup_self`.
* `Papers.«arxiv-2512.16634».hasDerivWithinAt_wassersteinVec_of_isProbDist`,
  `Papers.«arxiv-2512.16634».hasDerivWithinAt_Ici_wassersteinVec_of_isProbDist`,
  `Papers.«arxiv-2512.16634».hasDerivWithinAt_wassersteinVec_at`,
  `Papers.«arxiv-2512.16634».hasDerivWithinAt_Ici_wassersteinVec_at`,
  `Papers.«arxiv-2512.16634».hasDerivWithinAt_wassersteinVec`,
  `Papers.«arxiv-2512.16634».hasDerivWithinAt_Ici_wassersteinVec`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec_at`,
  `Papers.«arxiv-2512.16634».derivWithin_Ici_wassersteinVec_at`,
  `Papers.«arxiv-2512.16634».derivWithin_wassersteinVec`,
  `Papers.«arxiv-2512.16634».derivWithin_Ici_wassersteinVec`.

## Source correspondence

`main.tex`, `arXiv:2512.16634` (Section 3.1):
* Lemma `\label{lem:wdderivative}`: `optimalPotentials`, `optimalPotentialsDerivSup`,
  `hasDerivWithinAt_wassersteinVec`, `hasDerivWithinAt_Ici_wassersteinVec`,
  `hasDerivWithinAt_wassersteinVec_at`, `hasDerivWithinAt_Ici_wassersteinVec_at`,
  `hasDerivWithinAt_wassersteinVec_of_isProbDist`,
  `hasDerivWithinAt_Ici_wassersteinVec_of_isProbDist`.

-/

@[expose] public section

open scoped BigOperators Matrix Topology
open Filter ProbabilityTheory

namespace Papers.arxiv_2512_16634

/-! ### 1. Optimal bounded $1$-Lipschitz Kantorovich potentials -/

section OptimalPotentials

variable {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]

/-- The set `M(p, q)` of bounded $1$-Lipschitz potentials `f` attaining `(p - q) ⬝ᵥ f =
wassersteinVec p q`. -/
noncomputable def optimalPotentials (p q : S → ℝ) : Set (S → ℝ) :=
  {f : S → ℝ | IsBoundedLipPot f ∧ (p - q) ⬝ᵥ f = wassersteinVec p q}

/-- Definitional equation for `optimalPotentials`. -/
theorem optimalPotentials_def (p q : S → ℝ) :
    optimalPotentials p q =
      {f : S → ℝ | IsBoundedLipPot f ∧ (p - q) ⬝ᵥ f = wassersteinVec p q} :=
  rfl

/-- Characterization of membership in `optimalPotentials`. -/
@[simp, grind =]
theorem mem_optimalPotentials_iff {p q f : S → ℝ} :
    f ∈ optimalPotentials p q ↔ IsBoundedLipPot f ∧ (p - q) ⬝ᵥ f = wassersteinVec p q :=
  Iff.rfl

/-- Every optimal potential belongs to `{f : S → ℝ | IsBoundedLipPot f}`. -/
theorem optimalPotentials_subset_isBoundedLipPot (p q : S → ℝ) :
    optimalPotentials p q ⊆ {f : S → ℝ | IsBoundedLipPot f} :=
  fun _ hf ↦ (mem_optimalPotentials_iff.mp hf).1

/-- For equal-mass nonnegative vectors `p, q`, `optimalPotentials p q` is nonempty. -/
theorem optimalPotentials_nonempty {p q : S → ℝ} (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s)
    (hmass : ∑ s, p s = ∑ s, q s) : (optimalPotentials p q).Nonempty := by
  obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hp hq hmass
  exact ⟨f, mem_optimalPotentials_iff.mpr ⟨hf, hfeq⟩⟩

/-- `optimalPotentials p q` is closed in `S → ℝ`. -/
theorem isClosed_optimalPotentials (p q : S → ℝ) : IsClosed (optimalPotentials p q) := by
  have hcont : Continuous (fun f : S → ℝ ↦ (p - q) ⬝ᵥ f) :=
    continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_apply s)
  have heq : optimalPotentials p q =
      {f : S → ℝ | IsBoundedLipPot f} ∩ {f : S → ℝ | (p - q) ⬝ᵥ f = wassersteinVec p q} := by
    ext f
    simp
  rw [heq]
  exact (isClosed_setOf_isBoundedLipPot S).inter (isClosed_eq hcont continuous_const)

/-- `optimalPotentials p q` is compact in `S → ℝ`. -/
theorem isCompact_optimalPotentials (p q : S → ℝ) : IsCompact (optimalPotentials p q) :=
  (isCompact_setOf_isBoundedLipPot S).of_isClosed_subset
    (isClosed_optimalPotentials p q) (optimalPotentials_subset_isBoundedLipPot p q)

/-- For a nonnegative vector `p`, every bounded $1$-Lipschitz potential is optimal for `(p, p)`. -/
theorem optimalPotentials_self {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) :
    optimalPotentials p p = {f : S → ℝ | IsBoundedLipPot f} := by
  ext f
  simp [wassersteinVec_self hp]

end OptimalPotentials

/-! ### 2. Supremum of directional derivatives over optimal potentials -/

section OptimalPotentialsDerivSup

variable {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]

/-- Supremum of `(p' - q') ⬝ᵥ f` over all optimal bounded $1$-Lipschitz potentials
`f ∈ optimalPotentials p q`. -/
noncomputable def optimalPotentialsDerivSup (p q p' q' : S → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f ∈ optimalPotentials p q, (p' - q') ⬝ᵥ f = r}

/-- Definitional equation for `optimalPotentialsDerivSup`. -/
theorem optimalPotentialsDerivSup_def (p q p' q' : S → ℝ) :
    optimalPotentialsDerivSup p q p' q' =
      sSup {r : ℝ | ∃ f ∈ optimalPotentials p q, (p' - q') ⬝ᵥ f = r} :=
  rfl

private theorem dotProduct_sub_le_sum_abs_mul_stateDiam (p' q' : S → ℝ) {f : S → ℝ}
    (hf : IsBoundedLipPot f) :
    (p' - q') ⬝ᵥ f ≤ (∑ s : S, |p' s - q' s|) * stateDiam S := by
  rw [dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  calc
    (p' - q') s * f s ≤ |(p' s - q' s) * f s| := le_abs_self _
    _ = |p' s - q' s| * |f s| := abs_mul _ _
    _ ≤ |p' s - q' s| * stateDiam S := mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg (hf.nonneg s)]; exact hf.le_stateDiam s) (abs_nonneg _)

private theorem optimalPotentialsDerivSup_bddAbove (p q p' q' : S → ℝ) :
    BddAbove {r : ℝ | ∃ f ∈ optimalPotentials p q, (p' - q') ⬝ᵥ f = r} := by
  refine ⟨(∑ s : S, |p' s - q' s|) * stateDiam S, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact dotProduct_sub_le_sum_abs_mul_stateDiam p' q'
    (optimalPotentials_subset_isBoundedLipPot p q hf)

/-- Every optimal potential `f ∈ optimalPotentials p q` satisfies
`(p' - q') ⬝ᵥ f ≤ optimalPotentialsDerivSup p q p' q'`. -/
theorem dotProduct_le_optimalPotentialsDerivSup (p q p' q' : S → ℝ) {f : S → ℝ}
    (hf : f ∈ optimalPotentials p q) :
    (p' - q') ⬝ᵥ f ≤ optimalPotentialsDerivSup p q p' q' :=
  le_csSup (optimalPotentialsDerivSup_bddAbove p q p' q') ⟨f, hf, rfl⟩

/-- Attainment: for equal-mass nonnegative vectors `p, q`, some optimal potential
`f ∈ optimalPotentials p q` realizes `(p' - q') ⬝ᵥ f = optimalPotentialsDerivSup p q p' q'`. -/
theorem exists_mem_optimalPotentials_eq_optimalPotentialsDerivSup {p q : S → ℝ}
    (hp : ∀ s, 0 ≤ p s) (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, p s = ∑ s, q s)
    (p' q' : S → ℝ) :
    ∃ f ∈ optimalPotentials p q, (p' - q') ⬝ᵥ f = optimalPotentialsDerivSup p q p' q' := by
  have hne : (optimalPotentials p q).Nonempty := optimalPotentials_nonempty hp hq hmass
  have hcont : Continuous (fun f : S → ℝ ↦ (p' - q') ⬝ᵥ f) :=
    continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_apply s)
  obtain ⟨f, hf, hmax⟩ := (isCompact_optimalPotentials p q).exists_isMaxOn hne hcont.continuousOn
  refine ⟨f, hf, le_antisymm (dotProduct_le_optimalPotentialsDerivSup p q p' q' hf) ?_⟩
  obtain ⟨g₀, hg₀⟩ := hne
  refine csSup_le ⟨(p' - q') ⬝ᵥ g₀, g₀, hg₀, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact isMaxOn_iff.mp hmax g hg

/-- The supremum over `optimalPotentials p q` is bounded above by the supremum over all bounded
$1$-Lipschitz potentials. -/
theorem optimalPotentialsDerivSup_le_sSup_isBoundedLipPot (p q p' q' : S → ℝ) :
    optimalPotentialsDerivSup p q p' q' ≤
      sSup {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (p' - q') ⬝ᵥ f = r} := by
  have hbd : BddAbove {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (p' - q') ⬝ᵥ f = r} := by
    refine ⟨(∑ s : S, |p' s - q' s|) * stateDiam S, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact dotProduct_sub_le_sum_abs_mul_stateDiam p' q' hf
  have h0 : (0 : ℝ) ≤ sSup {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (p' - q') ⬝ᵥ f = r} :=
    le_csSup hbd ⟨0, isBoundedLipPot_zero, dotProduct_zero _⟩
  rw [optimalPotentialsDerivSup_def]
  refine Real.sSup_le ?_ h0
  rintro _ ⟨f, hf, rfl⟩
  exact le_csSup hbd ⟨f, optimalPotentials_subset_isBoundedLipPot p q hf, rfl⟩

/-- When `p` is nonnegative, `optimalPotentialsDerivSup p p p' q'` reduces to the supremum of
`(p' - q') ⬝ᵥ f` over all bounded $1$-Lipschitz potentials. -/
theorem optimalPotentialsDerivSup_self {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (p' q' : S → ℝ) :
    optimalPotentialsDerivSup p p p' q' =
      sSup {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (p' - q') ⬝ᵥ f = r} := by
  rw [optimalPotentialsDerivSup_def]
  congr 1
  ext r
  simp [optimalPotentials_self hp]

end OptimalPotentialsDerivSup

/-! ### 3. Danskin right-derivative theorem for `wassersteinVec` -/

section DanskinDerivative

private lemma eventually_abs_dotProduct_sub_lt_of_tendsto {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {L : Filter ℝ} {g : ℝ → S → ℝ} {g₀ : S → ℝ}
    (hg : ∀ s : S, Tendsto (fun u ↦ g u s) L (𝓝 (g₀ s))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in L, ∀ f : S → ℝ, IsBoundedLipPot f → |g u ⬝ᵥ f - g₀ ⬝ᵥ f| < ε := by
  have hcard_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hdiam_pos : 0 < stateDiam S + 1 := by linarith [stateDiam_nonneg S]
  let η : ℝ := ε / ((Fintype.card S : ℝ) * (stateDiam S + 1))
  have hη : 0 < η := div_pos hε (mul_pos hcard_pos hdiam_pos)
  have hcoord : ∀ᶠ u in L, ∀ s : S, |g u s - g₀ s| < η :=
    eventually_all.mpr fun s ↦ by simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hg s) η hη
  refine hcoord.mono fun u hu f hf ↦ ?_
  calc
    |g u ⬝ᵥ f - g₀ ⬝ᵥ f|
        = |∑ s : S, (g u s - g₀ s) * f s| := by
          simp only [dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    _ ≤ ∑ s : S, |(g u s - g₀ s) * f s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : S, |g u s - g₀ s| * f s := Finset.sum_congr rfl fun s _ ↦ by
          rw [abs_mul, abs_of_nonneg (hf.nonneg s)]
    _ ≤ ∑ _s : S, η * stateDiam S := Finset.sum_le_sum fun s _ ↦
          mul_le_mul (hu s).le (hf.le_stateDiam s) (hf.nonneg s) hη.le
    _ = (Fintype.card S : ℝ) * stateDiam S * η := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ < (Fintype.card S : ℝ) * (stateDiam S + 1) * η := by
          have hpos : 0 < (Fintype.card S : ℝ) * η := mul_pos hcard_pos hη
          nlinarith
    _ = ε := by
          dsimp only [η]
          field_simp

/-- Danskin right-derivative theorem for `wassersteinVec` on `(t, ∞)` at an arbitrary basepoint
`t : ℝ`, assuming `p u` and `q u` are probability distributions for `u ≥ t` and have right
derivatives `pt'` and `qt'` at `t`. -/
theorem hasDerivWithinAt_wassersteinVec_of_isProbDist {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : ℝ → S → ℝ} {pt' qt' : S → ℝ} {t : ℝ}
    (hp : ∀ u ∈ Set.Ici t, IsProbDist (p u)) (hq : ∀ u ∈ Set.Ici t, IsProbDist (q u))
    (hdp : HasDerivWithinAt p pt' (Set.Ioi t) t) (hdq : HasDerivWithinAt q qt' (Set.Ioi t) t) :
    HasDerivWithinAt (fun u ↦ wassersteinVec (p u) (q u))
      (optimalPotentialsDerivSup (p t) (q t) pt' qt') (Set.Ioi t) t := by
  let W : ℝ → ℝ := fun u ↦ wassersteinVec (p u) (q u)
  let D : ℝ := optimalPotentialsDerivSup (p t) (q t) pt' qt'
  change HasDerivWithinAt W D (Set.Ioi t) t
  rw [hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl), Metric.tendsto_nhds]
  intro ε hε
  have hpt : IsProbDist (p t) := hp t le_rfl
  have hqt : IsProbDist (q t) := hq t le_rfl
  have hmass_t : ∑ s, p t s = ∑ s, q t s := hpt.sum_eq_one.trans hqt.sum_eq_one.symm
  have hdp_coord : ∀ s : S, HasDerivWithinAt (fun u ↦ p u s) (pt' s) (Set.Ioi t) t :=
    hasDerivWithinAt_pi.mp hdp
  have hdq_coord : ∀ s : S, HasDerivWithinAt (fun u ↦ q u s) (qt' s) (Set.Ioi t) t :=
    hasDerivWithinAt_pi.mp hdq
  have hslope_tendsto : ∀ s : S,
      Tendsto (fun u ↦ (u - t)⁻¹ * ((p u s - q u s) - (p t s - q t s)))
        (𝓝[>] t) (𝓝 (pt' s - qt' s)) := fun s ↦ by
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp
      ((hdp_coord s).fun_sub (hdq_coord s))
    simpa [slope_fun_def] using hs
  have hslope_unif : ∀ᶠ u in 𝓝[>] t, ∀ f : S → ℝ, IsBoundedLipPot f →
      |(u - t)⁻¹ * ((p u - q u) ⬝ᵥ f - (p t - q t) ⬝ᵥ f) - (pt' - qt') ⬝ᵥ f| < ε / 2 := by
    refine (eventually_abs_dotProduct_sub_lt_of_tendsto hslope_tendsto (half_pos hε)).mono
      fun u hu f hf ↦ ?_
    have heq : (fun s ↦ (u - t)⁻¹ * ((p u s - q u s) - (p t s - q t s))) ⬝ᵥ f =
        (u - t)⁻¹ * ((p u - q u) ⬝ᵥ f - (p t - q t) ⬝ᵥ f) := by
      simp only [dotProduct, Pi.sub_apply, mul_assoc, ← Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← sub_mul]
    rw [← heq]
    exact hu f hf
  obtain ⟨f₀, hf₀_mem, hf₀_deriv⟩ :=
    exists_mem_optimalPotentials_eq_optimalPotentialsDerivSup hpt.nonneg hqt.nonneg hmass_t pt' qt'
  have hf₀_pot : IsBoundedLipPot f₀ := (mem_optimalPotentials_iff.mp hf₀_mem).1
  have hf₀_val : (p t - q t) ⬝ᵥ f₀ = W t := (mem_optimalPotentials_iff.mp hf₀_mem).2
  have h_lower : ∀ᶠ u in 𝓝[>] t, D - ε < slope W t u := by
    filter_upwards [self_mem_nhdsWithin, hslope_unif] with u hu_gt h_unif
    have hpu : IsProbDist (p u) := hp u hu_gt.le
    have hqu : IsProbDist (q u) := hq u hu_gt.le
    have hmass_u : ∑ s, p u s = ∑ s, q u s := hpu.sum_eq_one.trans hqu.sum_eq_one.symm
    have hle_Wu : (p u - q u) ⬝ᵥ f₀ ≤ W u :=
      dotProduct_sub_le_wassersteinVec hpu.nonneg hqu.nonneg hmass_u hf₀_pot.isLipOne
    have hinv_nn : 0 ≤ (u - t)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hu_gt).le
    have hslope_ge :
        (u - t)⁻¹ * ((p u - q u) ⬝ᵥ f₀ - (p t - q t) ⬝ᵥ f₀) ≤ slope W t u := by
      rw [slope_def_module, smul_eq_mul, ← hf₀_val]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle_Wu _) hinv_nn
    have herr := (abs_lt.mp (h_unif f₀ hf₀_pot)).1
    rw [hf₀_deriv] at herr
    linarith
  have h_upper : ∀ᶠ u in 𝓝[>] t, slope W t u < D + ε := by
    let K : Set (S → ℝ) :=
      {f : S → ℝ | IsBoundedLipPot f} ∩ {f : S → ℝ | D + ε / 2 ≤ (pt' - qt') ⬝ᵥ f}
    have hcont_deriv : Continuous (fun f : S → ℝ ↦ (pt' - qt') ⬝ᵥ f) :=
      continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_apply s)
    have hK_compact : IsCompact K :=
      (isCompact_setOf_isBoundedLipPot S).inter_right (isClosed_le continuous_const hcont_deriv)
    have h_avoid_K : ∀ᶠ u in 𝓝[>] t, ∀ f : S → ℝ, IsBoundedLipPot f →
        (p u - q u) ⬝ᵥ f = W u → (pt' - qt') ⬝ᵥ f < D + ε / 2 := by
      by_cases hK : K.Nonempty
      · have hcont_t : Continuous (fun f : S → ℝ ↦ (p t - q t) ⬝ᵥ f) :=
          continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_apply s)
        obtain ⟨g, hgK, hg_max⟩ := hK_compact.exists_isMaxOn hK hcont_t.continuousOn
        let M_K : ℝ := (p t - q t) ⬝ᵥ g
        have hMK_le : M_K ≤ W t :=
          dotProduct_sub_le_wassersteinVec hpt.nonneg hqt.nonneg hmass_t hgK.1.isLipOne
        have hMK_ne : M_K ≠ W t := by
          intro hEq
          have hg_opt : g ∈ optimalPotentials (p t) (q t) :=
            mem_optimalPotentials_iff.mpr ⟨hgK.1, hEq⟩
          have hD_ge := dotProduct_le_optimalPotentialsDerivSup (p t) (q t) pt' qt' hg_opt
          have hg_ge : D + ε / 2 ≤ (pt' - qt') ⬝ᵥ g := hgK.2
          linarith
        have hδ_pos : 0 < W t - M_K := sub_pos.mpr (lt_of_le_of_ne hMK_le hMK_ne)
        have hcont_sub : ∀ s : S,
            Tendsto (fun u ↦ p u s - q u s) (𝓝[>] t) (𝓝 (p t s - q t s)) :=
          fun s ↦ (hdp_coord s).continuousWithinAt.sub (hdq_coord s).continuousWithinAt
        have hdiff_unif := eventually_abs_dotProduct_sub_lt_of_tendsto hcont_sub
          (div_pos hδ_pos (by norm_num : (0 : ℝ) < 3))
        filter_upwards [self_mem_nhdsWithin, hdiff_unif] with u hu_gt h_diff f hf_pot hf_val
        have hpu : IsProbDist (p u) := hp u hu_gt.le
        have hqu : IsProbDist (q u) := hq u hu_gt.le
        have hmass_u : ∑ s, p u s = ∑ s, q u s := hpu.sum_eq_one.trans hqu.sum_eq_one.symm
        have hWu_lo : W t - (W t - M_K) / 3 < W u := by
          have hle := dotProduct_sub_le_wassersteinVec hpu.nonneg hqu.nonneg hmass_u
            hf₀_pot.isLipOne
          have hdiff0 : |(p u - q u) ⬝ᵥ f₀ - (p t - q t) ⬝ᵥ f₀| < (W t - M_K) / 3 :=
            h_diff f₀ hf₀_pot
          have h0 := (abs_lt.mp hdiff0).1
          rw [hf₀_val] at h0
          linarith
        have hf_not_mem : f ∉ K := by
          intro hf_K
          have hle_MK : (p t - q t) ⬝ᵥ f ≤ M_K := isMaxOn_iff.mp hg_max f hf_K
          have hdiffu : |(p u - q u) ⬝ᵥ f - (p t - q t) ⬝ᵥ f| < (W t - M_K) / 3 :=
            h_diff f hf_pot
          have hu_hi := (abs_lt.mp hdiffu).2
          rw [hf_val] at hu_hi
          linarith
        by_contra! hge
        exact hf_not_mem ⟨hf_pot, hge⟩
      · refine Filter.Eventually.of_forall fun u f hf _ ↦ ?_
        by_contra! hge
        exact hK ⟨f, hf, hge⟩
    filter_upwards [self_mem_nhdsWithin, hslope_unif, h_avoid_K] with u hu_gt h_unif h_avoid
    have hpu : IsProbDist (p u) := hp u hu_gt.le
    have hqu : IsProbDist (q u) := hq u hu_gt.le
    have hmass_u : ∑ s, p u s = ∑ s, q u s := hpu.sum_eq_one.trans hqu.sum_eq_one.symm
    obtain ⟨f_u, hf_u_pot, hf_u_val⟩ :=
      exists_isBoundedLipPot_wassersteinVec_eq hpu.nonneg hqu.nonneg hmass_u
    have hf_u_deriv : (pt' - qt') ⬝ᵥ f_u < D + ε / 2 := h_avoid f_u hf_u_pot hf_u_val
    have hle_Wt : (p t - q t) ⬝ᵥ f_u ≤ W t :=
      dotProduct_sub_le_wassersteinVec hpt.nonneg hqt.nonneg hmass_t hf_u_pot.isLipOne
    have hinv_nn : 0 ≤ (u - t)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hu_gt).le
    have hslope_le :
        slope W t u ≤ (u - t)⁻¹ * ((p u - q u) ⬝ᵥ f_u - (p t - q t) ⬝ᵥ f_u) := by
      rw [slope_def_module, smul_eq_mul, show W u = (p u - q u) ⬝ᵥ f_u from hf_u_val.symm]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hle_Wt _) hinv_nn
    have herr := (abs_lt.mp (h_unif f_u hf_u_pot)).2
    linarith
  filter_upwards [h_lower, h_upper] with u hlo hhi
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Danskin right-derivative theorem for `wassersteinVec` on `[t, ∞)` at an arbitrary basepoint
`t : ℝ`, assuming `p u` and `q u` are probability distributions for `u ≥ t` and have right
derivatives `pt'` and `qt'` at `t`. -/
theorem hasDerivWithinAt_Ici_wassersteinVec_of_isProbDist {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : ℝ → S → ℝ} {pt' qt' : S → ℝ} {t : ℝ}
    (hp : ∀ u ∈ Set.Ici t, IsProbDist (p u)) (hq : ∀ u ∈ Set.Ici t, IsProbDist (q u))
    (hdp : HasDerivWithinAt p pt' (Set.Ici t) t) (hdq : HasDerivWithinAt q qt' (Set.Ici t) t) :
    HasDerivWithinAt (fun u ↦ wassersteinVec (p u) (q u))
      (optimalPotentialsDerivSup (p t) (q t) pt' qt') (Set.Ici t) t :=
  (hasDerivWithinAt_wassersteinVec_of_isProbDist hp hq hdp.Ioi_of_Ici hdq.Ioi_of_Ici).Ici_of_Ioi

/-- Danskin right-derivative theorem for `wassersteinVec` on `(t, ∞)` at `t ≥ 0` when `p u` and
`q u` are probability distributions for all `u ≥ 0`. -/
theorem hasDerivWithinAt_wassersteinVec_at {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : ℝ → S → ℝ} {pt' qt' : S → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hp : ∀ u ≥ 0, IsProbDist (p u)) (hq : ∀ u ≥ 0, IsProbDist (q u))
    (hdp : HasDerivWithinAt p pt' (Set.Ioi t) t) (hdq : HasDerivWithinAt q qt' (Set.Ioi t) t) :
    HasDerivWithinAt (fun u ↦ wassersteinVec (p u) (q u))
      (optimalPotentialsDerivSup (p t) (q t) pt' qt') (Set.Ioi t) t :=
  hasDerivWithinAt_wassersteinVec_of_isProbDist
    (fun u hu ↦ hp u (ht.trans hu)) (fun u hu ↦ hq u (ht.trans hu)) hdp hdq

/-- Danskin right-derivative theorem for `wassersteinVec` on `[t, ∞)` at `t ≥ 0` when `p u` and
`q u` are probability distributions for all `u ≥ 0`. -/
theorem hasDerivWithinAt_Ici_wassersteinVec_at {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : ℝ → S → ℝ} {pt' qt' : S → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hp : ∀ u ≥ 0, IsProbDist (p u)) (hq : ∀ u ≥ 0, IsProbDist (q u))
    (hdp : HasDerivWithinAt p pt' (Set.Ici t) t) (hdq : HasDerivWithinAt q qt' (Set.Ici t) t) :
    HasDerivWithinAt (fun u ↦ wassersteinVec (p u) (q u))
      (optimalPotentialsDerivSup (p t) (q t) pt' qt') (Set.Ici t) t :=
  hasDerivWithinAt_Ici_wassersteinVec_of_isProbDist
    (fun u hu ↦ hp u (ht.trans hu)) (fun u hu ↦ hq u (ht.trans hu)) hdp hdq

/-- Danskin right-derivative theorem at `u = 0⁺` on `(0, ∞)` for `wassersteinVec`. -/
theorem hasDerivWithinAt_wassersteinVec {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : ℝ → S → ℝ} {pt' qt' : S → ℝ}
    (hp : ∀ u ≥ 0, IsProbDist (p u)) (hq : ∀ u ≥ 0, IsProbDist (q u))
    (hdp : HasDerivWithinAt p pt' (Set.Ioi 0) 0) (hdq : HasDerivWithinAt q qt' (Set.Ioi 0) 0) :
    HasDerivWithinAt (fun u ↦ wassersteinVec (p u) (q u))
      (optimalPotentialsDerivSup (p 0) (q 0) pt' qt') (Set.Ioi 0) 0 :=
  hasDerivWithinAt_wassersteinVec_of_isProbDist hp hq hdp hdq

/-- Danskin right-derivative theorem at `u = 0⁺` on `[0, ∞)` for `wassersteinVec`. -/
theorem hasDerivWithinAt_Ici_wassersteinVec {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : ℝ → S → ℝ} {pt' qt' : S → ℝ}
    (hp : ∀ u ≥ 0, IsProbDist (p u)) (hq : ∀ u ≥ 0, IsProbDist (q u))
    (hdp : HasDerivWithinAt p pt' (Set.Ici 0) 0) (hdq : HasDerivWithinAt q qt' (Set.Ici 0) 0) :
    HasDerivWithinAt (fun u ↦ wassersteinVec (p u) (q u))
      (optimalPotentialsDerivSup (p 0) (q 0) pt' qt') (Set.Ici 0) 0 :=
  hasDerivWithinAt_Ici_wassersteinVec_of_isProbDist hp hq hdp hdq

/-- Value of `derivWithin` for `u ↦ wassersteinVec (p u) (q u)` on `(t, ∞)` at `t ≥ 0`. -/
theorem derivWithin_wassersteinVec_at {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    {p q : ℝ → S → ℝ} {pt' qt' : S → ℝ} {t : ℝ} (ht : 0 ≤ t) (hp : ∀ u ≥ 0, IsProbDist (p u))
    (hq : ∀ u ≥ 0, IsProbDist (q u)) (hdp : HasDerivWithinAt p pt' (Set.Ioi t) t)
    (hdq : HasDerivWithinAt q qt' (Set.Ioi t) t) :
    derivWithin (fun u ↦ wassersteinVec (p u) (q u)) (Set.Ioi t) t =
      optimalPotentialsDerivSup (p t) (q t) pt' qt' :=
  (hasDerivWithinAt_wassersteinVec_at ht hp hq hdp hdq).derivWithin (uniqueDiffWithinAt_Ioi t)

/-- Value of `derivWithin` for `u ↦ wassersteinVec (p u) (q u)` on `[t, ∞)` at `t ≥ 0`. -/
theorem derivWithin_Ici_wassersteinVec_at {S : Type*} [Fintype S] [Nonempty S]
    [PseudoMetricSpace S] {p q : ℝ → S → ℝ} {pt' qt' : S → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ u ≥ 0, IsProbDist (p u)) (hq : ∀ u ≥ 0, IsProbDist (q u))
    (hdp : HasDerivWithinAt p pt' (Set.Ici t) t) (hdq : HasDerivWithinAt q qt' (Set.Ici t) t) :
    derivWithin (fun u ↦ wassersteinVec (p u) (q u)) (Set.Ici t) t =
      optimalPotentialsDerivSup (p t) (q t) pt' qt' :=
  (hasDerivWithinAt_Ici_wassersteinVec_at ht hp hq hdp hdq).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Value of `derivWithin` for `u ↦ wassersteinVec (p u) (q u)` on `(0, ∞)` at `0`. -/
theorem derivWithin_wassersteinVec {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    {p q : ℝ → S → ℝ} {pt' qt' : S → ℝ} (hp : ∀ u ≥ 0, IsProbDist (p u))
    (hq : ∀ u ≥ 0, IsProbDist (q u)) (hdp : HasDerivWithinAt p pt' (Set.Ioi 0) 0)
    (hdq : HasDerivWithinAt q qt' (Set.Ioi 0) 0) :
    derivWithin (fun u ↦ wassersteinVec (p u) (q u)) (Set.Ioi 0) 0 =
      optimalPotentialsDerivSup (p 0) (q 0) pt' qt' :=
  (hasDerivWithinAt_wassersteinVec hp hq hdp hdq).derivWithin (uniqueDiffWithinAt_Ioi 0)

/-- Value of `derivWithin` for `u ↦ wassersteinVec (p u) (q u)` on `[0, ∞)` at `0`. -/
theorem derivWithin_Ici_wassersteinVec {S : Type*} [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    {p q : ℝ → S → ℝ} {pt' qt' : S → ℝ} (hp : ∀ u ≥ 0, IsProbDist (p u))
    (hq : ∀ u ≥ 0, IsProbDist (q u)) (hdp : HasDerivWithinAt p pt' (Set.Ici 0) 0)
    (hdq : HasDerivWithinAt q qt' (Set.Ici 0) 0) :
    derivWithin (fun u ↦ wassersteinVec (p u) (q u)) (Set.Ici 0) 0 =
      optimalPotentialsDerivSup (p 0) (q 0) pt' qt' :=
  (hasDerivWithinAt_Ici_wassersteinVec hp hq hdp hdq).derivWithin (uniqueDiffWithinAt_Ici 0)

end DanskinDerivative

end Papers.arxiv_2512_16634
