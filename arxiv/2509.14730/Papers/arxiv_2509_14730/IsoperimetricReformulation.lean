module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Shimane, Purnanand Elango, Avishai
   Weiss, "Multi-Vehicle Guidance for Formation Flight on Libration Point Orbits",
   arXiv:2509.14730, https://arxiv.org/abs/2509.14730v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14730.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Isoperimetric Reformulation of Continuous-Time Inter-Spacecraft Separation Constraints

This module formalizes Section 4.2 of Shimane, Elango, and Weiss, recasting continuous-time
inter-spacecraft minimum and maximum range constraints into finite-dimensional isoperimetric
equality and LICQ-relaxed inequality constraints via augmented slack states, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2509_14730.IsoperimetricReformulation.posPartPow`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.posPartPow_eq_zero_iff`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.posPartPow_mono`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.continuous_posPartPow`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.hasDerivAt_posPartPow`: positive-part
  power penalty $|\cdot|_+^\alpha$, monotonicity, continuity for $\alpha > 0$, and global $C^1$
  differentiability on $\mathbb{R}$ for $\alpha > 1$.
- `Papers.arxiv_2509_14730.IsoperimetricReformulation.isoperimetric_iff_forall_le_zero`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.isoperimetric_iff_forall_le_zero_grid`:
  fundamental equivalence between continuous-time path constraint satisfaction $\varphi(t) \le 0$
  and vanishing isoperimetric violation integral $\int |\varphi(t)|_+^\alpha\,\mathrm{d}t = 0$ on
  single intervals and multi-node shooting grids.
- `Papers.arxiv_2509_14730.IsoperimetricReformulation.minSepIntegrand`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.maxSepIntegrand`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.minSepIntegrand_le_zero_iff`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.maxSepIntegrand_le_zero_iff`: minimum and
  maximum inter-spacecraft separation violation functions for tightened range bounds.
- `Papers.arxiv_2509_14730.IsoperimetricReformulation.UnorderedPair`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.card_unorderedPair`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.unorderedPairEquiv`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.AugmentedState`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.augmentedState_dim_ne_single_slack_dim`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.augmentedState_dim_two_vehicles`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.augmentedHfemField`: canonical indexing
  of $q = \binom{M}{2}$ unordered spacecraft pairs, augmented state $\boldsymbol{X}^g \in
  \mathbb{R}^{6M + 2q}$, dimension-mismatch disproof against single-slack $6M + q$ displays, and
  augmented HFEM vector field $\boldsymbol{F}^g(\boldsymbol{X}^g, t)$.
- `IsoperimetricReformulation.slack_sub_eq_integral`,
  `IsoperimetricReformulation.slack_periodic_iff_continuous_sep`,
  `IsoperimetricReformulation.slack_periodic_iff_continuous_minSep`,
  `IsoperimetricReformulation.slack_periodic_iff_continuous_maxSep`,
  `IsoperimetricReformulation.licq_relaxation_integral_bound`,
  `IsoperimetricReformulation.augmentedHfem_minSepSlack_periodic_iff`,
  `IsoperimetricReformulation.augmentedHfem_maxSepSlack_periodic_iff`,
  `IsoperimetricReformulation.augmentedHfem_grid_periodic_iff_continuous_sep`,
  `IsoperimetricReformulation.augmentedHfem_grid_periodic_iff_continuous_sep_single`,
  `IsoperimetricReformulation.exists_augmentedHfem_grid_periodic_witness`:
  Fundamental Theorem of Calculus equivalences for single-interval and multi-node shooting-grid
  periodic slack boundary conditions, LICQ relaxation integral bounds, and an unconditional
  two-vehicle six-node circular Kepler formation witness.
- `Papers.arxiv_2509_14730.IsoperimetricReformulation.pairSeparationGradCLM`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.hasFDerivAt_pairDist`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.minSepGradCLM`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.maxSepGradCLM`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.augmentedJacobianCLM`,
  `Papers.arxiv_2509_14730.IsoperimetricReformulation.hasFDerivAt_augmentedHfemField`: exact
  block-triangular Fréchet derivative $\partial \boldsymbol{F}^g / \partial \boldsymbol{X}^g$
  of the augmented HFEM dynamics for $\alpha > 1$.

## Source correspondence

- `main.tex`, Section 4.2
  (`\label{eq:ct_constraints_isoperimetric_equivalence}`, lines 524–535): `posPartPow`,
  `posPartPow_nonneg`, `posPartPow_eq_zero_iff`, `posPartPow_mono`, `continuous_posPartPow`,
  `hasDerivAt_posPartPow`, `isoperimetric_iff_forall_le_zero`,
  `isoperimetric_iff_forall_le_zero_grid`.
- `main.tex`, Section 4.2 (`\label{eq:pc_MVGP_integral}`, lines 536–595):
  `minSepIntegrand`, `maxSepIntegrand`, `UnorderedPair`, `card_unorderedPair`,
  `unorderedPairEquiv`, `AugmentedState`, `augmentedState_dim_ne_single_slack_dim`,
  `augmentedState_dim_two_vehicles`, `augmentedHfemField`.
- `main.tex`, Section 4.2 (`\label{eq:Jacobian}` augmented,
  lines 596–675): `pairSeparationGradCLM`, `hasFDerivAt_pairDist`, `minSepGradCLM`,
  `maxSepGradCLM`, `augmentedJacobianCLM`, `hasFDerivAt_augmentedHfemField`.
- `main.tex`, Section 4.2 (`\label{eq:MVGP_ct}`, lines 677–738): `slack_sub_eq_integral`,
  `slack_periodic_iff_continuous_sep`, `slack_periodic_iff_continuous_minSep`,
  `slack_periodic_iff_continuous_maxSep`, `licq_relaxation_integral_bound`,
  `augmentedHfem_minSepSlack_periodic_iff`, `augmentedHfem_maxSepSlack_periodic_iff`,
  `augmentedHfem_grid_periodic_iff_continuous_sep`,
  `augmentedHfem_grid_periodic_iff_continuous_sep_single`,
  `exists_augmentedHfem_grid_periodic_witness`.

## Formalization Notes

- **Augmented state and zero-block dimensions (`main.tex`, lines 618–631, 690, 745, 751, 769,
  784, 808, `arXiv:2509.14730v1`)**: Line 554 defines $q = \binom{M}{2}$ unordered spacecraft pairs
  per path constraint and line 555 defines $\boldsymbol{X}^g(t) \in \mathbb{R}^{6M + 2q}$ ($q$
  minimum-separation slacks and $q$ maximum-separation slacks), whereas subsequent block displays
  write $\boldsymbol{0}_{6M \times q}$, $\boldsymbol{0}_{q \times q}$, $\boldsymbol{0}_{1 \times
  q}$, and $\boldsymbol{0}_{q \times 3M}$ (lines 618–631, 690) and state dimension $6M + q$
  (lines 745, 751, 769, 784, 808). Formalized with $2q$ slacks in `AugmentedState` and
  `augmentedJacobianCLM`, with disproof theorems `augmentedState_dim_ne_single_slack_dim`
  ($6M + 2\binom{M}{2} \neq 6M + \binom{M}{2}$ for $M \ge 2$) and `augmentedState_dim_two_vehicles`
  ($14 \neq 13$ for $M = 2$).
- **Vehicle Jacobian row-block upper index (`main.tex`, lines 643, 653, `arXiv:2509.14730v1`)**:
  Writes $[G_{0|j} \;\cdots\; G_M]$ and $[-G_{0|j} \;\cdots\; -G_M]$ for $\partial
  |g^{(i,j)}_{\Delta r}|_+^\alpha / \partial \boldsymbol{X}$, whereas the $M$ vehicles are indexed
  $0, \ldots, M - 1$ (line 257) at continuous time $t$. Formalized over `Fin M` in
  `pairSeparationGradCLM`, `minSepGradCLM`, and `maxSepGradCLM`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2509_14730

namespace IsoperimetricReformulation

open Dynamics

/-! ### Positive-Part Power Penalty Function and Global $C^1$ Smoothness -/

/-- Positive-part power function $|s|_+^\alpha = (\max(s, 0))^\alpha$ used to convert
continuous-time inequality path constraints into smooth integral constraints. -/
@[expose] def posPartPow (α s : ℝ) : ℝ :=
  (max s 0) ^ α

/-- Explicit definition of `posPartPow`. -/
theorem posPartPow_def (α s : ℝ) :
    posPartPow α s = (max s 0) ^ α := rfl

/-- For nonpositive argument $s \le 0$ and exponent $\alpha > 0$, $|s|_+^\alpha = 0$. -/
@[simp, grind =]
theorem posPartPow_of_nonpos {α s : ℝ} (hs : s ≤ 0) (hα : 0 < α) :
    posPartPow α s = 0 := by
  rw [posPartPow_def, max_eq_right hs, Real.zero_rpow hα.ne']

/-- At the origin $s = 0$, $|0|_+^\alpha = 0$ for every $\alpha > 0$. -/
theorem posPartPow_zero {α : ℝ} (hα : 0 < α) :
    posPartPow α 0 = 0 :=
  posPartPow_of_nonpos le_rfl hα

/-- For nonnegative argument $s \ge 0$, $|s|_+^\alpha = s^\alpha$. -/
theorem posPartPow_of_nonneg {α s : ℝ} (hs : 0 ≤ s) :
    posPartPow α s = s ^ α := by
  rw [posPartPow_def, max_eq_left hs]

/-- Nonnegativity of $|s|_+^\alpha$ for all $\alpha, s \in \mathbb{R}$. -/
theorem posPartPow_nonneg (α s : ℝ) :
    0 ≤ posPartPow α s :=
  Real.rpow_nonneg (le_max_right s 0) α

/-- Strict positivity of $|s|_+^\alpha$ whenever $s > 0$. -/
theorem posPartPow_pos_of_pos {α s : ℝ} (hs : 0 < s) :
    0 < posPartPow α s := by
  rw [posPartPow_of_nonneg hs.le]
  exact Real.rpow_pos_of_pos hs α

/-- For $\alpha > 0$, $|s|_+^\alpha = 0$ if and only if $s \le 0$. -/
@[simp, grind =]
theorem posPartPow_eq_zero_iff {α s : ℝ} (hα : 0 < α) :
    posPartPow α s = 0 ↔ s ≤ 0 := by
  refine ⟨fun h0 ↦ ?_, fun hs ↦ posPartPow_of_nonpos hs hα⟩
  by_contra hnot
  push Not at hnot
  exact (posPartPow_pos_of_pos hnot).ne' h0

/-- For $\alpha > 0$, $|s|_+^\alpha > 0$ if and only if $s > 0$. -/
theorem posPartPow_pos_iff {α s : ℝ} (hα : 0 < α) :
    0 < posPartPow α s ↔ 0 < s := by
  refine ⟨fun hpos ↦ ?_, posPartPow_pos_of_pos⟩
  by_contra hnot
  push Not at hnot
  rw [posPartPow_of_nonpos hnot hα] at hpos
  exact lt_irrefl 0 hpos

/-- Monotonicity of $s \mapsto |s|_+^\alpha$ on $\mathbb{R}$ for every exponent $\alpha \ge 0$. -/
theorem posPartPow_mono {α : ℝ} (hα : 0 ≤ α) :
    Monotone (posPartPow α) :=
  fun a _ hab ↦ Real.rpow_le_rpow (le_max_right a 0) (max_le_max_right 0 hab) hα

/-- Global continuity of $s \mapsto |s|_+^\alpha$ on $\mathbb{R}$ for every $\alpha > 0$. -/
theorem continuous_posPartPow {α : ℝ} (hα : 0 < α) :
    Continuous (posPartPow α) :=
  (Real.continuous_rpow_const hα.le).comp (continuous_id.max continuous_const)

/-- Everywhere differentiability of $s \mapsto |s|_+^\alpha$ on $\mathbb{R}$ for $\alpha > 1$,
with derivative $\alpha |s|_+^{\alpha - 1}$ including at the switching point $s = 0$. -/
theorem hasDerivAt_posPartPow {α : ℝ} (hα : 1 < α) (s : ℝ) :
    HasDerivAt (posPartPow α) (α * posPartPow (α - 1) s) s := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.2 hα
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have hev : posPartPow α =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs_neg] with x hx
      exact posPartPow_of_nonpos (le_of_lt hx) hα_pos
    have hderiv0 : α * posPartPow (α - 1) s = 0 := by
      rw [posPartPow_of_nonpos hs_neg.le hα1_pos, mul_zero]
    rw [hderiv0]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · have hderiv0 : α * posPartPow (α - 1) 0 = 0 := by
      rw [posPartPow_zero hα1_pos, mul_zero]
    rw [hderiv0, hasDerivAt_iff_tendsto_slope]
    have hleft : Tendsto (slope (posPartPow α) 0) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [slope_def_field, posPartPow_of_nonpos ht.le hα_pos, posPartPow_zero hα_pos, sub_zero,
        sub_zero, zero_div]
    have hright : Tendsto (slope (posPartPow α) 0) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Tendsto (fun t : ℝ ↦ t ^ (α - 1)) (𝓝[>] 0) (𝓝 (0 ^ (α - 1))) :=
        ((Real.continuous_rpow_const hα1_pos.le).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow hα1_pos.ne'] at hcont
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [slope_def_field, posPartPow_of_nonneg ht.le, posPartPow_zero hα_pos, sub_zero, sub_zero,
        Real.rpow_sub_one ht.ne']
    have hnhds : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
      rw [← Iio_union_Ioi, nhdsWithin_union]
    rw [hnhds]
    exact hleft.sup hright
  · have hev : posPartPow α =ᶠ[𝓝 s] fun x : ℝ ↦ x ^ α := by
      filter_upwards [Ioi_mem_nhds hs_pos] with x (hx : 0 < x)
      exact posPartPow_of_nonneg hx.le
    have hderiv_pos : α * posPartPow (α - 1) s = α * s ^ (α - 1) := by
      rw [posPartPow_of_nonneg hs_pos.le]
    rw [hderiv_pos]
    exact (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')).congr_of_eventuallyEq hev

/-! ### Fundamental Isoperimetric Equivalence Theorem -/

/-- Fundamental isoperimetric equivalence: on a nondegenerate compact interval $[t_a, t_b]$ with
$t_a < t_b$ and exponent $\alpha > 0$, a continuous path constraint $\varphi(t) \le 0$ holds
pointwise for all $t \in [t_a, t_b]$ if and only if $\int_{t_a}^{t_b} |\varphi(t)|_+^\alpha\,
\mathrm{d}t = 0$. -/
theorem isoperimetric_iff_forall_le_zero {φ : ℝ → ℝ} {tₐ t_b α : ℝ}
    (ht : tₐ < t_b) (hα : 0 < α) (hcont : ContinuousOn φ (Icc tₐ t_b)) :
    (∀ t ∈ Icc tₐ t_b, φ t ≤ 0) ↔ ∫ t in tₐ..t_b, posPartPow α (φ t) = 0 := by
  constructor
  · intro hφ
    have hzero : EqOn (fun t ↦ posPartPow α (φ t)) (fun _ ↦ (0 : ℝ)) (uIcc tₐ t_b) := by
      intro t ht_mem
      rw [uIcc_of_le ht.le] at ht_mem
      exact posPartPow_of_nonpos (hφ t ht_mem) hα
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  · intro hint
    set ψ : ℝ → ℝ := fun t ↦ posPartPow α (φ t)
    have hψ_cont : ContinuousOn ψ (Icc tₐ t_b) :=
      (continuous_posPartPow hα).comp_continuousOn hcont
    have hψ_int : IntervalIntegrable ψ volume tₐ t_b :=
      hψ_cont.intervalIntegrable_of_Icc ht.le
    have hψ_nonneg : 0 ≤ᵐ[volume.restrict (Ioc tₐ t_b ∪ Ioc t_b tₐ)] ψ :=
      Filter.Eventually.of_forall fun t ↦ posPartPow_nonneg α (φ t)
    have hae : ψ =ᵐ[volume.restrict (Ioc tₐ t_b ∪ Ioc t_b tₐ)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hψ_nonneg hψ_int).1 hint
    have hae_ioo : ψ =ᵐ[volume.restrict (Ioo tₐ t_b)] 0 :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioc_self.trans Set.subset_union_left) hae
    have hψ_ioo : EqOn ψ 0 (Ioo tₐ t_b) := by
      intro t ht_ioo
      by_contra hne
      have hpos : 0 < ψ t := lt_of_le_of_ne (posPartPow_nonneg α (φ t)) (Ne.symm hne)
      have hψ_open : IsOpen (Ioo tₐ t_b ∩ ψ ⁻¹' Ioi 0) :=
        (hψ_cont.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
      have hmeas_pos : 0 < volume.restrict (Ioo tₐ t_b) {x | 0 < ψ x} := by
        rw [Measure.restrict_apply' measurableSet_Ioo]
        have hinter : {x | 0 < ψ x} ∩ Ioo tₐ t_b = Ioo tₐ t_b ∩ ψ ⁻¹' Ioi 0 := by
          ext x; simp [and_comm]
        rw [hinter]
        exact IsOpen.measure_pos volume hψ_open ⟨t, ht_ioo, hpos⟩
      have hmeas_zero : volume.restrict (Ioo tₐ t_b) {x | 0 < ψ x} = 0 := by
        refine measure_mono_null (fun x (hx : 0 < ψ x) ↦ ?_) hae_ioo
        change ψ x ≠ 0
        exact hx.ne'
      exact hmeas_pos.ne' hmeas_zero
    have hψ_closed : IsClosed (Icc tₐ t_b ∩ ψ ⁻¹' {0}) :=
      hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hsub_closed : Ioo tₐ t_b ⊆ Icc tₐ t_b ∩ ψ ⁻¹' {0} :=
      fun t ht_ioo ↦ ⟨Ioo_subset_Icc_self ht_ioo, hψ_ioo ht_ioo⟩
    have hcl_sub : closure (Ioo tₐ t_b) ⊆ Icc tₐ t_b ∩ ψ ⁻¹' {0} :=
      hψ_closed.closure_subset_iff.2 hsub_closed
    rw [closure_Ioo ht.ne] at hcl_sub
    intro t ht_icc
    exact (posPartPow_eq_zero_iff hα).1 (hcl_sub ht_icc).2

private theorem exists_mem_Icc_grid {N : ℕ} (hN : 1 < N) {tNode : Fin N → ℝ}
    (ht : StrictMono tNode) {t : ℝ}
    (ht_mem : t ∈ Icc (tNode ⟨0, zero_lt_one.trans hN⟩)
      (tNode ⟨N - 1, Nat.sub_lt (zero_lt_one.trans hN) zero_lt_one⟩)) :
    ∃ k : Fin (N - 1),
      t ∈ Icc (tNode ⟨k.1, by omega⟩) (tNode ⟨k.1 + 1, by omega⟩) := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hN) with rfl | hm
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simpa using ht_mem
    · have hm_pos : 0 < m := zero_lt_one.trans hm
      by_cases hle : t ≤ tNode ⟨m - 1, by omega⟩
      · let tNode' : Fin m → ℝ := fun i ↦ tNode ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        have ht' : StrictMono tNode' := fun i j hij ↦ ht hij
        have ht_mem' : t ∈ Icc (tNode' ⟨0, hm_pos⟩) (tNode' ⟨m - 1, by omega⟩) :=
          ⟨ht_mem.1, hle⟩
        rcases ih hm ht' ht_mem' with ⟨k, hk⟩
        exact ⟨⟨k.1, by omega⟩, hk⟩
      · push Not at hle
        refine ⟨⟨m - 1, by omega⟩, le_of_lt hle, ?_⟩
        have htop := ht_mem.2
        convert htop using 2
        ext
        dsimp only
        omega

/-- Multi-interval partition theorem: across a strictly increasing control-node grid
$t_0 < t_1 < \cdots < t_{N-1}$ with $N \ge 2$, a continuous constraint $\varphi(t) \le 0$ holds on
the entire horizon $[t_0, t_{N-1}]$ if and only if its isoperimetric integral vanishes on every
subinterval $[t_k, t_{k+1}]$ for $k \in \{0, \ldots, N - 2\}$. -/
theorem isoperimetric_iff_forall_le_zero_grid {N : ℕ} (hN : 1 < N) {tNode : Fin N → ℝ}
    (ht : StrictMono tNode) {φ : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hcont : ContinuousOn φ
      (Icc (tNode ⟨0, zero_lt_one.trans hN⟩)
        (tNode ⟨N - 1, Nat.sub_lt (zero_lt_one.trans hN) zero_lt_one⟩))) :
    (∀ t ∈ Icc (tNode ⟨0, zero_lt_one.trans hN⟩)
        (tNode ⟨N - 1, Nat.sub_lt (zero_lt_one.trans hN) zero_lt_one⟩), φ t ≤ 0) ↔
      ∀ k : Fin (N - 1),
        ∫ t in tNode ⟨k.1, by omega⟩..tNode ⟨k.1 + 1, by omega⟩,
          posPartPow α (φ t) = 0 := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hsub_icc : ∀ k : Fin (N - 1),
      Icc (tNode ⟨k.1, by omega⟩) (tNode ⟨k.1 + 1, by omega⟩) ⊆
        Icc (tNode ⟨0, hN0⟩) (tNode ⟨N - 1, Nat.sub_lt hN0 zero_lt_one⟩) := by
    intro k
    refine Icc_subset_Icc (ht.monotone (Fin.mk_le_mk.2 (Nat.zero_le k.1))) (ht.monotone ?_)
    exact Fin.mk_le_mk.2 (by omega)
  constructor
  · intro hall k
    have htk : tNode ⟨k.1, by omega⟩ < tNode ⟨k.1 + 1, by omega⟩ :=
      ht (Fin.mk_lt_mk.2 (Nat.lt_succ_self k.1))
    exact (isoperimetric_iff_forall_le_zero htk hα (hcont.mono (hsub_icc k))).1
      fun t ht_mem ↦ hall t (hsub_icc k ht_mem)
  · intro hgrid t ht_mem
    rcases exists_mem_Icc_grid hN ht ht_mem with ⟨k, hk⟩
    have htk : tNode ⟨k.1, by omega⟩ < tNode ⟨k.1 + 1, by omega⟩ :=
      ht (Fin.mk_lt_mk.2 (Nat.lt_succ_self k.1))
    exact (isoperimetric_iff_forall_le_zero htk hα (hcont.mono (hsub_icc k))).2 (hgrid k) t hk

/-! ### MVGP Inter-Spacecraft Separation Violation Integrands -/

/-- Minimum inter-spacecraft separation violation integrand
$g^{(i,j)}_{\Delta r_{\min}}(\boldsymbol{X}, t) = r_{\min}(t) - \|\boldsymbol{r}_i -
\boldsymbol{r}_j\|_2$. -/
@[expose] def minSepIntegrand {M : ℕ} (rMin : ℝ → ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) : ℝ :=
  rMin t - ‖(X i).1 - (X j).1‖

/-- Explicit definition of `minSepIntegrand`. -/
theorem minSepIntegrand_def {M : ℕ} (rMin : ℝ → ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) :
    minSepIntegrand rMin i j X t = rMin t - ‖(X i).1 - (X j).1‖ := rfl

/-- Maximum inter-spacecraft separation violation integrand
$g^{(i,j)}_{\Delta r_{\max}}(\boldsymbol{X}, t) = -r_{\max}(t) + \|\boldsymbol{r}_i -
\boldsymbol{r}_j\|_2$. -/
@[expose] def maxSepIntegrand {M : ℕ} (rMax : ℝ → ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) : ℝ :=
  -rMax t + ‖(X i).1 - (X j).1‖

/-- Explicit definition of `maxSepIntegrand`. -/
theorem maxSepIntegrand_def {M : ℕ} (rMax : ℝ → ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) :
    maxSepIntegrand rMax i j X t = -rMax t + ‖(X i).1 - (X j).1‖ := rfl

/-- Nonpositivity of `minSepIntegrand` is equivalent to the lower range bound
$r_{\min}(t) \le \|\boldsymbol{r}_i - \boldsymbol{r}_j\|_2$. -/
@[simp, grind =]
theorem minSepIntegrand_le_zero_iff {M : ℕ} (rMin : ℝ → ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) :
    minSepIntegrand rMin i j X t ≤ 0 ↔ rMin t ≤ ‖(X i).1 - (X j).1‖ := by
  rw [minSepIntegrand_def, sub_nonpos]

/-- Nonpositivity of `maxSepIntegrand` is equivalent to the upper range bound
$\|\boldsymbol{r}_i - \boldsymbol{r}_j\|_2 \le r_{\max}(t)$. -/
@[simp, grind =]
theorem maxSepIntegrand_le_zero_iff {M : ℕ} (rMax : ℝ → ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) :
    maxSepIntegrand rMax i j X t ≤ 0 ↔ ‖(X i).1 - (X j).1‖ ≤ rMax t := by
  rw [maxSepIntegrand_def, neg_add_le_iff_le_add, add_zero]

/-- Symmetry of `minSepIntegrand` under swapping spacecraft indices `(i, j)`. -/
theorem minSepIntegrand_symm {M : ℕ} (rMin : ℝ → ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) :
    minSepIntegrand rMin i j X t = minSepIntegrand rMin j i X t := by
  simp only [minSepIntegrand_def, norm_sub_rev]

/-- Symmetry of `maxSepIntegrand` under swapping spacecraft indices `(i, j)`. -/
theorem maxSepIntegrand_symm {M : ℕ} (rMax : ℝ → ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) :
    maxSepIntegrand rMax i j X t = maxSepIntegrand rMax j i X t := by
  simp only [maxSepIntegrand_def, norm_sub_rev]

/-- Continuity of `minSepIntegrand` along a continuous multi-vehicle trajectory on a set `s`. -/
theorem continuousOn_minSepIntegrand {M : ℕ} {rMin : ℝ → ℝ} {X : ℝ → MultiVehicleState M}
    {s : Set ℝ} (hr : ContinuousOn rMin s) (hX : ContinuousOn X s) (i j : Fin M) :
    ContinuousOn (fun t ↦ minSepIntegrand rMin i j (X t) t) s := by
  have hri : ContinuousOn (fun t ↦ (X t i).1) s :=
    continuous_fst.comp_continuousOn ((continuous_apply i).comp_continuousOn hX)
  have hrj : ContinuousOn (fun t ↦ (X t j).1) s :=
    continuous_fst.comp_continuousOn ((continuous_apply j).comp_continuousOn hX)
  exact hr.sub (hri.sub hrj).norm

/-- Continuity of `maxSepIntegrand` along a continuous multi-vehicle trajectory on a set `s`. -/
theorem continuousOn_maxSepIntegrand {M : ℕ} {rMax : ℝ → ℝ} {X : ℝ → MultiVehicleState M}
    {s : Set ℝ} (hr : ContinuousOn rMax s) (hX : ContinuousOn X s) (i j : Fin M) :
    ContinuousOn (fun t ↦ maxSepIntegrand rMax i j (X t) t) s := by
  have hri : ContinuousOn (fun t ↦ (X t i).1) s :=
    continuous_fst.comp_continuousOn ((continuous_apply i).comp_continuousOn hX)
  have hrj : ContinuousOn (fun t ↦ (X t j).1) s :=
    continuous_fst.comp_continuousOn ((continuous_apply j).comp_continuousOn hX)
  exact hr.neg.add (hri.sub hrj).norm

/-! ### Unordered Spacecraft Pairs, Augmented State Space, and Augmented HFEM Dynamics -/

/-- Canonical subtype of ordered-index unordered spacecraft pairs $(i, j)$ with $i < j$. -/
abbrev UnorderedPair (M : ℕ) : Type :=
  {p : Fin M × Fin M // p.1 < p.2}

/-- Cardinality of `UnorderedPair M` equals the binomial coefficient $q = \binom{M}{2}$. -/
theorem card_unorderedPair (M : ℕ) :
    Fintype.card (UnorderedPair M) = Nat.choose M 2 := by
  rw [Fintype.card_subtype]
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit :
        (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2).card =
          (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).card + m := by
      let emb : Fin m × Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
        ⟨fun p ↦ (p.1.castSucc, p.2.castSucc), fun a b hab ↦ by
          rcases Prod.mk.inj hab with ⟨h1, h2⟩
          exact Prod.ext (Fin.castSucc_inj.1 h1) (Fin.castSucc_inj.1 h2)⟩
      let topEmb : Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
        ⟨fun i ↦ (i.castSucc, Fin.last m), fun a b hab ↦
          Fin.castSucc_inj.1 (Prod.mk.inj hab).1⟩
      have hunion :
          (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2) =
            (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).map emb ∪
              Finset.univ.map topEmb := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Prod.exists, emb, topEmb]
        constructor
        · intro hab
          revert hab
          refine Fin.lastCases ?_ (fun b' ↦ ?_) b
          · intro hab
            right
            revert hab
            refine Fin.lastCases ?_ (fun a' _ ↦ ⟨a', rfl⟩) a
            intro hlt
            exact (lt_irrefl _ hlt).elim
          · intro hab
            left
            have ha_lt : a.1 < m := by omega
            refine ⟨⟨a.1, ha_lt⟩, b', ?_, ?_⟩
            · exact Fin.mk_lt_mk.2 hab
            · ext <;> rfl
        · rintro (⟨a', b', hab', hprod⟩ | ⟨a', hprod⟩)
          · rcases Prod.mk.inj hprod with ⟨rfl, rfl⟩
            exact hab'
          · rcases Prod.mk.inj hprod with ⟨rfl, rfl⟩
            exact Fin.castSucc_lt_last a'
      have hdisj : Disjoint
          ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).map emb)
          (Finset.univ.map topEmb) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.1 hx1 with ⟨⟨a', b'⟩, _, rfl⟩
        rcases Finset.mem_map.1 hx2 with ⟨a'', _, hprod⟩
        have hb := (Prod.mk.inj hprod).2
        exact Fin.castSucc_ne_last b' hb.symm
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
    rw [hsplit, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    ac_rfl

/-- Canonical bijection indexing the $q = \binom{M}{2}$ unordered spacecraft pairs $(i, j)$ with
$i < j$ by `Fin (Nat.choose M 2)`. -/
def unorderedPairEquiv (M : ℕ) :
    {p : Fin M × Fin M // p.1 < p.2} ≃ Fin (Nat.choose M 2) :=
  Fintype.equivFinOfCardEq (card_unorderedPair M)

/-- Augmented state space $\boldsymbol{X}^g = (\boldsymbol{X}, \boldsymbol{y}_{\Delta r_{\min}},
\boldsymbol{y}_{\Delta r_{\max}}) \in \mathbb{R}^{6M + 2q}$ adjoining $q = \binom{M}{2}$ minimum-
and maximum-separation isoperimetric slack variables to the $M$-vehicle state. -/
abbrev AugmentedState (M : ℕ) : Type :=
  MultiVehicleState M × (Fin (Nat.choose M 2) → ℝ) × (Fin (Nat.choose M 2) → ℝ)

/-- Errata #2 disproof: whenever $M \ge 2$ spacecraft are present, there are $q = \binom{M}{2}
\ge 1$ unordered pairs and $2q$ separation slacks ($q$ minimum-separation and $q$ maximum-separation
slacks), so the true augmented state dimension $6M + 2q$ strictly exceeds the single-slack dimension
$6M + q$ written in block-matrix displays (`main.tex`, lines 618–631, 690, 745, 751, 769, 784,
808, `arXiv:2509.14730v1`). -/
theorem augmentedState_dim_ne_single_slack_dim {M : ℕ} (hM : 2 ≤ M) :
    6 * M + 2 * Nat.choose M 2 ≠ 6 * M + Nat.choose M 2 := by
  have hq : 0 < Nat.choose M 2 := Nat.choose_pos hM
  omega

/-- Concrete two-vehicle evaluation ($M = 2$, $q = \binom{2}{2} = 1$) of the augmented-state
dimension mismatch: $6M + 2q = 14$ whereas $6M + q = 13$. -/
theorem augmentedState_dim_two_vehicles :
    6 * 2 + 2 * Nat.choose 2 2 = 14 ∧ 6 * 2 + Nat.choose 2 2 = 13 := by
  decide

/-- Minimum-separation slack component $y^{(i,j)}_{\Delta r_{\min}}$ at unordered pair $i < j$. -/
@[expose] def minSepSlackAt {M : ℕ} (Xg : AugmentedState M) {i j : Fin M} (hij : i < j) : ℝ :=
  Xg.2.1 (unorderedPairEquiv M ⟨(i, j), hij⟩)

/-- Explicit definition of `minSepSlackAt`. -/
theorem minSepSlackAt_def {M : ℕ} (Xg : AugmentedState M) {i j : Fin M} (hij : i < j) :
    minSepSlackAt Xg hij = Xg.2.1 (unorderedPairEquiv M ⟨(i, j), hij⟩) := rfl

/-- Maximum-separation slack component $y^{(i,j)}_{\Delta r_{\max}}$ at unordered pair $i < j$. -/
@[expose] def maxSepSlackAt {M : ℕ} (Xg : AugmentedState M) {i j : Fin M} (hij : i < j) : ℝ :=
  Xg.2.2 (unorderedPairEquiv M ⟨(i, j), hij⟩)

/-- Explicit definition of `maxSepSlackAt`. -/
theorem maxSepSlackAt_def {M : ℕ} (Xg : AugmentedState M) {i j : Fin M} (hij : i < j) :
    maxSepSlackAt Xg hij = Xg.2.2 (unorderedPairEquiv M ⟨(i, j), hij⟩) := rfl

/-- Augmented HFEM dynamics $\boldsymbol{F}^g(\boldsymbol{X}^g, t) =
(\boldsymbol{F}(\boldsymbol{X}, t), \boldsymbol{G}_{\Delta r_{\min}}(\boldsymbol{X}, t),
\boldsymbol{G}_{\Delta r_{\max}}(\boldsymbol{X}, t))$ coupling the $M$-vehicle natural HFEM
dynamics with the positive-part power rates $|g^{(i,j)}_{\Delta r_{\min}}|_+^\alpha$ and
$|g^{(i,j)}_{\Delta r_{\max}}|_+^\alpha$. -/
@[expose] def augmentedHfemField {ι : Type*} [Fintype ι] {M : ℕ}
    (P : Fin M → HfemParams ι) (rMin rMax : ℝ → ℝ) (α : ℝ)
    (Xg : AugmentedState M) (t : ℝ) : AugmentedState M :=
  (multiHfemField P Xg.1 t,
    fun q ↦
      let p := (unorderedPairEquiv M).symm q
      posPartPow α (minSepIntegrand rMin p.1.1 p.1.2 Xg.1 t),
    fun q ↦
      let p := (unorderedPairEquiv M).symm q
      posPartPow α (maxSepIntegrand rMax p.1.1 p.1.2 Xg.1 t))

/-- Explicit definition of `augmentedHfemField`. -/
theorem augmentedHfemField_def {ι : Type*} [Fintype ι] {M : ℕ}
    (P : Fin M → HfemParams ι) (rMin rMax : ℝ → ℝ) (α : ℝ)
    (Xg : AugmentedState M) (t : ℝ) :
    augmentedHfemField P rMin rMax α Xg t =
      (multiHfemField P Xg.1 t,
        fun q ↦
          let p := (unorderedPairEquiv M).symm q
          posPartPow α (minSepIntegrand rMin p.1.1 p.1.2 Xg.1 t),
        fun q ↦
          let p := (unorderedPairEquiv M).symm q
          posPartPow α (maxSepIntegrand rMax p.1.1 p.1.2 Xg.1 t)) := rfl

/-- Multi-vehicle state dynamics component of `augmentedHfemField`. -/
@[simp, grind =]
theorem augmentedHfemField_fst {ι : Type*} [Fintype ι] {M : ℕ}
    (P : Fin M → HfemParams ι) (rMin rMax : ℝ → ℝ) (α : ℝ)
    (Xg : AugmentedState M) (t : ℝ) :
    (augmentedHfemField P rMin rMax α Xg t).1 = multiHfemField P Xg.1 t := rfl

/-- Minimum-separation slack derivative component of `augmentedHfemField` at pair $i < j$. -/
@[simp, grind =]
theorem augmentedHfemField_minSep_apply {ι : Type*} [Fintype ι] {M : ℕ}
    (P : Fin M → HfemParams ι) (rMin rMax : ℝ → ℝ) (α : ℝ)
    (Xg : AugmentedState M) (t : ℝ) {i j : Fin M} (hij : i < j) :
    (augmentedHfemField P rMin rMax α Xg t).2.1 (unorderedPairEquiv M ⟨(i, j), hij⟩) =
      posPartPow α (minSepIntegrand rMin i j Xg.1 t) := by
  simp [augmentedHfemField]

/-- Maximum-separation slack derivative component of `augmentedHfemField` at pair $i < j$. -/
@[simp, grind =]
theorem augmentedHfemField_maxSep_apply {ι : Type*} [Fintype ι] {M : ℕ}
    (P : Fin M → HfemParams ι) (rMin rMax : ℝ → ℝ) (α : ℝ)
    (Xg : AugmentedState M) (t : ℝ) {i j : Fin M} (hij : i < j) :
    (augmentedHfemField P rMin rMax α Xg t).2.2 (unorderedPairEquiv M ⟨(i, j), hij⟩) =
      posPartPow α (maxSepIntegrand rMax i j Xg.1 t) := by
  simp [augmentedHfemField]

/-! ### Slack FTC Equivalence and LICQ Relaxation Violation Bounds -/

/-- Fundamental Theorem of Calculus identity for a slack trajectory solving
$\dot{y}(t) = |g(t)|_+^\alpha$ on $[t_a, t_b]$: the net slack increment $y(t_b) - y(t_a)$ equals
the isoperimetric violation integral $\int_{t_a}^{t_b} |g(t)|_+^\alpha\,\mathrm{d}t$. -/
theorem slack_sub_eq_integral {y g : ℝ → ℝ} {tₐ t_b α : ℝ}
    (ht : tₐ ≤ t_b) (hα : 0 < α) (hcont : ContinuousOn g (Icc tₐ t_b))
    (hderiv : ∀ t ∈ Icc tₐ t_b, HasDerivAt y (posPartPow α (g t)) t) :
    y t_b - y tₐ = ∫ t in tₐ..t_b, posPartPow α (g t) := by
  have hint : IntervalIntegrable (fun t ↦ posPartPow α (g t)) volume tₐ t_b :=
    ((continuous_posPartPow hα).comp_continuousOn hcont).intervalIntegrable_of_Icc ht
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht_mem ↦ ?_) hint).symm
  rw [uIcc_of_le ht] at ht_mem
  exact hderiv t ht_mem

/-- Periodic slack boundary condition equivalence: for a trajectory solving
$\dot{y}(t) = |g(t)|_+^\alpha$ on $[t_a, t_b]$ ($t_a < t_b$, $\alpha > 0$), $y(t_b) = y(t_a)$
holds if and only if $g(t) \le 0$ for all $t \in [t_a, t_b]$. -/
theorem slack_periodic_iff_continuous_sep {y g : ℝ → ℝ} {tₐ t_b α : ℝ}
    (ht : tₐ < t_b) (hα : 0 < α) (hcont : ContinuousOn g (Icc tₐ t_b))
    (hderiv : ∀ t ∈ Icc tₐ t_b, HasDerivAt y (posPartPow α (g t)) t) :
    y t_b = y tₐ ↔ ∀ t ∈ Icc tₐ t_b, g t ≤ 0 := by
  rw [← sub_eq_zero, slack_sub_eq_integral ht.le hα hcont hderiv,
    ← isoperimetric_iff_forall_le_zero ht hα hcont]

/-- Minimum-separation slack boundary equivalence: when $y^{(i,j)}_{\Delta r_{\min}}$ solves the
augmented slack ODE on $[t_a, t_b]$, $y^{(i,j)}_{\Delta r_{\min}}(t_b) =
y^{(i,j)}_{\Delta r_{\min}}(t_a)$ holds if and only if $\|\boldsymbol{r}_i(t) -
\boldsymbol{r}_j(t)\|_2 \ge r_{\min}(t)$ for all $t \in [t_a, t_b]$. -/
theorem slack_periodic_iff_continuous_minSep {M : ℕ} {rMin : ℝ → ℝ}
    {X : ℝ → MultiVehicleState M} {yMin : ℝ → ℝ} {tₐ t_b α : ℝ}
    (ht : tₐ < t_b) (hα : 0 < α) (hr : ContinuousOn rMin (Icc tₐ t_b))
    (hX : ContinuousOn X (Icc tₐ t_b)) (i j : Fin M)
    (hderiv : ∀ t ∈ Icc tₐ t_b,
      HasDerivAt yMin (posPartPow α (minSepIntegrand rMin i j (X t) t)) t) :
    yMin t_b = yMin tₐ ↔ ∀ t ∈ Icc tₐ t_b, rMin t ≤ ‖(X t i).1 - (X t j).1‖ := by
  rw [slack_periodic_iff_continuous_sep ht hα (continuousOn_minSepIntegrand hr hX i j) hderiv]
  simp only [minSepIntegrand_le_zero_iff]

/-- Maximum-separation slack boundary equivalence: when $y^{(i,j)}_{\Delta r_{\max}}$ solves the
augmented slack ODE on $[t_a, t_b]$, $y^{(i,j)}_{\Delta r_{\max}}(t_b) =
y^{(i,j)}_{\Delta r_{\max}}(t_a)$ holds if and only if $\|\boldsymbol{r}_i(t) -
\boldsymbol{r}_j(t)\|_2 \le r_{\max}(t)$ for all $t \in [t_a, t_b]$. -/
theorem slack_periodic_iff_continuous_maxSep {M : ℕ} {rMax : ℝ → ℝ}
    {X : ℝ → MultiVehicleState M} {yMax : ℝ → ℝ} {tₐ t_b α : ℝ}
    (ht : tₐ < t_b) (hα : 0 < α) (hr : ContinuousOn rMax (Icc tₐ t_b))
    (hX : ContinuousOn X (Icc tₐ t_b)) (i j : Fin M)
    (hderiv : ∀ t ∈ Icc tₐ t_b,
      HasDerivAt yMax (posPartPow α (maxSepIntegrand rMax i j (X t) t)) t) :
    yMax t_b = yMax tₐ ↔ ∀ t ∈ Icc tₐ t_b, ‖(X t i).1 - (X t j).1‖ ≤ rMax t := by
  rw [slack_periodic_iff_continuous_sep ht hα (continuousOn_maxSepIntegrand hr hX i j) hderiv]
  simp only [maxSepIntegrand_le_zero_iff]

/-- LICQ relaxation integral violation bound: if a slack trajectory solving
$\dot{y}(t) = |g(t)|_+^\alpha$ satisfies $y(t_b) - y(t_a) \le \epsilon_{\mathrm{LICQ}}$, then
$0 \le \int_{t_a}^{t_b} |g(t)|_+^\alpha\,\mathrm{d}t \le \epsilon_{\mathrm{LICQ}}$. -/
theorem licq_relaxation_integral_bound {y g : ℝ → ℝ} {tₐ t_b α εLICQ : ℝ}
    (ht : tₐ ≤ t_b) (hα : 0 < α) (hcont : ContinuousOn g (Icc tₐ t_b))
    (hderiv : ∀ t ∈ Icc tₐ t_b, HasDerivAt y (posPartPow α (g t)) t)
    (hrel : y t_b - y tₐ ≤ εLICQ) :
    0 ≤ ∫ t in tₐ..t_b, posPartPow α (g t) ∧
      ∫ t in tₐ..t_b, posPartPow α (g t) ≤ εLICQ := by
  have hint_eq := slack_sub_eq_integral ht hα hcont hderiv
  refine ⟨?_, hint_eq ▸ hrel⟩
  exact intervalIntegral.integral_nonneg ht fun t _ ↦ posPartPow_nonneg α (g t)

/-- End-to-end augmented-dynamics minimum-separation equivalence: along any trajectory
$\boldsymbol{X}^g(t)$ solving $\dot{\boldsymbol{X}}^g = \boldsymbol{F}^g(\boldsymbol{X}^g, t)$
on $[t_a, t_b]$, the periodic slack boundary condition $y^{(i,j)}_{\Delta r_{\min}}(t_b) =
y^{(i,j)}_{\Delta r_{\min}}(t_a)$ is equivalent to continuous-time minimum separation
$\|\boldsymbol{r}_i(t) - \boldsymbol{r}_j(t)\|_2 \ge r_{\min}(t)$ across $[t_a, t_b]$. -/
theorem augmentedHfem_minSepSlack_periodic_iff {ι : Type*} [Fintype ι] {M : ℕ}
    {P : Fin M → HfemParams ι} {rMin rMax : ℝ → ℝ} {Xg : ℝ → AugmentedState M}
    {tₐ t_b α : ℝ} (ht : tₐ < t_b) (hα : 0 < α) (hr : ContinuousOn rMin (Icc tₐ t_b))
    (hderiv : ∀ t ∈ Icc tₐ t_b,
      HasDerivAt Xg (augmentedHfemField P rMin rMax α (Xg t) t) t)
    {i j : Fin M} (hij : i < j) :
    minSepSlackAt (Xg t_b) hij = minSepSlackAt (Xg tₐ) hij ↔
      ∀ t ∈ Icc tₐ t_b, rMin t ≤ ‖((Xg t).1 i).1 - ((Xg t).1 j).1‖ := by
  have hX_cont : ContinuousOn (fun t ↦ (Xg t).1) (Icc tₐ t_b) :=
    continuous_fst.comp_continuousOn
      fun t ht_mem ↦ (hderiv t ht_mem).continuousAt.continuousWithinAt
  have hy_deriv : ∀ t ∈ Icc tₐ t_b,
      HasDerivAt (fun s ↦ minSepSlackAt (Xg s) hij)
        (posPartPow α (minSepIntegrand rMin i j (Xg t).1 t)) t := by
    intro t ht_mem
    have hcomp := (hasFDerivAt_apply (𝕜 := ℝ) (unorderedPairEquiv M ⟨(i, j), hij⟩)
      (Xg t).2.1).comp_hasDerivAt t
      (hasFDerivAt_fst.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t (hderiv t ht_mem)))
    convert hcomp using 1
    · rfl
    · simp
  exact slack_periodic_iff_continuous_minSep ht hα hr hX_cont i j hy_deriv

/-- End-to-end augmented-dynamics maximum-separation equivalence: along any trajectory
$\boldsymbol{X}^g(t)$ solving $\dot{\boldsymbol{X}}^g = \boldsymbol{F}^g(\boldsymbol{X}^g, t)$
on $[t_a, t_b]$, the periodic slack boundary condition $y^{(i,j)}_{\Delta r_{\max}}(t_b) =
y^{(i,j)}_{\Delta r_{\max}}(t_a)$ is equivalent to continuous-time maximum separation
$\|\boldsymbol{r}_i(t) - \boldsymbol{r}_j(t)\|_2 \le r_{\max}(t)$ across $[t_a, t_b]$. -/
theorem augmentedHfem_maxSepSlack_periodic_iff {ι : Type*} [Fintype ι] {M : ℕ}
    {P : Fin M → HfemParams ι} {rMin rMax : ℝ → ℝ} {Xg : ℝ → AugmentedState M}
    {tₐ t_b α : ℝ} (ht : tₐ < t_b) (hα : 0 < α) (hr : ContinuousOn rMax (Icc tₐ t_b))
    (hderiv : ∀ t ∈ Icc tₐ t_b,
      HasDerivAt Xg (augmentedHfemField P rMin rMax α (Xg t) t) t)
    {i j : Fin M} (hij : i < j) :
    maxSepSlackAt (Xg t_b) hij = maxSepSlackAt (Xg tₐ) hij ↔
      ∀ t ∈ Icc tₐ t_b, ‖((Xg t).1 i).1 - ((Xg t).1 j).1‖ ≤ rMax t := by
  have hX_cont : ContinuousOn (fun t ↦ (Xg t).1) (Icc tₐ t_b) :=
    continuous_fst.comp_continuousOn
      fun t ht_mem ↦ (hderiv t ht_mem).continuousAt.continuousWithinAt
  have hy_deriv : ∀ t ∈ Icc tₐ t_b,
      HasDerivAt (fun s ↦ maxSepSlackAt (Xg s) hij)
        (posPartPow α (maxSepIntegrand rMax i j (Xg t).1 t)) t := by
    intro t ht_mem
    have hcomp := (hasFDerivAt_apply (𝕜 := ℝ) (unorderedPairEquiv M ⟨(i, j), hij⟩)
      (Xg t).2.2).comp_hasDerivAt t
      (hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t (hderiv t ht_mem)))
    convert hcomp using 1
    · rfl
    · simp
  exact slack_periodic_iff_continuous_maxSep ht hα hr hX_cont i j hy_deriv

/-- Multi-node `MVGP_ct` shooting-grid equivalence (Equations (28b), (28f), and (28g)): across a
strictly increasing control-node grid $t_0 < t_1 < \cdots < t_{N-1}$ ($N > 1$) and shooting arc
trajectories $\boldsymbol{X}^g_k$ solving $\dot{\boldsymbol{X}}^g_k =
\boldsymbol{F}^g(\boldsymbol{X}^g_k, t)$ on $[t_k, t_{k+1}]$, the periodic slack boundary
conditions $y^{(i,j)}_{\Delta r_{\min}}(t_{k+1}) = y^{(i,j)}_{\Delta r_{\min}}(t_k)$ and
$y^{(i,j)}_{\Delta r_{\max}}(t_{k+1}) = y^{(i,j)}_{\Delta r_{\max}}(t_k)$ for all $k \in
\mathrm{Fin}\,(N - 1)$ and $i < j$ hold if and only if $r_{\min}(t) \le \|\boldsymbol{r}_{k,i}(t) -
\boldsymbol{r}_{k,j}(t)\|_2 \le r_{\max}(t)$ on every shooting interval for all distinct pairs
$i \neq j$. -/
theorem augmentedHfem_grid_periodic_iff_continuous_sep
    {ι : Type*} [Fintype ι] {M N : ℕ} (hN : 1 < N) {tNode : Fin N → ℝ}
    (ht : StrictMono tNode) {P : Fin M → HfemParams ι} {rMin rMax : ℝ → ℝ}
    {Xg : Fin (N - 1) → ℝ → AugmentedState M} {α : ℝ} (hα : 0 < α)
    (hrMin : ContinuousOn rMin
      (Icc (tNode ⟨0, zero_lt_one.trans hN⟩)
        (tNode ⟨N - 1, Nat.sub_lt (zero_lt_one.trans hN) zero_lt_one⟩)))
    (hrMax : ContinuousOn rMax
      (Icc (tNode ⟨0, zero_lt_one.trans hN⟩)
        (tNode ⟨N - 1, Nat.sub_lt (zero_lt_one.trans hN) zero_lt_one⟩)))
    (hderiv : ∀ k : Fin (N - 1),
      ∀ t ∈ Icc (tNode ⟨k.1, by omega⟩) (tNode ⟨k.1 + 1, by omega⟩),
        HasDerivAt (Xg k) (augmentedHfemField P rMin rMax α (Xg k t) t) t) :
    (∀ k : Fin (N - 1), ∀ ⦃i j : Fin M⦄ (hij : i < j),
      minSepSlackAt (Xg k (tNode ⟨k.1 + 1, by omega⟩)) hij =
        minSepSlackAt (Xg k (tNode ⟨k.1, by omega⟩)) hij ∧
      maxSepSlackAt (Xg k (tNode ⟨k.1 + 1, by omega⟩)) hij =
        maxSepSlackAt (Xg k (tNode ⟨k.1, by omega⟩)) hij) ↔
    (∀ k : Fin (N - 1), ∀ ⦃i j : Fin M⦄, i ≠ j →
      ∀ t ∈ Icc (tNode ⟨k.1, by omega⟩) (tNode ⟨k.1 + 1, by omega⟩),
        rMin t ≤ ‖((Xg k t).1 i).1 - ((Xg k t).1 j).1‖ ∧
        ‖((Xg k t).1 i).1 - ((Xg k t).1 j).1‖ ≤ rMax t) := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hsub_icc : ∀ k : Fin (N - 1),
      Icc (tNode ⟨k.1, by omega⟩) (tNode ⟨k.1 + 1, by omega⟩) ⊆
        Icc (tNode ⟨0, hN0⟩) (tNode ⟨N - 1, Nat.sub_lt hN0 zero_lt_one⟩) := by
    intro k
    exact Icc_subset_Icc (ht.monotone (Fin.mk_le_mk.2 (Nat.zero_le k.1)))
      (ht.monotone (Fin.mk_le_mk.2 (by omega)))
  constructor
  · intro hper k i j hij t ht_mem
    have htk : tNode ⟨k.1, by omega⟩ < tNode ⟨k.1 + 1, by omega⟩ :=
      ht (Fin.mk_lt_mk.2 (Nat.lt_succ_self k.1))
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hmin := (augmentedHfem_minSepSlack_periodic_iff htk hα
        (hrMin.mono (hsub_icc k)) (hderiv k) hlt).1 (hper k hlt).1 t ht_mem
      have hmax := (augmentedHfem_maxSepSlack_periodic_iff htk hα
        (hrMax.mono (hsub_icc k)) (hderiv k) hlt).1 (hper k hlt).2 t ht_mem
      exact ⟨hmin, hmax⟩
    · exact (hij rfl).elim
    · have hmin := (augmentedHfem_minSepSlack_periodic_iff htk hα
        (hrMin.mono (hsub_icc k)) (hderiv k) hgt).1 (hper k hgt).1 t ht_mem
      have hmax := (augmentedHfem_maxSepSlack_periodic_iff htk hα
        (hrMax.mono (hsub_icc k)) (hderiv k) hgt).1 (hper k hgt).2 t ht_mem
      rw [norm_sub_rev]
      exact ⟨hmin, hmax⟩
  · intro hsep k i j hij
    have htk : tNode ⟨k.1, by omega⟩ < tNode ⟨k.1 + 1, by omega⟩ :=
      ht (Fin.mk_lt_mk.2 (Nat.lt_succ_self k.1))
    refine ⟨?_, ?_⟩
    · exact (augmentedHfem_minSepSlack_periodic_iff htk hα
        (hrMin.mono (hsub_icc k)) (hderiv k) hij).2
        fun t ht_mem ↦ (hsep k (ne_of_lt hij) t ht_mem).1
    · exact (augmentedHfem_maxSepSlack_periodic_iff htk hα
        (hrMax.mono (hsub_icc k)) (hderiv k) hij).2
        fun t ht_mem ↦ (hsep k (ne_of_lt hij) t ht_mem).2

/-- Continuous-trajectory specialization of `augmentedHfem_grid_periodic_iff_continuous_sep`:
when a single augmented trajectory $\boldsymbol{X}^g$ solves $\dot{\boldsymbol{X}}^g =
\boldsymbol{F}^g(\boldsymbol{X}^g, t)$ across $[t_0, t_{N-1}]$, periodic slack boundary
conditions across all $N - 1$ shooting intervals hold if and only if $r_{\min}(t) \le
\|\boldsymbol{r}_i(t) - \boldsymbol{r}_j(t)\|_2 \le r_{\max}(t)$ across the entire horizon
$[t_0, t_{N-1}]$ for all distinct pairs $i \neq j$. -/
theorem augmentedHfem_grid_periodic_iff_continuous_sep_single
    {ι : Type*} [Fintype ι] {M N : ℕ} (hN : 1 < N) {tNode : Fin N → ℝ}
    (ht : StrictMono tNode) {P : Fin M → HfemParams ι} {rMin rMax : ℝ → ℝ}
    {Xg : ℝ → AugmentedState M} {α : ℝ} (hα : 0 < α)
    (hrMin : ContinuousOn rMin
      (Icc (tNode ⟨0, zero_lt_one.trans hN⟩)
        (tNode ⟨N - 1, Nat.sub_lt (zero_lt_one.trans hN) zero_lt_one⟩)))
    (hrMax : ContinuousOn rMax
      (Icc (tNode ⟨0, zero_lt_one.trans hN⟩)
        (tNode ⟨N - 1, Nat.sub_lt (zero_lt_one.trans hN) zero_lt_one⟩)))
    (hderiv : ∀ t ∈ Icc (tNode ⟨0, zero_lt_one.trans hN⟩)
        (tNode ⟨N - 1, Nat.sub_lt (zero_lt_one.trans hN) zero_lt_one⟩),
      HasDerivAt Xg (augmentedHfemField P rMin rMax α (Xg t) t) t) :
    (∀ k : Fin (N - 1), ∀ ⦃i j : Fin M⦄ (hij : i < j),
      minSepSlackAt (Xg (tNode ⟨k.1 + 1, by omega⟩)) hij =
        minSepSlackAt (Xg (tNode ⟨k.1, by omega⟩)) hij ∧
      maxSepSlackAt (Xg (tNode ⟨k.1 + 1, by omega⟩)) hij =
        maxSepSlackAt (Xg (tNode ⟨k.1, by omega⟩)) hij) ↔
    (∀ ⦃i j : Fin M⦄, i ≠ j →
      ∀ t ∈ Icc (tNode ⟨0, zero_lt_one.trans hN⟩)
          (tNode ⟨N - 1, Nat.sub_lt (zero_lt_one.trans hN) zero_lt_one⟩),
        rMin t ≤ ‖((Xg t).1 i).1 - ((Xg t).1 j).1‖ ∧
        ‖((Xg t).1 i).1 - ((Xg t).1 j).1‖ ≤ rMax t) := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hsub_icc : ∀ k : Fin (N - 1),
      Icc (tNode ⟨k.1, by omega⟩) (tNode ⟨k.1 + 1, by omega⟩) ⊆
        Icc (tNode ⟨0, hN0⟩) (tNode ⟨N - 1, Nat.sub_lt hN0 zero_lt_one⟩) := by
    intro k
    exact Icc_subset_Icc (ht.monotone (Fin.mk_le_mk.2 (Nat.zero_le k.1)))
      (ht.monotone (Fin.mk_le_mk.2 (by omega)))
  have hgrid := augmentedHfem_grid_periodic_iff_continuous_sep hN ht hα hrMin hrMax
    (Xg := fun _ : Fin (N - 1) ↦ Xg)
    (fun k t ht_mem ↦ hderiv t (hsub_icc k ht_mem))
  rw [hgrid]
  constructor
  · intro hall i j hij t ht_mem
    rcases exists_mem_Icc_grid hN ht ht_mem with ⟨k, hk⟩
    exact hall k hij t hk
  · intro hall k i j hij t ht_mem
    exact hall hij t (hsub_icc k ht_mem)

/-! ### Exact Block-Triangular Fréchet Derivative of the Augmented HFEM Dynamics -/

/-- Continuous linear relative-position difference operator
$\delta\boldsymbol{X} \mapsto \delta\boldsymbol{r}_i - \delta\boldsymbol{r}_j$. -/
@[expose] def pairPosDiffCLM (M : ℕ) (i j : Fin M) :
    MultiVehicleState M →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
      (ContinuousLinearMap.proj i) -
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
      (ContinuousLinearMap.proj j)

/-- Explicit definition of `pairPosDiffCLM`. -/
theorem pairPosDiffCLM_def (M : ℕ) (i j : Fin M) :
    pairPosDiffCLM M i j =
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
          (ContinuousLinearMap.proj i) -
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).comp
          (ContinuousLinearMap.proj j) := rfl

@[simp, grind =]
theorem pairPosDiffCLM_apply (M : ℕ) (i j : Fin M) (dX : MultiVehicleState M) :
    pairPosDiffCLM M i j dX = (dX i).1 - (dX j).1 := rfl

/-- Continuous linear Fréchet derivative of the inter-spacecraft Euclidean distance
$\boldsymbol{X} \mapsto \|\boldsymbol{r}_i - \boldsymbol{r}_j\|_2$, sending
$\delta\boldsymbol{X}$ to $\left\langle \frac{\boldsymbol{r}_i - \boldsymbol{r}_j}{
\|\boldsymbol{r}_i - \boldsymbol{r}_j\|_2}, \delta\boldsymbol{r}_i - \delta\boldsymbol{r}_j
\right\rangle$. -/
@[expose] def pairSeparationGradCLM (M : ℕ) (i j : Fin M) (X : MultiVehicleState M) :
    MultiVehicleState M →L[ℝ] ℝ :=
  (innerSL ℝ ((‖(X i).1 - (X j).1‖)⁻¹ • ((X i).1 - (X j).1))).comp (pairPosDiffCLM M i j)

/-- Explicit definition of `pairSeparationGradCLM`. -/
theorem pairSeparationGradCLM_def (M : ℕ) (i j : Fin M) (X : MultiVehicleState M) :
    pairSeparationGradCLM M i j X =
      (innerSL ℝ ((‖(X i).1 - (X j).1‖)⁻¹ • ((X i).1 - (X j).1))).comp (pairPosDiffCLM M i j) :=
  rfl

@[simp, grind =]
theorem pairSeparationGradCLM_apply (M : ℕ) (i j : Fin M)
    (X dX : MultiVehicleState M) :
    pairSeparationGradCLM M i j X dX =
      inner ℝ ((‖(X i).1 - (X j).1‖)⁻¹ • ((X i).1 - (X j).1)) ((dX i).1 - (dX j).1) := rfl

/-- Fréchet differentiability of the inter-spacecraft Euclidean separation distance
$\boldsymbol{Y} \mapsto \|\boldsymbol{r}_i(\boldsymbol{Y}) -
\boldsymbol{r}_j(\boldsymbol{Y})\|_2$ whenever spacecraft $i$ and $j$ occupy distinct positions
$\boldsymbol{r}_i \neq \boldsymbol{r}_j$. -/
theorem hasFDerivAt_pairDist {M : ℕ} {i j : Fin M} {X : MultiVehicleState M}
    (hne : (X i).1 ≠ (X j).1) :
    HasFDerivAt (fun Y : MultiVehicleState M ↦ ‖(Y i).1 - (Y j).1‖)
      (pairSeparationGradCLM M i j X) X := by
  set w : EuclideanSpace ℝ (Fin 3) := (X i).1 - (X j).1
  have hw : w ≠ 0 := sub_ne_zero.2 hne
  have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h_norm_sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2)
      (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have h_norm := h_norm_sq.sqrt (pow_ne_zero 2 hnorm_ne)
  have h_sqrt_eq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖z‖ ^ 2)) =
      fun z ↦ ‖z‖ := funext fun z ↦ Real.sqrt_sq (norm_nonneg z)
  rw [h_sqrt_eq] at h_norm
  have h_norm_clean : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖)
      (innerSL ℝ (‖w‖⁻¹ • w)) w := by
    refine h_norm.congr_fderiv ?_
    ext v
    rw [Real.sqrt_sq (norm_nonneg w)]
    simp only [smul_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hnorm_ne]
  have h_diff : HasFDerivAt (fun Y : MultiVehicleState M ↦ (Y i).1 - (Y j).1)
      (pairPosDiffCLM M i j) X :=
    (pairPosDiffCLM M i j).hasFDerivAt
  exact HasFDerivAt.comp
    (f := fun Y : MultiVehicleState M ↦ (Y i).1 - (Y j).1) X h_norm_clean h_diff

/-- Continuous linear Fréchet derivative $\frac{\partial |g^{(i,j)}_{\Delta r_{\min}}|_+^\alpha}{
\partial \boldsymbol{X}}$ of the minimum-separation penalty rate. -/
@[expose] def minSepGradCLM (M : ℕ) (rMin : ℝ → ℝ) (α : ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) :
    MultiVehicleState M →L[ℝ] ℝ :=
  (α * posPartPow (α - 1) (minSepIntegrand rMin i j X t)) • (-pairSeparationGradCLM M i j X)

/-- Explicit definition of `minSepGradCLM`. -/
theorem minSepGradCLM_def (M : ℕ) (rMin : ℝ → ℝ) (α : ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) :
    minSepGradCLM M rMin α i j X t =
      (α * posPartPow (α - 1) (minSepIntegrand rMin i j X t)) •
        (-pairSeparationGradCLM M i j X) :=
  rfl

@[simp, grind =]
theorem minSepGradCLM_apply (M : ℕ) (rMin : ℝ → ℝ) (α : ℝ) (i j : Fin M)
    (X dX : MultiVehicleState M) (t : ℝ) :
    minSepGradCLM M rMin α i j X t dX =
      -(α * posPartPow (α - 1) (minSepIntegrand rMin i j X t) *
        pairSeparationGradCLM M i j X dX) := by
  simp [minSepGradCLM]

/-- Continuous linear Fréchet derivative $\frac{\partial |g^{(i,j)}_{\Delta r_{\max}}|_+^\alpha}{
\partial \boldsymbol{X}}$ of the maximum-separation penalty rate. -/
@[expose] def maxSepGradCLM (M : ℕ) (rMax : ℝ → ℝ) (α : ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) :
    MultiVehicleState M →L[ℝ] ℝ :=
  (α * posPartPow (α - 1) (maxSepIntegrand rMax i j X t)) • pairSeparationGradCLM M i j X

/-- Explicit definition of `maxSepGradCLM`. -/
theorem maxSepGradCLM_def (M : ℕ) (rMax : ℝ → ℝ) (α : ℝ) (i j : Fin M)
    (X : MultiVehicleState M) (t : ℝ) :
    maxSepGradCLM M rMax α i j X t =
      (α * posPartPow (α - 1) (maxSepIntegrand rMax i j X t)) • pairSeparationGradCLM M i j X :=
  rfl

@[simp, grind =]
theorem maxSepGradCLM_apply (M : ℕ) (rMax : ℝ → ℝ) (α : ℝ) (i j : Fin M)
    (X dX : MultiVehicleState M) (t : ℝ) :
    maxSepGradCLM M rMax α i j X t dX =
      α * posPartPow (α - 1) (maxSepIntegrand rMax i j X t) *
        pairSeparationGradCLM M i j X dX := by
  simp [maxSepGradCLM]

/-- Fréchet derivative of $\boldsymbol{Y} \mapsto |g^{(i,j)}_{\Delta r_{\min}}(\boldsymbol{Y},
t)|_+^\alpha$ for $\alpha > 1$ and $\boldsymbol{r}_i \neq \boldsymbol{r}_j$. -/
theorem hasFDerivAt_posPartPow_minSepIntegrand {M : ℕ} {rMin : ℝ → ℝ} {α : ℝ}
    {i j : Fin M} {X : MultiVehicleState M} {t : ℝ}
    (hα : 1 < α) (hne : (X i).1 ≠ (X j).1) :
    HasFDerivAt (fun Y : MultiVehicleState M ↦ posPartPow α (minSepIntegrand rMin i j Y t))
      (minSepGradCLM M rMin α i j X t) X := by
  have hg : HasFDerivAt (fun Y : MultiVehicleState M ↦ minSepIntegrand rMin i j Y t)
      (-pairSeparationGradCLM M i j X) X :=
    (hasFDerivAt_pairDist hne).const_sub (rMin t)
  exact (hasDerivAt_posPartPow hα (minSepIntegrand rMin i j X t)).comp_hasFDerivAt X hg

/-- Fréchet derivative of $\boldsymbol{Y} \mapsto |g^{(i,j)}_{\Delta r_{\max}}(\boldsymbol{Y},
t)|_+^\alpha$ for $\alpha > 1$ and $\boldsymbol{r}_i \neq \boldsymbol{r}_j$. -/
theorem hasFDerivAt_posPartPow_maxSepIntegrand {M : ℕ} {rMax : ℝ → ℝ} {α : ℝ}
    {i j : Fin M} {X : MultiVehicleState M} {t : ℝ}
    (hα : 1 < α) (hne : (X i).1 ≠ (X j).1) :
    HasFDerivAt (fun Y : MultiVehicleState M ↦ posPartPow α (maxSepIntegrand rMax i j Y t))
      (maxSepGradCLM M rMax α i j X t) X := by
  have hg : HasFDerivAt (fun Y : MultiVehicleState M ↦ maxSepIntegrand rMax i j Y t)
      (pairSeparationGradCLM M i j X) X :=
    (hasFDerivAt_pairDist hne).const_add (-rMax t)
  exact (hasDerivAt_posPartPow hα (maxSepIntegrand rMax i j X t)).comp_hasFDerivAt X hg

/-- Block-triangular continuous linear Jacobian operator $\frac{\partial \boldsymbol{F}^g}{
\partial \boldsymbol{X}^g}$ of `augmentedHfemField`, with block-diagonal HFEM derivative
$\frac{\partial \boldsymbol{F}}{\partial \boldsymbol{X}}$ in the upper-left block, pair-gradient
blocks $\frac{\partial \boldsymbol{G}_{\Delta r_{\min}}}{\partial \boldsymbol{X}}$ and
$\frac{\partial \boldsymbol{G}_{\Delta r_{\max}}}{\partial \boldsymbol{X}}$ in the lower-left
blocks, and zero blocks $\boldsymbol{0}_{6M \times 2q}$ and $\boldsymbol{0}_{2q \times 2q}$ in all
slack columns. -/
@[expose] def augmentedJacobianCLM {ι : Type*} [Fintype ι] {M : ℕ}
    (P : Fin M → HfemParams ι) (rMin rMax : ℝ → ℝ) (α : ℝ)
    (Xg : AugmentedState M) (t : ℝ) :
    AugmentedState M →L[ℝ] AugmentedState M :=
  let fstProj : AugmentedState M →L[ℝ] MultiVehicleState M :=
    ContinuousLinearMap.fst ℝ (MultiVehicleState M)
      ((Fin (Nat.choose M 2) → ℝ) × (Fin (Nat.choose M 2) → ℝ))
  let dF : AugmentedState M →L[ℝ] MultiVehicleState M :=
    (multiHfemJacobianCLM P Xg.1 t).comp fstProj
  let dGMin : AugmentedState M →L[ℝ] (Fin (Nat.choose M 2) → ℝ) :=
    ContinuousLinearMap.pi fun q ↦
      let p := (unorderedPairEquiv M).symm q
      (minSepGradCLM M rMin α p.1.1 p.1.2 Xg.1 t).comp fstProj
  let dGMax : AugmentedState M →L[ℝ] (Fin (Nat.choose M 2) → ℝ) :=
    ContinuousLinearMap.pi fun q ↦
      let p := (unorderedPairEquiv M).symm q
      (maxSepGradCLM M rMax α p.1.1 p.1.2 Xg.1 t).comp fstProj
  dF.prod (dGMin.prod dGMax)

/-- Explicit definition of `augmentedJacobianCLM`. -/
theorem augmentedJacobianCLM_def {ι : Type*} [Fintype ι] {M : ℕ}
    (P : Fin M → HfemParams ι) (rMin rMax : ℝ → ℝ) (α : ℝ)
    (Xg : AugmentedState M) (t : ℝ) :
    augmentedJacobianCLM P rMin rMax α Xg t =
      (let fstProj : AugmentedState M →L[ℝ] MultiVehicleState M :=
        ContinuousLinearMap.fst ℝ (MultiVehicleState M)
          ((Fin (Nat.choose M 2) → ℝ) × (Fin (Nat.choose M 2) → ℝ))
      let dF : AugmentedState M →L[ℝ] MultiVehicleState M :=
        (multiHfemJacobianCLM P Xg.1 t).comp fstProj
      let dGMin : AugmentedState M →L[ℝ] (Fin (Nat.choose M 2) → ℝ) :=
        ContinuousLinearMap.pi fun q ↦
          let p := (unorderedPairEquiv M).symm q
          (minSepGradCLM M rMin α p.1.1 p.1.2 Xg.1 t).comp fstProj
      let dGMax : AugmentedState M →L[ℝ] (Fin (Nat.choose M 2) → ℝ) :=
        ContinuousLinearMap.pi fun q ↦
          let p := (unorderedPairEquiv M).symm q
          (maxSepGradCLM M rMax α p.1.1 p.1.2 Xg.1 t).comp fstProj
      dF.prod (dGMin.prod dGMax)) := rfl

/-- Multi-vehicle state variation component of `augmentedJacobianCLM` (showing zero sensitivity to
slack variations $\delta\boldsymbol{y}_{\Delta r_{\min}},
\delta\boldsymbol{y}_{\Delta r_{\max}}$). -/
@[simp, grind =]
theorem augmentedJacobianCLM_fst {ι : Type*} [Fintype ι] {M : ℕ}
    (P : Fin M → HfemParams ι) (rMin rMax : ℝ → ℝ) (α : ℝ)
    (Xg dXg : AugmentedState M) (t : ℝ) :
    (augmentedJacobianCLM P rMin rMax α Xg t dXg).1 =
      multiHfemJacobianCLM P Xg.1 t dXg.1 := rfl

/-- Minimum-separation slack derivative component of `augmentedJacobianCLM` at pair $i < j$. -/
@[simp, grind =]
theorem augmentedJacobianCLM_minSep_apply {ι : Type*} [Fintype ι] {M : ℕ}
    (P : Fin M → HfemParams ι) (rMin rMax : ℝ → ℝ) (α : ℝ)
    (Xg dXg : AugmentedState M) (t : ℝ) {i j : Fin M} (hij : i < j) :
    (augmentedJacobianCLM P rMin rMax α Xg t dXg).2.1 (unorderedPairEquiv M ⟨(i, j), hij⟩) =
      minSepGradCLM M rMin α i j Xg.1 t dXg.1 := by
  simp [augmentedJacobianCLM]

/-- Maximum-separation slack derivative component of `augmentedJacobianCLM` at pair $i < j$. -/
@[simp, grind =]
theorem augmentedJacobianCLM_maxSep_apply {ι : Type*} [Fintype ι] {M : ℕ}
    (P : Fin M → HfemParams ι) (rMin rMax : ℝ → ℝ) (α : ℝ)
    (Xg dXg : AugmentedState M) (t : ℝ) {i j : Fin M} (hij : i < j) :
    (augmentedJacobianCLM P rMin rMax α Xg t dXg).2.2 (unorderedPairEquiv M ⟨(i, j), hij⟩) =
      maxSepGradCLM M rMax α i j Xg.1 t dXg.1 := by
  simp [augmentedJacobianCLM]

/-- Exact Fréchet differentiability of the augmented HFEM dynamics `augmentedHfemField`: for
exponent $\alpha > 1$, when every spacecraft $i$ is collision-free with respect to celestial
bodies and all pairs $i \neq j$ occupy distinct positions $\boldsymbol{r}_i \neq
\boldsymbol{r}_j$, the Fréchet derivative of $\boldsymbol{F}^g(\cdot, t)$ at $\boldsymbol{X}^g$
is `augmentedJacobianCLM`. -/
theorem hasFDerivAt_augmentedHfemField {ι : Type*} [Fintype ι] {M : ℕ}
    {P : Fin M → HfemParams ι} {rMin rMax : ℝ → ℝ} {α : ℝ}
    {Xg : AugmentedState M} {t : ℝ}
    (hα : 1 < α)
    (hfree : ∀ i, (P i).IsCollisionFreeAt (Xg.1 i).1 t)
    (hsep : ∀ i j, i ≠ j → (Xg.1 i).1 ≠ (Xg.1 j).1) :
    HasFDerivAt (fun Yg : AugmentedState M ↦ augmentedHfemField P rMin rMax α Yg t)
      (augmentedJacobianCLM P rMin rMax α Xg t) Xg := by
  have hfst : HasFDerivAt
      (fun Yg : AugmentedState M ↦ Yg.1)
      (ContinuousLinearMap.fst ℝ (MultiVehicleState M)
        ((Fin (Nat.choose M 2) → ℝ) × (Fin (Nat.choose M 2) → ℝ))) Xg :=
    hasFDerivAt_fst
  have hdF : HasFDerivAt
      (fun Yg : AugmentedState M ↦ multiHfemField P Yg.1 t)
      ((multiHfemJacobianCLM P Xg.1 t).comp
        (ContinuousLinearMap.fst ℝ (MultiVehicleState M)
          ((Fin (Nat.choose M 2) → ℝ) × (Fin (Nat.choose M 2) → ℝ)))) Xg :=
    HasFDerivAt.comp (f := fun Yg : AugmentedState M ↦ Yg.1) Xg
      (hasFDerivAt_multiHfemField hfree) hfst
  have hdGMin : HasFDerivAt
      (fun Yg : AugmentedState M ↦ fun q : Fin (Nat.choose M 2) ↦
        let p := (unorderedPairEquiv M).symm q
        posPartPow α (minSepIntegrand rMin p.1.1 p.1.2 Yg.1 t))
      (ContinuousLinearMap.pi fun q ↦
        let p := (unorderedPairEquiv M).symm q
        (minSepGradCLM M rMin α p.1.1 p.1.2 Xg.1 t).comp
          (ContinuousLinearMap.fst ℝ (MultiVehicleState M)
            ((Fin (Nat.choose M 2) → ℝ) × (Fin (Nat.choose M 2) → ℝ)))) Xg := by
    refine hasFDerivAt_pi.2 fun q ↦ ?_
    let p := (unorderedPairEquiv M).symm q
    have hpne : (Xg.1 p.1.1).1 ≠ (Xg.1 p.1.2).1 := hsep p.1.1 p.1.2 (ne_of_lt p.2)
    exact HasFDerivAt.comp (f := fun Yg : AugmentedState M ↦ Yg.1) Xg
      (hasFDerivAt_posPartPow_minSepIntegrand hα hpne) hfst
  have hdGMax : HasFDerivAt
      (fun Yg : AugmentedState M ↦ fun q : Fin (Nat.choose M 2) ↦
        let p := (unorderedPairEquiv M).symm q
        posPartPow α (maxSepIntegrand rMax p.1.1 p.1.2 Yg.1 t))
      (ContinuousLinearMap.pi fun q ↦
        let p := (unorderedPairEquiv M).symm q
        (maxSepGradCLM M rMax α p.1.1 p.1.2 Xg.1 t).comp
          (ContinuousLinearMap.fst ℝ (MultiVehicleState M)
            ((Fin (Nat.choose M 2) → ℝ) × (Fin (Nat.choose M 2) → ℝ)))) Xg := by
    refine hasFDerivAt_pi.2 fun q ↦ ?_
    let p := (unorderedPairEquiv M).symm q
    have hpne : (Xg.1 p.1.1).1 ≠ (Xg.1 p.1.2).1 := hsep p.1.1 p.1.2 (ne_of_lt p.2)
    exact HasFDerivAt.comp (f := fun Yg : AugmentedState M ↦ Yg.1) Xg
      (hasFDerivAt_posPartPow_maxSepIntegrand hα hpne) hfst
  exact hdF.prodMk (hdGMin.prodMk hdGMax)

/-- Concrete non-vacuous instantiation on the two-spacecraft lunar NRHO formation state
`lunarFormationInitialState` under `earthMoonSunParams` with quadratic penalty $\alpha = 2$. -/
theorem hasFDerivAt_augmentedHfemField_lunarFormationInitialState
    (rMin rMax : ℝ → ℝ) (yMin yMax : Fin (Nat.choose 2 2) → ℝ) :
    HasFDerivAt
      (fun Yg : AugmentedState 2 ↦
        augmentedHfemField (fun _ : Fin 2 ↦ earthMoonSunParams) rMin rMax 2 Yg 0)
      (augmentedJacobianCLM (fun _ : Fin 2 ↦ earthMoonSunParams) rMin rMax 2
        (lunarFormationInitialState, yMin, yMax) 0)
      (lunarFormationInitialState, yMin, yMax) := by
  refine hasFDerivAt_augmentedHfemField one_lt_two isCollisionFreeAt_lunarFormationInitialState ?_
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact lunarFormationInitialState_pos_ne
  · exact lunarFormationInitialState_pos_ne.symm
  · exact (hij rfl).elim

/-! ### Unconditional Circular Kepler Multi-Node Shooting Witness -/

private def keplerWitnessParams : HfemParams Empty where
  mu := 1000000
  muBody := Empty.elim
  rBody := Empty.elim
  pSun := 0
  au := 1
  cr := 0
  areaOverMass := 0
  rSun := fun _ ↦ 0

private def keplerWitnessPos (φ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![100 * Real.cos (t + φ), 100 * Real.sin (t + φ), 0]

private def keplerWitnessVel (φ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-100 * Real.sin (t + φ), 100 * Real.cos (t + φ), 0]

private def keplerWitnessState (φ t : ℝ) : SpacecraftState :=
  (keplerWitnessPos φ t, keplerWitnessVel φ t)

private theorem norm_keplerWitnessPos (φ t : ℝ) :
    ‖keplerWitnessPos φ t‖ = 100 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  change (100 * Real.cos (t + φ)) ^ 2 + (100 * Real.sin (t + φ)) ^ 2 + (0 : ℝ) ^ 2 = 100 ^ 2
  calc
    (100 * Real.cos (t + φ)) ^ 2 + (100 * Real.sin (t + φ)) ^ 2 + (0 : ℝ) ^ 2 =
        100 ^ 2 * (Real.cos (t + φ) ^ 2 + Real.sin (t + φ) ^ 2) := by ring
    _ = 100 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = 100 ^ 2 := by ring

private theorem keplerWitnessParams_hfemAccel (φ t : ℝ) :
    keplerWitnessParams.hfemAccel (keplerWitnessPos φ t) t = -keplerWitnessPos φ t := by
  rw [hfemAccel_def, Fintype.sum_empty, add_zero, cannonballSRPAccel_eq_invCubeVec]
  simp only [keplerWitnessParams, zero_mul, zero_smul, add_zero, centralGravityAccel, invCubeVec,
    norm_keplerWitnessPos, smul_smul]
  have hc : (-1000000 : ℝ) * (100 ^ 3 : ℝ)⁻¹ = -1 := by norm_num
  rw [hc, neg_one_smul]

private theorem hasDerivAt_keplerWitnessPos (φ t : ℝ) :
    HasDerivAt (keplerWitnessPos φ) (keplerWitnessVel φ t) t := by
  have hpi : HasDerivAt
      (fun s : ℝ ↦ ![100 * Real.cos (s + φ), 100 * Real.sin (s + φ), (0 : ℝ)])
      ![-100 * Real.sin (t + φ), 100 * Real.cos (t + φ), (0 : ℝ)] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h := ((Real.hasDerivAt_cos (t + φ)).comp t ((hasDerivAt_id t).add_const φ)).const_mul
        100
      simpa [mul_neg, mul_one] using h
    · have h := ((Real.hasDerivAt_sin (t + φ)).comp t ((hasDerivAt_id t).add_const φ)).const_mul
        100
      simpa [mul_one] using h
    · exact hasDerivAt_const t (0 : ℝ)
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt
    t hpi

private theorem hasDerivAt_keplerWitnessVel (φ t : ℝ) :
    HasDerivAt (keplerWitnessVel φ) (-keplerWitnessPos φ t) t := by
  have hpi : HasDerivAt
      (fun s : ℝ ↦ ![-100 * Real.sin (s + φ), 100 * Real.cos (s + φ), (0 : ℝ)])
      ![-(100 * Real.cos (t + φ)), -(100 * Real.sin (t + φ)), (0 : ℝ)] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h := ((Real.hasDerivAt_sin (t + φ)).comp t ((hasDerivAt_id t).add_const φ)).const_mul
        (-100)
      simpa [neg_mul, mul_one] using h
    · have h := ((Real.hasDerivAt_cos (t + φ)).comp t ((hasDerivAt_id t).add_const φ)).const_mul
        100
      simpa [mul_neg, mul_one] using h
    · exact hasDerivAt_const t (0 : ℝ)
  have hclm :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hpi
  have hneg : (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![-(100 * Real.cos (t + φ)), -(100 * Real.sin (t + φ)), (0 : ℝ)] =
      -keplerWitnessPos φ t := by
    ext i
    fin_cases i <;> simp [keplerWitnessPos]
  rw [← hneg]
  exact hclm

private theorem hasDerivAt_keplerWitnessState (φ t : ℝ) :
    HasDerivAt (keplerWitnessState φ)
      (keplerWitnessParams.hfemField (keplerWitnessState φ t) t) t := by
  have hvel : HasDerivAt (keplerWitnessVel φ)
      (keplerWitnessParams.hfemAccel (keplerWitnessPos φ t) t) t := by
    rw [keplerWitnessParams_hfemAccel]
    exact hasDerivAt_keplerWitnessVel φ t
  exact (hasDerivAt_keplerWitnessPos φ t).prodMk hvel

private theorem norm_keplerWitnessPos_sub_pi_div_three (t : ℝ) :
    ‖keplerWitnessPos 0 t - keplerWitnessPos (Real.pi / 3) t‖ = 100 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  change (100 * Real.cos (t + 0) - 100 * Real.cos (t + Real.pi / 3)) ^ 2 +
      (100 * Real.sin (t + 0) - 100 * Real.sin (t + Real.pi / 3)) ^ 2 + ((0 : ℝ) - 0) ^ 2 =
      100 ^ 2
  rw [add_zero]
  have h1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have h2 : Real.cos (t + Real.pi / 3) ^ 2 + Real.sin (t + Real.pi / 3) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (t + Real.pi / 3)
  have h3 : Real.cos t * Real.cos (t + Real.pi / 3) +
      Real.sin t * Real.sin (t + Real.pi / 3) = 1 / 2 := by
    rw [← Real.cos_sub]
    have hsub : t - (t + Real.pi / 3) = -(Real.pi / 3) := by ring
    rw [hsub, Real.cos_neg, Real.cos_pi_div_three]
  calc
    (100 * Real.cos t - 100 * Real.cos (t + Real.pi / 3)) ^ 2 +
        (100 * Real.sin t - 100 * Real.sin (t + Real.pi / 3)) ^ 2 + ((0 : ℝ) - 0) ^ 2 =
        100 ^ 2 * ((Real.cos t ^ 2 + Real.sin t ^ 2) +
          (Real.cos (t + Real.pi / 3) ^ 2 + Real.sin (t + Real.pi / 3) ^ 2) -
          2 * (Real.cos t * Real.cos (t + Real.pi / 3) +
            Real.sin t * Real.sin (t + Real.pi / 3))) := by ring
    _ = 100 ^ 2 * (1 + 1 - 2 * (1 / 2)) := by rw [h1, h2, h3]
    _ = 100 ^ 2 := by ring

/-- Unconditional, zero-hypothesis, non-degenerate witness instantiating
`augmentedHfem_grid_periodic_iff_continuous_sep_single` on a two-vehicle ($M = 2$), six-node
($N = 6$) circular two-body Kepler formation (`mu = 1000000`, orbital radius $R = 100$, phase
shift $\pi / 3$, constant inter-spacecraft separation $100 \in [10, 200]$, quadratic penalty
$\alpha = 2$, and constant zero slacks $y_{\min} = 0, y_{\max} = 0$). -/
theorem exists_augmentedHfem_grid_periodic_witness :
    ∃ (tNode : Fin 6 → ℝ) (P : Fin 2 → HfemParams Empty) (Xg : ℝ → AugmentedState 2),
      StrictMono tNode ∧
      0 < (P 0).mu ∧
      0 < (P 1).mu ∧
      (P 0).hfemAccel ((Xg 0).1 0).1 0 ≠ 0 ∧
      (∀ i t, ‖((Xg t).1 i).1‖ = 100) ∧
      (∀ t, ‖((Xg t).1 0).1 - ((Xg t).1 1).1‖ = 100) ∧
      (∀ t, (Xg t).2.1 = 0 ∧ (Xg t).2.2 = 0) ∧
      (∀ t ∈ Icc (tNode ⟨0, by omega⟩) (tNode ⟨5, by omega⟩),
        HasDerivAt Xg (augmentedHfemField P (fun _ ↦ 10) (fun _ ↦ 200) 2 (Xg t) t) t) ∧
      (∀ k : Fin 5, ∀ ⦃i j : Fin 2⦄ (hij : i < j),
        minSepSlackAt (Xg (tNode ⟨k.1 + 1, by omega⟩)) hij =
          minSepSlackAt (Xg (tNode ⟨k.1, by omega⟩)) hij ∧
        maxSepSlackAt (Xg (tNode ⟨k.1 + 1, by omega⟩)) hij =
          maxSepSlackAt (Xg (tNode ⟨k.1, by omega⟩)) hij) ∧
      (∀ ⦃i j : Fin 2⦄, i ≠ j →
        ∀ t ∈ Icc (tNode ⟨0, by omega⟩) (tNode ⟨5, by omega⟩),
          (10 : ℝ) ≤ ‖((Xg t).1 i).1 - ((Xg t).1 j).1‖ ∧
          ‖((Xg t).1 i).1 - ((Xg t).1 j).1‖ ≤ 200) := by
  let phase : Fin 2 → ℝ := ![0, Real.pi / 3]
  let tNode : Fin 6 → ℝ := fun k ↦ (k.1 : ℝ)
  let P : Fin 2 → HfemParams Empty := fun _ ↦ keplerWitnessParams
  let X : ℝ → MultiVehicleState 2 := fun t i ↦ keplerWitnessState (phase i) t
  let Xg : ℝ → AugmentedState 2 := fun t ↦ (X t, 0, 0)
  have hstrict : StrictMono tNode := fun _ _ hab ↦ Nat.cast_lt.2 hab
  have hacc0 : (P 0).hfemAccel ((Xg 0).1 0).1 0 ≠ 0 := by
    intro hzero
    have hval : keplerWitnessParams.hfemAccel (keplerWitnessPos 0 0) 0 =
        -keplerWitnessPos 0 0 := keplerWitnessParams_hfemAccel 0 0
    have hz := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) (hval.symm.trans hzero)
    change -(100 * Real.cos ((0 : ℝ) + 0)) = 0 at hz
    rw [add_zero, Real.cos_zero] at hz
    norm_num at hz
  have hrad : ∀ i t, ‖((Xg t).1 i).1‖ = 100 := fun i t ↦ norm_keplerWitnessPos (phase i) t
  have hsep100 : ∀ t, ‖((Xg t).1 0).1 - ((Xg t).1 1).1‖ = 100 :=
    norm_keplerWitnessPos_sub_pi_div_three
  have hderiv : ∀ t ∈ Icc (tNode ⟨0, by omega⟩) (tNode ⟨5, by omega⟩),
      HasDerivAt Xg (augmentedHfemField P (fun _ ↦ 10) (fun _ ↦ 200) 2 (Xg t) t) t := by
    intro t _
    have hX : HasDerivAt X (multiHfemField P (X t) t) t :=
      hasDerivAt_pi.2 fun i ↦ hasDerivAt_keplerWitnessState (phase i) t
    have hraw : HasDerivAt Xg
        (multiHfemField P (X t) t,
          (0 : Fin (Nat.choose 2 2) → ℝ),
          (0 : Fin (Nat.choose 2 2) → ℝ)) t :=
      hX.prodMk ((hasDerivAt_const t 0).prodMk (hasDerivAt_const t 0))
    have hfield : augmentedHfemField P (fun _ ↦ 10) (fun _ ↦ 200) 2 (Xg t) t =
        (multiHfemField P (X t) t,
          (0 : Fin (Nat.choose 2 2) → ℝ),
          (0 : Fin (Nat.choose 2 2) → ℝ)) := by
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ext q
        have hij :
            ((unorderedPairEquiv 2).symm q).1.1 < ((unorderedPairEquiv 2).symm q).1.2 :=
          ((unorderedPairEquiv 2).symm q).2
        have hi0 : ((unorderedPairEquiv 2).symm q).1.1 = 0 := Fin.ext (by omega)
        have hj1 : ((unorderedPairEquiv 2).symm q).1.2 = 1 := Fin.ext (by omega)
        change posPartPow 2 (minSepIntegrand (fun _ ↦ 10)
          ((unorderedPairEquiv 2).symm q).1.1 ((unorderedPairEquiv 2).symm q).1.2 (X t) t) = 0
        rw [hi0, hj1]
        have hnonpos : minSepIntegrand (fun _ ↦ 10) 0 1 (X t) t ≤ 0 := by
          rw [minSepIntegrand_def, hsep100 t]
          norm_num
        exact posPartPow_of_nonpos hnonpos (by norm_num)
      · ext q
        have hij :
            ((unorderedPairEquiv 2).symm q).1.1 < ((unorderedPairEquiv 2).symm q).1.2 :=
          ((unorderedPairEquiv 2).symm q).2
        have hi0 : ((unorderedPairEquiv 2).symm q).1.1 = 0 := Fin.ext (by omega)
        have hj1 : ((unorderedPairEquiv 2).symm q).1.2 = 1 := Fin.ext (by omega)
        change posPartPow 2 (maxSepIntegrand (fun _ ↦ 200)
          ((unorderedPairEquiv 2).symm q).1.1 ((unorderedPairEquiv 2).symm q).1.2 (X t) t) = 0
        rw [hi0, hj1]
        have hnonpos : maxSepIntegrand (fun _ ↦ 200) 0 1 (X t) t ≤ 0 := by
          rw [maxSepIntegrand_def, hsep100 t]
          norm_num
        exact posPartPow_of_nonpos hnonpos (by norm_num)
    rwa [hfield]
  have hper : ∀ k : Fin 5, ∀ ⦃i j : Fin 2⦄ (hij : i < j),
      minSepSlackAt (Xg (tNode ⟨k.1 + 1, by omega⟩)) hij =
        minSepSlackAt (Xg (tNode ⟨k.1, by omega⟩)) hij ∧
      maxSepSlackAt (Xg (tNode ⟨k.1 + 1, by omega⟩)) hij =
        maxSepSlackAt (Xg (tNode ⟨k.1, by omega⟩)) hij := by
    intro k i j hij
    exact ⟨rfl, rfl⟩
  have hcont_sep : ∀ ⦃i j : Fin 2⦄, i ≠ j →
      ∀ t ∈ Icc (tNode ⟨0, by omega⟩) (tNode ⟨5, by omega⟩),
        (10 : ℝ) ≤ ‖((Xg t).1 i).1 - ((Xg t).1 j).1‖ ∧
        ‖((Xg t).1 i).1 - ((Xg t).1 j).1‖ ≤ 200 :=
    (augmentedHfem_grid_periodic_iff_continuous_sep_single (by decide : 1 < 6) hstrict
      (by norm_num : (0 : ℝ) < 2) continuousOn_const continuousOn_const hderiv).1 hper
  exact ⟨tNode, P, Xg, hstrict, by norm_num [P, keplerWitnessParams],
    by norm_num [P, keplerWitnessParams], hacc0, hrad, hsep100, fun _ ↦ ⟨rfl, rfl⟩,
    hderiv, hper, hcont_sep⟩

end IsoperimetricReformulation

end Papers.arxiv_2509_14730

end
