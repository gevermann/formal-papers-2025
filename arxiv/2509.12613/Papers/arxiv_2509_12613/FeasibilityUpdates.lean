module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chakraborty, Angelia Nedić,
   "Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems",
   arXiv:2509.12613 (v3), https://arxiv.org/abs/2509.12613v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12613.MeasurabilityBounds

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Randomized Feasibility Updates and Geometric Distance Decay

Pathwise and conditional expectation contraction bounds for the Random Feasibility Steps
(`Algorithm 2`) and geometric decay of the expected distance to the
feasible set `S = X ∩ Y`.

## Main declarations

- `feasIter_step_norm_sq_le`, `feasIter_norm_sq_le`: deterministic single-step and `N`-step
  telescoping pathwise decrease bounds.
- `thm_inf_updates_pathwise`, `thm_inf_updates_condExp_sum`, `thm_inf_updates_condExp_norm`:
  pathwise and conditional feasibility decrease.
- `lem_inf_geom_sq`, `lem_inf_geom_dist`: conditional geometric decay of distance to `S`.
- `integral_infDist_sq_le`, `integral_infDist_le`: unconditional expected distance decay.

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`):

- Section 4: `\label{asum-regularmod}`, and `\label{lem_inf_geom}`.
- Parameterization by a starting sub-σ-algebra `m₀ ≤ mΩ` with respect to which `v` is
  `m₀`-measurable accommodates the filtration repair for `\eqref{sigma_algebra}` (`main.tex` lines
  647–650; see `Papers/arxiv_2509_12613/README.md`).
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section FeasibilityUpdates

variable {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Deterministic single-step Polyak feasibility decrease for `feasStep`, handling both the
active (`0 < max (g a z) 0`) and inactive (`max (g a z) 0 = 0`) cases. -/
theorem feasIter_step_norm_sq_le {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    {a : α} {z x : H} (hz : z ∈ Y) (hx : x ∈ feasibleSet Y g) :
    ‖feasStep Y g subgradSel d₀ β a z - x‖ ^ 2 ≤
      ‖z - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) * (max (g a z) 0) ^ 2 := by
  have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
  by_cases hpos : 0 < max (g a z) 0
  · have hga : 0 < g a z := (lt_max_iff.mp hpos).resolve_right (by linarith)
    have hd_eq : feasDirection g subgradSel d₀ a z = subgradSel a z := by
      rw [feasDirection_def, ite_eq_left hpos]
    have hd_mem := hsel a z hz hpos
    have hd_ne : subgradSel a z ≠ 0 := subgrad_ne_zero_of_pos_of_feasible hx hpos hd_mem
    have hnorm := hbd a z hz _ (mem_hilbertSubdiff_of_max_zero_pos (hgcont a) (hgconv a) hga hd_mem)
    have hstep := polyak_feas_one_step ⟨x, hxY⟩ hYcl hYconv hβ₀ hd_mem hd_ne hxY
      (max_eq_right ((mem_feasibleSet_iff.mp hx).1 a))
    rw [feasStep_def, hd_eq]
    have hnum_nn : 0 ≤ β * (2 - β) * (max (g a z) 0) ^ 2 :=
      mul_nonneg (mul_nonneg hβ₀.le (sub_nonneg.mpr hβ₂.le)) (sq_nonneg _)
    have hdiv := div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    linarith [show β * (2 - β) / M_g ^ 2 * (max (g a z) 0) ^ 2 =
      β * (2 - β) * (max (g a z) 0) ^ 2 / M_g ^ 2 by ring]
  · have hzero : max (g a z) 0 = 0 := le_antisymm (not_lt.mp hpos) (le_max_right _ _)
    rw [feasStep_def, polyakFeasStep_def, hzero, mul_zero, zero_div, zero_smul, sub_zero,
      Optimization.metricProj_eq_self hz]
    simp

/-- Deterministic `N`-step telescoping pathwise bound for `feasIter`. -/
theorem feasIter_norm_sq_le {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    {v₀ x : H} (hv₀ : v₀ ∈ Y) (hx : x ∈ feasibleSet Y g) (ω : ℕ → α) (N : ℕ) :
    ‖feasIter Y g subgradSel d₀ β v₀ ω N - x‖ ^ 2 ≤
      ‖v₀ - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) *
        ∑ i ∈ Finset.Icc 1 N,
          (max (g (ω i) (feasIter Y g subgradSel d₀ β v₀ ω (i - 1))) 0) ^ 2 := by
  have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
  let f : ℕ → ℝ := fun k ↦ ‖feasIter Y g subgradSel d₀ β v₀ ω k - x‖ ^ 2
  have hstep : ∀ k : ℕ,
      (β * (2 - β) / M_g ^ 2) *
          (max (g (ω (k + 1)) (feasIter Y g subgradSel d₀ β v₀ ω k)) 0) ^ 2 ≤
        f k - f (k + 1) := fun k ↦ by
    have hk := feasIter_step_norm_sq_le hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd
      (a := ω (k + 1)) (feasIter_mem ⟨x, hxY⟩ hYcl hYconv g subgradSel d₀ β hv₀ ω k) hx
    have hsucc : f (k + 1) = ‖feasStep Y g subgradSel d₀ β (ω (k + 1))
        (feasIter Y g subgradSel d₀ β v₀ ω k) - x‖ ^ 2 := by dsimp [f]; rw [feasIter_succ]
    dsimp [f]; linarith
  have hIcc : Finset.Icc 1 N = (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hm1, hmN⟩ ↦ ⟨m - 1, by omega, by omega⟩,
      fun ⟨i, hiN, hm⟩ ↦ by subst hm; exact ⟨Nat.succ_pos i, hiN⟩⟩
  have hsum :
      (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 N,
          (max (g (ω i) (feasIter Y g subgradSel d₀ β v₀ ω (i - 1))) 0) ^ 2 ≤ f 0 - f N := by
    rw [Finset.mul_sum, hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_one]
    exact (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq (Finset.sum_range_sub' f N)
  have hf0 : f 0 = ‖v₀ - x‖ ^ 2 := by simp [f, feasIter_zero]
  have hfN : f N = ‖feasIter Y g subgradSel d₀ β v₀ ω N - x‖ ^ 2 := rfl
  linarith

/-- **Pathwise feasibility decrease (`\label{thm_inf_updates}`, part 1):** for every `s : Ω`,
`x ∈ S`, and `N : ℕ`,
`‖z_N(s) - x‖^2 ≤ ‖v(s) - x‖^2 - (β * (2 - β) / M_g^2) * ∑_{i=1}^N (g^+_{ω_i(s)}(z_{i-1}(s)))^2`.
-/
theorem thm_inf_updates_pathwise {Ω : Type*} {Y : Set H} (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    {v : Ω → H} (hv_mem : ∀ s, v s ∈ Y) (ω : ℕ → Ω → α) {x : H} (hx : x ∈ feasibleSet Y g)
    (N : ℕ) (s : Ω) :
    ‖feasIter Y g subgradSel d₀ β (v s) (fun i ↦ ω i s) N - x‖ ^ 2 ≤
      ‖v s - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 N,
        (max (g (ω i s) (feasIter Y g subgradSel d₀ β (v s) (fun i ↦ ω i s) (i - 1))) 0) ^ 2 :=
  feasIter_norm_sq_le hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd (hv_mem s) hx
    (fun i ↦ ω i s) N

section ConditionalUpdates

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_feasIter_infDist_sq {Y : Set H} (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β : ℝ) {D : ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hm₀ : m₀ ≤ mΩ) {v : Ω → H} (hv_meas : Measurable[m₀] v) (hv_mem : ∀ s, v s ∈ Y)
    {ω : ℕ → Ω → α} {N : ℕ} (hω_meas : ∀ i ∈ Finset.Icc 1 N, Measurable (ω i))
    {k : ℕ} (hk : k ≤ N) :
    Integrable (fun s ↦ Metric.infDist
      (feasIter Y g subgradSel d₀ β (v s) (fun j ↦ ω j s) k) (feasibleSet Y g) ^ 2) P :=
  integrable_infDist_sq_of_mem hSne (feasibleSet_subset_base Y g) hdiam
    (measurable_feasIter hm₀ d₀ β hg_meas hsel_meas hv_meas
      fun j hj1 hjk ↦ hω_meas j (Finset.mem_Icc.mpr ⟨hj1, hjk.trans hk⟩))
    (ae_of_all P fun s ↦ feasIter_mem (hSne.mono (feasibleSet_subset_base Y g)) hYcl hYconv
      g subgradSel d₀ β (hv_mem s) (fun j ↦ ω j s) k)

private lemma condExp_infDist_sq_le_of_indep {Y : Set H} (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β : ℝ)
    {M_g D c : ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hm₀ : m₀ ≤ mΩ) {v : Ω → H} (hv_meas : Measurable[m₀] v) (hv_mem : ∀ s, v s ∈ Y)
    {ω : ℕ → Ω → α} {N : ℕ} (hω_meas : ∀ i ∈ Finset.Icc 1 N, Measurable (ω i))
    (hω_indep : ∀ i ∈ Finset.Icc 1 N, Indep (mα.comap (ω i)) (feasFilt m₀ ω (i - 1)) P)
    (hc_reg : ∀ i ∈ Finset.Icc 1 N, ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω i s) x) 0) ^ 2 ∂P)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    let z : ℕ → Ω → H := fun k s ↦ feasIter Y g subgradSel d₀ β (v s) (fun j ↦ ω j s) k
    P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 | m₀] ≤ᵐ[P]
      c • P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] := by
  intro z
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hi_bounds := Finset.mem_Icc.mp hi
  have hfilt_le : feasFilt m₀ ω (i - 1) ≤ mΩ :=
    feasFilt_le hm₀ fun j hj1 hji ↦ hω_meas j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
  have hz_filt : Measurable[feasFilt m₀ ω (i - 1)] (z (i - 1)) :=
    measurable_feasIter_filt d₀ β hg_meas hsel_meas hv_meas ω (i - 1)
  have hz_meas : Measurable (z (i - 1)) := hz_filt.mono hfilt_le le_rfl
  have hz_mem : ∀ s, z (i - 1) s ∈ Y := fun s ↦
    feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem s) (fun j ↦ ω j s) (i - 1)
  have h_inf_int := integrable_feasIter_infDist_sq (P := P) hYcl hYconv d₀ β hg_meas hsel_meas hSne
    hdiam hm₀ hv_meas hv_mem hω_meas (by omega : i - 1 ≤ N)
  have h_max_int := integrable_max_g_sq hdiam hg_meas hgcont hgconv hsel hMg_pos hbd hSne
    (hω_meas i hi) hz_meas (ae_of_all P hz_mem)
  let f : H × α → ℝ := fun p ↦ (max (g p.2 p.1) 0) ^ 2
  have hf_meas : StronglyMeasurable f :=
    (((hg_meas.comp measurable_swap).max measurable_const).pow_const 2).stronglyMeasurable
  have hfreeze := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hfilt_le hz_filt (hω_meas i hi) (hω_indep i hi) hf_meas h_max_int
  have hreg_ae : (fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2) ≤ᵐ[P]
      c • P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | feasFilt m₀ ω (i - 1)] := by
    filter_upwards [hfreeze] with s hs
    have hmap : ∫ a, f (z (i - 1) s, a) ∂(P.map (ω i)) =
        ∫ s', (max (g (ω i s') (z (i - 1) s)) 0) ^ 2 ∂P := by
      have ha_meas : AEStronglyMeasurable (fun a ↦ f (z (i - 1) s, a)) (P.map (ω i)) :=
        (((hg_meas.comp (measurable_id.prodMk measurable_const)).max
          measurable_const).pow_const 2).stronglyMeasurable.aestronglyMeasurable
      exact integral_map (hω_meas i hi).aemeasurable ha_meas
    have hbound := hc_reg i hi (z (i - 1) s) (hz_mem s)
    rwa [← hmap, ← hs] at hbound
  have hcond_mono := condExp_mono (m := m₀) h_inf_int (integrable_condExp.smul c) hreg_ae
  have hsmul := condExp_smul (μ := P) c
    (P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | feasFilt m₀ ω (i - 1)]) m₀
  have htower := condExp_condExp_of_le (μ := P)
    (feasFilt_zero m₀ ω ▸ feasFilt_mono m₀ ω (Nat.zero_le (i - 1)))
    hfilt_le (f := fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2)
  filter_upwards [hcond_mono, hsmul, htower] with s hs1 hs2 hs3
  calc P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 | m₀] s
      ≤ P[c • P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 |
          feasFilt m₀ ω (i - 1)] | m₀] s := hs1
    _ = c * P[P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 |
          feasFilt m₀ ω (i - 1)] | m₀] s := hs2
    _ = c * P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s := by rw [hs3]

private lemma condExp_infDist_sq_step_contraction {Y : Set H} (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hm₀ : m₀ ≤ mΩ) {v : Ω → H} (hv_meas : Measurable[m₀] v) (hv_mem : ∀ s, v s ∈ Y)
    {ω : ℕ → Ω → α} {N : ℕ} (hω_meas : ∀ i ∈ Finset.Icc 1 N, Measurable (ω i))
    (hω_indep : ∀ i ∈ Finset.Icc 1 N, Indep (mα.comap (ω i)) (feasFilt m₀ ω (i - 1)) P)
    (hc_pos : 0 < c)
    (hc_reg : ∀ i ∈ Finset.Icc 1 N, ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω i s) x) 0) ^ 2 ∂P)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    let z : ℕ → Ω → H := fun k s ↦ feasIter Y g subgradSel d₀ β (v s) (fun j ↦ ω j s) k
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    P[fun s ↦ Metric.infDist (z i s) (feasibleSet Y g) ^ 2 | m₀] ≤ᵐ[P]
      (1 - q) • P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 | m₀] := by
  intro z q
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hi_bounds := Finset.mem_Icc.mp hi
  have hz_prev_meas : Measurable (z (i - 1)) :=
    measurable_feasIter hm₀ d₀ β hg_meas hsel_meas hv_meas
      fun j hj1 hji ↦ hω_meas j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
  have hz_prev_mem : ∀ s, z (i - 1) s ∈ Y := fun s ↦
    feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem s) (fun j ↦ ω j s) (i - 1)
  have h_inf_prev := integrable_feasIter_infDist_sq (P := P) hYcl hYconv d₀ β hg_meas hsel_meas hSne
    hdiam hm₀ hv_meas hv_mem hω_meas (by omega : i - 1 ≤ N)
  have h_inf_curr := integrable_feasIter_infDist_sq (P := P) hYcl hYconv d₀ β hg_meas hsel_meas hSne
    hdiam hm₀ hv_meas hv_mem hω_meas hi_bounds.2
  have h_max_int := integrable_max_g_sq hdiam hg_meas hgcont hgconv hsel hMg_pos hbd hSne
    (hω_meas i hi) hz_prev_meas (ae_of_all P hz_prev_mem)
  have hpath : ∀ s : Ω,
      Metric.infDist (z i s) (feasibleSet Y g) ^ 2 ≤
        Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 -
          (β * (2 - β) / M_g ^ 2) * (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 := fun s ↦ by
    set xp := Optimization.metricProj (feasibleSet Y g) (z (i - 1) s)
    have hxp_mem := Optimization.metricProj_mem hSne hScl hSconv (z (i - 1) s)
    have hprev_eq := infDist_sq_eq_norm_sub_metricProj_sq hSne hScl hSconv (z (i - 1) s)
    have hcurr_le : Metric.infDist (z i s) (feasibleSet Y g) ^ 2 ≤ ‖z i s - xp‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg
        (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxp_mem) 2
    have hstep := feasIter_step_norm_sq_le hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd
      (a := ω i s) (hz_prev_mem s) hxp_mem
    have hzi_eq : z i s = feasStep Y g subgradSel d₀ β (ω i s) (z (i - 1) s) := by
      have hi1 : i - 1 + 1 = i := by omega
      change feasIter Y g subgradSel d₀ β (v s) (fun j ↦ ω j s) i = _
      conv_lhs => rw [← hi1, feasIter_succ, hi1]
    rw [hzi_eq]
    rw [hzi_eq] at hcurr_le
    linarith
  have hmono := condExp_mono (m := m₀) h_inf_curr (h_inf_prev.sub (h_max_int.const_mul _))
    (ae_of_all P hpath)
  have hsub := condExp_sub h_inf_prev (h_max_int.const_mul (β * (2 - β) / M_g ^ 2)) m₀
  have hsmul := condExp_smul (μ := P) (β * (2 - β) / M_g ^ 2)
    (fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2) m₀
  have hreg := condExp_infDist_sq_le_of_indep hYcl hYconv d₀ β hg_meas hsel_meas hgcont hgconv hsel
    hMg_pos hbd hSne hdiam hm₀ hv_meas hv_mem hω_meas hω_indep hc_reg hi
  have hcoeff_nn : 0 ≤ β * (2 - β) / M_g ^ 2 :=
    div_nonneg (mul_nonneg hβ₀.le (sub_nonneg.mpr hβ₂.le)) (sq_nonneg M_g)
  filter_upwards [hmono, hsub, hsmul, hreg] with s hm hs hsm hr
  change P[fun s ↦ Metric.infDist (z i s) (feasibleSet Y g) ^ 2 | m₀] s ≤
    (1 - q) * P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 | m₀] s
  have hsub_eval :
      P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 -
          (β * (2 - β) / M_g ^ 2) * (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s =
        P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 | m₀] s -
          (β * (2 - β) / M_g ^ 2) * P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s := by
    have hsub' : P[(fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2) -
        ((β * (2 - β) / M_g ^ 2) • fun s ↦ max (g (ω i s) (z (i - 1) s)) 0 ^ 2) | m₀] s =
        P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 | m₀] s -
        P[(β * (2 - β) / M_g ^ 2) • fun s ↦ max (g (ω i s) (z (i - 1) s)) 0 ^ 2 | m₀] s := hs
    rw [show (fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 -
        (β * (2 - β) / M_g ^ 2) * (max (g (ω i s) (z (i - 1) s)) 0) ^ 2) =
        (fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2) -
        ((β * (2 - β) / M_g ^ 2) • fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2) from rfl]
    change P[_ | m₀] s = _
    rw [hsub', hsm]; rfl
  have hr_div : (1 / c) * P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 | m₀] s ≤
      P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s := by
    rw [one_div]; exact (inv_mul_le_iff₀ hc_pos).mpr hr
  have hmul_q := mul_le_mul_of_nonneg_left hr_div hcoeff_nn
  have hq_id : (β * (2 - β) / M_g ^ 2) * (1 / c) = q := by dsimp [q]; ring
  rw [← mul_assoc, hq_id] at hmul_q
  change P[fun s ↦ Metric.infDist (z i s) (feasibleSet Y g) ^ 2 | m₀] s ≤
    P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 -
      (β * (2 - β) / M_g ^ 2) * (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s at hm
  rw [hsub_eval] at hm
  linarith

private lemma condExp_infDist_sq_iter_contraction {Y : Set H} (hYcl : IsClosed Y)
    (hYconv : Convex ℝ Y) {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hm₀ : m₀ ≤ mΩ) {v : Ω → H} (hv_meas : Measurable[m₀] v) (hv_mem : ∀ s, v s ∈ Y)
    {ω : ℕ → Ω → α} {N : ℕ} (hω_meas : ∀ i ∈ Finset.Icc 1 N, Measurable (ω i))
    (hω_indep : ∀ i ∈ Finset.Icc 1 N, Indep (mα.comap (ω i)) (feasFilt m₀ ω (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ i ∈ Finset.Icc 1 N, ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω i s) x) 0) ^ 2 ∂P)
    (m d : ℕ) (hmd : m + d ≤ N) :
    let z : ℕ → Ω → H := fun k s ↦ feasIter Y g subgradSel d₀ β (v s) (fun j ↦ ω j s) k
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    P[fun s ↦ Metric.infDist (z (m + d) s) (feasibleSet Y g) ^ 2 | m₀] ≤ᵐ[P]
      (1 - q) ^ d • P[fun s ↦ Metric.infDist (z m s) (feasibleSet Y g) ^ 2 | m₀] := by
  intro z q
  have h1q_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq_lt.le
  induction d with
  | zero => simp only [Nat.add_zero, pow_zero, one_smul]; exact EventuallyLE.rfl
  | succ k ih =>
      have h_ih := ih (by omega)
      have hstep := condExp_infDist_sq_step_contraction hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
        hgcont hgconv hsel hMg_pos hbd hSne hdiam hm₀ hv_meas hv_mem hω_meas hω_indep hc_pos hc_reg
        (i := m + k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [Nat.add_sub_cancel] at hstep
      filter_upwards [hstep, h_ih] with s hs1 hs2
      change P[fun s ↦ Metric.infDist (z (m + (k + 1)) s) (feasibleSet Y g) ^ 2 | m₀] s ≤
        (1 - q) ^ (k + 1) * P[fun s ↦ Metric.infDist (z m s) (feasibleSet Y g) ^ 2 | m₀] s
      calc P[fun s ↦ Metric.infDist (z (m + (k + 1)) s) (feasibleSet Y g) ^ 2 | m₀] s
          ≤ (1 - q) * P[fun s ↦ Metric.infDist (z (m + k) s) (feasibleSet Y g) ^ 2 | m₀] s :=
            hs1
        _ ≤ (1 - q) *
            ((1 - q) ^ k * P[fun s ↦ Metric.infDist (z m s) (feasibleSet Y g) ^ 2 | m₀] s) :=
            mul_le_mul_of_nonneg_left hs2 h1q_nn
        _ = (1 - q) ^ (k + 1) *
            P[fun s ↦ Metric.infDist (z m s) (feasibleSet Y g) ^ 2 | m₀] s := by
            rw [pow_succ']; ring

private lemma sum_q_inv_one_sub_pow (q : ℝ) (hq : q < 1) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, q * (1 - q)⁻¹ ^ (N - i + 1) = (1 - q)⁻¹ ^ N - 1 := by
  have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq).ne'
  have hqr : q * (1 - q)⁻¹ = (1 - q)⁻¹ - 1 := by field_simp [h1q_ne]; ring
  induction N with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
      have hsplit : ∑ i ∈ Finset.Icc 1 k, q * (1 - q)⁻¹ ^ (k + 1 - i + 1) =
          (1 - q)⁻¹ * ∑ i ∈ Finset.Icc 1 k, q * (1 - q)⁻¹ ^ (k - i + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
        rw [show k + 1 - i + 1 = (k - i + 1) + 1 by omega, pow_succ']; ring
      have hlast : q * (1 - q)⁻¹ ^ (k + 1 - (k + 1) + 1) = (1 - q)⁻¹ - 1 := by
        rw [Nat.sub_self, zero_add, pow_one, hqr]
      rw [hsplit, hlast, ih, pow_succ']; ring

/-- **Conditional feasibility decrease (`\label{thm_inf_updates}`, part 2):**
`((1 - q)⁻¹ ^ N - 1) • P[dist(z_N, S)^2 | m₀] ≤ᵐ[P]`
`(β * (2 - β) / M_g^2) • ∑_{i=1}^N P[(g^+_{ω_i}(z_{i-1}))^2 | m₀]`.
-/
theorem thm_inf_updates_condExp_sum {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hm₀ : m₀ ≤ mΩ) {v : Ω → H} (hv_meas : Measurable[m₀] v) (hv_mem : ∀ s, v s ∈ Y)
    {ω : ℕ → Ω → α} {N : ℕ} (hω_meas : ∀ i ∈ Finset.Icc 1 N, Measurable (ω i))
    (hω_indep : ∀ i ∈ Finset.Icc 1 N, Indep (mα.comap (ω i)) (feasFilt m₀ ω (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ i ∈ Finset.Icc 1 N, ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω i s) x) 0) ^ 2 ∂P) :
    let z : ℕ → Ω → H := fun k s ↦ feasIter Y g subgradSel d₀ β (v s) (fun j ↦ ω j s) k
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    ((1 - q)⁻¹ ^ N - 1) • P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] ≤ᵐ[P]
      (β * (2 - β) / M_g ^ 2) • ∑ i ∈ Finset.Icc 1 N,
        P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] := by
  intro z q
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have hterm : ∀ i : ℕ, ∀ᵐ s ∂P, i ∈ Finset.Icc 1 N →
      (q * (1 - q)⁻¹ ^ (N - i + 1)) *
          P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] s ≤
        (β * (2 - β) / M_g ^ 2) * P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 N
    · have hi_b := Finset.mem_Icc.mp hi
      have hcont := condExp_infDist_sq_iter_contraction hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
        hgcont hgconv hsel hMg_pos hbd hSne hdiam hm₀ hv_meas hv_mem hω_meas hω_indep hc_pos hq_lt
        hc_reg (i - 1) (N - i + 1) (by omega)
      have hreg := condExp_infDist_sq_le_of_indep hYcl hYconv d₀ β hg_meas hsel_meas hgcont hgconv
        hsel hMg_pos hbd hSne hdiam hm₀ hv_meas hv_mem hω_meas hω_indep hc_reg hi
      have hsum_idx : i - 1 + (N - i + 1) = N := by omega
      filter_upwards [hcont, hreg] with s h1 h2 _
      have h1' : P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] s ≤
          (1 - q) ^ (N - i + 1) *
            P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 | m₀] s := by
        simpa [hsum_idx] using h1
      have hinv : (1 - q)⁻¹ ^ (N - i + 1) *
            P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] s ≤
          P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 | m₀] s := by
        rw [inv_pow]
        exact (inv_mul_le_iff₀ (pow_pos h1q_pos _)).mpr h1'
      have h2' : P[fun s ↦ Metric.infDist (z (i - 1) s) (feasibleSet Y g) ^ 2 | m₀] s ≤
          c * P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s := h2
      have hmul := mul_le_mul_of_nonneg_left (hinv.trans h2') hq_pos.le
      have hqc : q * c = β * (2 - β) / M_g ^ 2 := by dsimp [q]; field_simp [hc_pos.ne']
      linarith [show q * (c * P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s) =
        (β * (2 - β) / M_g ^ 2) * P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s by
          rw [← mul_assoc, hqc]]
    · exact ae_of_all P fun _ hbad ↦ (hi hbad).elim
  filter_upwards [ae_all_iff.mpr hterm] with s hs
  change ((1 - q)⁻¹ ^ N - 1) *
      P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] s ≤
    (β * (2 - β) / M_g ^ 2) * (∑ i ∈ Finset.Icc 1 N,
      P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀]) s
  rw [Finset.sum_apply, ← sum_q_inv_one_sub_pow q hq_lt N, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ hs i hi

/-- **Conditional feasibility norm decrease (`\label{thm_inf_updates}`, part 3):**
`P[‖z_N - x‖^2 | m₀] ≤ᵐ[P] (fun s ↦ ‖v s - x‖^2) - ((1 - q)⁻¹ ^ N - 1) • P[dist(z_N, S)^2 | m₀]`
for all `x ∈ S`. -/
theorem thm_inf_updates_condExp_norm {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hm₀ : m₀ ≤ mΩ) {v : Ω → H} (hv_meas : Measurable[m₀] v) (hv_mem : ∀ s, v s ∈ Y)
    {ω : ℕ → Ω → α} {N : ℕ} (hω_meas : ∀ i ∈ Finset.Icc 1 N, Measurable (ω i))
    (hω_indep : ∀ i ∈ Finset.Icc 1 N, Indep (mα.comap (ω i)) (feasFilt m₀ ω (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ i ∈ Finset.Icc 1 N, ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω i s) x) 0) ^ 2 ∂P)
    {x : H} (hx : x ∈ feasibleSet Y g) :
    let z : ℕ → Ω → H := fun k s ↦ feasIter Y g subgradSel d₀ β (v s) (fun j ↦ ω j s) k
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    P[fun s ↦ ‖z N s - x‖ ^ 2 | m₀] ≤ᵐ[P]
      (fun s ↦ ‖v s - x‖ ^ 2) -
        ((1 - q)⁻¹ ^ N - 1) • P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] := by
  intro z q
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
  have hzN_meas : Measurable (z N) :=
    measurable_feasIter hm₀ d₀ β hg_meas hsel_meas hv_meas
      fun j hj1 hjN ↦ hω_meas j (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
  have hzN_mem : ∀ s, z N s ∈ Y := fun s ↦
    feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem s) (fun j ↦ ω j s) N
  have h_zN_int := integrable_norm_sub_sq_of_mem hdiam hxY hzN_meas (ae_of_all P hzN_mem)
  have h_v_int := integrable_norm_sub_sq_of_mem hdiam hxY (hv_meas.mono hm₀ le_rfl)
    (ae_of_all P hv_mem)
  have h_g_int : ∀ i ∈ Finset.Icc 1 N,
      Integrable (fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2) P := fun i hi ↦ by
    have hi_b := Finset.mem_Icc.mp hi
    have hzp_meas : Measurable (z (i - 1)) :=
      measurable_feasIter hm₀ d₀ β hg_meas hsel_meas hv_meas
        fun j hj1 hji ↦ hω_meas j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
    exact integrable_max_g_sq hdiam hg_meas hgcont hgconv hsel hMg_pos hbd hSne (hω_meas i hi)
      hzp_meas (ae_of_all P fun s ↦
        feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem s) (fun j ↦ ω j s) (i - 1))
  have h_sum_int :
      Integrable (fun s ↦ ∑ i ∈ Finset.Icc 1 N, (max (g (ω i s) (z (i - 1) s)) 0) ^ 2) P :=
    MeasureTheory.integrable_finsetSum (Finset.Icc 1 N) h_g_int
  have hpath : ∀ s : Ω,
      ‖z N s - x‖ ^ 2 ≤ ‖v s - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) *
        ∑ i ∈ Finset.Icc 1 N, (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 := fun s ↦
    thm_inf_updates_pathwise hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hv_mem ω hx N s
  have hmono := condExp_mono (m := m₀) h_zN_int (h_v_int.sub (h_sum_int.const_mul _))
    (ae_of_all P hpath)
  have hsub := condExp_sub h_v_int (h_sum_int.const_mul (β * (2 - β) / M_g ^ 2)) m₀
  have hsmul := condExp_smul (μ := P) (β * (2 - β) / M_g ^ 2)
    (fun s ↦ ∑ i ∈ Finset.Icc 1 N, (max (g (ω i s) (z (i - 1) s)) 0) ^ 2) m₀
  have hfin : P[fun s ↦ ∑ i ∈ Finset.Icc 1 N, (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] =ᵐ[P]
      ∑ i ∈ Finset.Icc 1 N, P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] := by
    simpa only [Finset.sum_fn] using condExp_finsetSum h_g_int m₀
  have hv_strong : StronglyMeasurable[m₀] (fun s ↦ ‖v s - x‖ ^ 2) :=
    (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable.comp
      hv_meas).stronglyMeasurable
  have hv_ce := condExp_of_stronglyMeasurable hm₀ hv_strong h_v_int
  have hce_sum := thm_inf_updates_condExp_sum hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont
    hgconv hsel hMg_pos hbd hSne hdiam hm₀ hv_meas hv_mem hω_meas hω_indep hc_pos hq_lt hc_reg
  filter_upwards [hmono, hsub, hsmul, hfin, hce_sum] with s hm hs hsm hf hcs
  change P[fun s ↦ ‖z N s - x‖ ^ 2 | m₀] s ≤
    ‖v s - x‖ ^ 2 - ((1 - q)⁻¹ ^ N - 1) *
      P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] s
  have hsub_eval :
      P[fun s ↦ ‖v s - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) *
          ∑ i ∈ Finset.Icc 1 N, (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s =
        ‖v s - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) * (∑ i ∈ Finset.Icc 1 N,
          P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀]) s := by
    have hsub' : P[(fun s ↦ ‖v s - x‖ ^ 2) - ((β * (2 - β) / M_g ^ 2) •
        fun s ↦ ∑ i ∈ Finset.Icc 1 N, (max (g (ω i s) (z (i - 1) s)) 0) ^ 2) | m₀] s =
        P[fun s ↦ ‖v s - x‖ ^ 2 | m₀] s -
        P[(β * (2 - β) / M_g ^ 2) •
          fun s ↦ ∑ i ∈ Finset.Icc 1 N, (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s := hs
    rw [show (fun s ↦ ‖v s - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) *
        ∑ i ∈ Finset.Icc 1 N, (max (g (ω i s) (z (i - 1) s)) 0) ^ 2) =
        (fun s ↦ ‖v s - x‖ ^ 2) - ((β * (2 - β) / M_g ^ 2) •
        fun s ↦ ∑ i ∈ Finset.Icc 1 N, (max (g (ω i s) (z (i - 1) s)) 0) ^ 2) from rfl]
    change P[_ | m₀] s = _
    rw [hsub', hv_ce, hsm, Pi.smul_apply, smul_eq_mul, hf]
  change P[fun s ↦ ‖z N s - x‖ ^ 2 | m₀] s ≤
    P[fun s ↦ ‖v s - x‖ ^ 2 - (β * (2 - β) / M_g ^ 2) *
      ∑ i ∈ Finset.Icc 1 N, (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀] s at hm
  rw [hsub_eval] at hm
  have hcs' : ((1 - q)⁻¹ ^ N - 1) *
        P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] s ≤
      (β * (2 - β) / M_g ^ 2) * (∑ i ∈ Finset.Icc 1 N,
        P[fun s ↦ (max (g (ω i s) (z (i - 1) s)) 0) ^ 2 | m₀]) s := hcs
  linarith

/-- **Geometric conditional squared-distance decay (`\label{lem_inf_geom}`, part 1):**
`P[dist(z_N, S)^2 | m₀] ≤ᵐ[P] fun s ↦ (1 - q) ^ N * ‖v s - x‖ ^ 2` for every `x ∈ S`. -/
theorem lem_inf_geom_sq {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hm₀ : m₀ ≤ mΩ) {v : Ω → H} (hv_meas : Measurable[m₀] v) (hv_mem : ∀ s, v s ∈ Y)
    {ω : ℕ → Ω → α} {N : ℕ} (hω_meas : ∀ i ∈ Finset.Icc 1 N, Measurable (ω i))
    (hω_indep : ∀ i ∈ Finset.Icc 1 N, Indep (mα.comap (ω i)) (feasFilt m₀ ω (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ i ∈ Finset.Icc 1 N, ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω i s) x) 0) ^ 2 ∂P)
    {x : H} (hx : x ∈ feasibleSet Y g) :
    let z : ℕ → Ω → H := fun k s ↦ feasIter Y g subgradSel d₀ β (v s) (fun j ↦ ω j s) k
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] ≤ᵐ[P]
      fun s ↦ (1 - q) ^ N * ‖v s - x‖ ^ 2 := by
  intro z q
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
  have h_inf_int := integrable_feasIter_infDist_sq (P := P) hYcl hYconv d₀ β hg_meas hsel_meas hSne
    hdiam hm₀ hv_meas hv_mem hω_meas le_rfl
  have hzN_meas : Measurable (z N) :=
    measurable_feasIter hm₀ d₀ β hg_meas hsel_meas hv_meas
      fun j hj1 hjN ↦ hω_meas j (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
  have hzN_mem : ∀ s, z N s ∈ Y := fun s ↦
    feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem s) (fun j ↦ ω j s) N
  have h_zN_int := integrable_norm_sub_sq_of_mem hdiam hxY hzN_meas (ae_of_all P hzN_mem)
  have h_dist_le : ∀ s : Ω, Metric.infDist (z N s) (feasibleSet Y g) ^ 2 ≤ ‖z N s - x‖ ^ 2 :=
    fun s ↦ pow_le_pow_left₀ Metric.infDist_nonneg
      (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hx) 2
  have hce_mono := condExp_mono (m := m₀) h_inf_int h_zN_int (ae_of_all P h_dist_le)
  have hce_norm := thm_inf_updates_condExp_norm hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont
    hgconv hsel hMg_pos hbd hSne hdiam hm₀ hv_meas hv_mem hω_meas hω_indep hc_pos hq_lt hc_reg hx
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  filter_upwards [hce_mono, hce_norm] with s hm hn
  have hcomb : ((1 - q) ^ N)⁻¹ *
      P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] s ≤ ‖v s - x‖ ^ 2 := by
    have hn' : P[fun s ↦ ‖z N s - x‖ ^ 2 | m₀] s ≤ ‖v s - x‖ ^ 2 - ((1 - q)⁻¹ ^ N - 1) *
        P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] s := hn
    rw [← inv_pow]
    linarith [hm, hn']
  have hmul := mul_le_mul_of_nonneg_left hcomb (pow_pos h1q_pos N).le
  rwa [← mul_assoc, mul_inv_cancel₀ (pow_pos h1q_pos N).ne', one_mul] at hmul

/-- **Geometric conditional distance decay (`\label{lem_inf_geom}`, part 2):**
`P[dist(z_N, S) | m₀] ≤ᵐ[P] fun s ↦ (√(1 - q)) ^ N * ‖v s - x‖` for every `x ∈ S`. -/
theorem lem_inf_geom_dist {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hm₀ : m₀ ≤ mΩ) {v : Ω → H} (hv_meas : Measurable[m₀] v) (hv_mem : ∀ s, v s ∈ Y)
    {ω : ℕ → Ω → α} {N : ℕ} (hω_meas : ∀ i ∈ Finset.Icc 1 N, Measurable (ω i))
    (hω_indep : ∀ i ∈ Finset.Icc 1 N, Indep (mα.comap (ω i)) (feasFilt m₀ ω (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ i ∈ Finset.Icc 1 N, ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω i s) x) 0) ^ 2 ∂P)
    {x : H} (hx : x ∈ feasibleSet Y g) :
    let z : ℕ → Ω → H := fun k s ↦ feasIter Y g subgradSel d₀ β (v s) (fun j ↦ ω j s) k
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) | m₀] ≤ᵐ[P]
      fun s ↦ (Real.sqrt (1 - q)) ^ N * ‖v s - x‖ := by
  intro z q
  have h_dist_int := integrable_infDist_of_mem hSne (feasibleSet_subset_base Y g) hdiam
    (measurable_feasIter hm₀ d₀ β hg_meas hsel_meas hv_meas
      fun j hj1 hjN ↦ hω_meas j (Finset.mem_Icc.mpr ⟨hj1, hjN⟩))
    (ae_of_all P fun s ↦ feasIter_mem (hSne.mono (feasibleSet_subset_base Y g)) hYcl hYconv
      g subgradSel d₀ β (hv_mem s) (fun j ↦ ω j s) N)
  have h_sq_int := integrable_feasIter_infDist_sq (P := P) hYcl hYconv d₀ β hg_meas hsel_meas hSne
    hdiam hm₀ hv_meas hv_mem hω_meas le_rfl
  have h_jensen := (Even.convexOn_pow (by decide : Even 2)).map_condExp_le_univ hm₀
    (continuous_pow 2).lowerSemicontinuous h_dist_int h_sq_int
  have h_sq := lem_inf_geom_sq hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel hMg_pos
    hbd hSne hdiam hm₀ hv_meas hv_mem hω_meas hω_indep hc_pos hq_lt hc_reg hx
  have h1q_nn : 0 ≤ 1 - q := (sub_pos.mpr hq_lt).le
  filter_upwards [h_jensen, h_sq] with s hj hs
  have hsq_le : (P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) | m₀] s) ^ 2 ≤
      ((Real.sqrt (1 - q)) ^ N * ‖v s - x‖) ^ 2 := by
    calc (P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) | m₀] s) ^ 2
        ≤ P[fun s ↦ Metric.infDist (z N s) (feasibleSet Y g) ^ 2 | m₀] s := hj
      _ ≤ (1 - q) ^ N * ‖v s - x‖ ^ 2 := hs
      _ = ((Real.sqrt (1 - q)) ^ N * ‖v s - x‖) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul, Real.sq_sqrt h1q_nn]
  have hrhs_nn : 0 ≤ (Real.sqrt (1 - q)) ^ N * ‖v s - x‖ :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (norm_nonneg _)
  exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq (Real.sqrt_sq hrhs_nn)

private lemma integral_le_const_of_condExp_ae_le {f : Ω → ℝ} {m₀ : MeasurableSpace Ω}
    (hm₀ : m₀ ≤ mΩ) {C : ℝ} (hbound : P[f | m₀] ≤ᵐ[P] fun _ ↦ C) :
    ∫ s, f s ∂P ≤ C := by
  calc ∫ s, f s ∂P = ∫ s, P[f | m₀] s ∂P := (integral_condExp hm₀).symm
    _ ≤ ∫ _s : Ω, C ∂P := integral_mono_ae integrable_condExp (integrable_const _) hbound
    _ = C := by simp [integral_const]

/-- Unconditional geometric decay of the expected squared distance `𝔼[dist(z_N, S)^2]`. -/
theorem integral_infDist_sq_le {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hm₀ : m₀ ≤ mΩ) {v : Ω → H} (hv_meas : Measurable[m₀] v) (hv_mem : ∀ s, v s ∈ Y)
    {ω : ℕ → Ω → α} {N : ℕ} (hω_meas : ∀ i ∈ Finset.Icc 1 N, Measurable (ω i))
    (hω_indep : ∀ i ∈ Finset.Icc 1 N, Indep (mα.comap (ω i)) (feasFilt m₀ ω (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ i ∈ Finset.Icc 1 N, ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω i s) x) 0) ^ 2 ∂P) :
    let z : ℕ → Ω → H := fun k s ↦ feasIter Y g subgradSel d₀ β (v s) (fun j ↦ ω j s) k
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    ∫ s, Metric.infDist (z N s) (feasibleSet Y g) ^ 2 ∂P ≤ (1 - q) ^ N * D := by
  intro z q
  obtain ⟨x, hx⟩ := hSne
  have hsq := lem_inf_geom_sq hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel hMg_pos
    hbd ⟨x, hx⟩ hdiam hm₀ hv_meas hv_mem hω_meas hω_indep hc_pos hq_lt hc_reg hx
  have h1q_nn : 0 ≤ (1 - q) ^ N := pow_nonneg (sub_pos.mpr hq_lt).le N
  refine integral_le_const_of_condExp_ae_le hm₀ ?_
  filter_upwards [hsq] with s hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (hdiam (v s) (hv_mem s) x (feasibleSet_subset_base Y g hx)) h1q_nn)

/-- Unconditional geometric decay of the expected distance `𝔼[dist(z_N, S)]`. -/
theorem integral_infDist_le {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hm₀ : m₀ ≤ mΩ) {v : Ω → H} (hv_meas : Measurable[m₀] v) (hv_mem : ∀ s, v s ∈ Y)
    {ω : ℕ → Ω → α} {N : ℕ} (hω_meas : ∀ i ∈ Finset.Icc 1 N, Measurable (ω i))
    (hω_indep : ∀ i ∈ Finset.Icc 1 N, Indep (mα.comap (ω i)) (feasFilt m₀ ω (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ i ∈ Finset.Icc 1 N, ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω i s) x) 0) ^ 2 ∂P) :
    let z : ℕ → Ω → H := fun k s ↦ feasIter Y g subgradSel d₀ β (v s) (fun j ↦ ω j s) k
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    ∫ s, Metric.infDist (z N s) (feasibleSet Y g) ∂P ≤ (Real.sqrt (1 - q)) ^ N * Real.sqrt D := by
  intro z q
  obtain ⟨x, hx⟩ := hSne
  have hdist := lem_inf_geom_dist hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel
    hMg_pos hbd ⟨x, hx⟩ hdiam hm₀ hv_meas hv_mem hω_meas hω_indep hc_pos hq_lt hc_reg hx
  have h1q_nn : 0 ≤ (Real.sqrt (1 - q)) ^ N := pow_nonneg (Real.sqrt_nonneg _) N
  refine integral_le_const_of_condExp_ae_le hm₀ ?_
  filter_upwards [hdist] with s hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (norm_sub_le_sqrt_diam hdiam (hv_mem s) (feasibleSet_subset_base Y g hx)) h1q_nn)

end ConditionalUpdates

end FeasibilityUpdates

end

end Papers.arxiv_2509_12613
