module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2501_07379.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adaptive Mean-Trait ODE Well-Posedness and Stability

This module establishes global uniqueness, local-in-space Lipschitz regularity, global existence
with uniform lag barriers, dissipative exponential contraction, and uniform-on-compacts convergence
for the canonical adaptive mean-trait differential equations `IsApproxMeanTrait` and
`IsLimitingMeanTrait` in `arXiv:2501.07379`. All proofs hold under standard Lean axioms.

## Main results

* `approxMeanTrait_unique_on_Icc`, `IsApproxMeanTrait.eq_on_Ici`: finite-horizon and global
  uniqueness of `IsApproxMeanTrait` under local spatial Lipschitz continuity of `∂ₓm`.
* `lipschitzOnWith_deriv_mortality_of_polyGrowth`: local Lipschitz continuity of `x ↦ ∂ₓm(x, t)`
  on compact spatial balls from `HasMortalityRegularity` and `HasThirdDerivPolyGrowth`.
* `exists_isApproxMeanTrait_of_locallyConvex_drift`: global `[0, ∞)` existence of
  `IsApproxMeanTrait` preserving `HasUniformLagMargin` under local strict convexity and controlled
  optimum drift.
* `approxMeanTrait_sub_le_exp_of_locallyConvex`, `approxMeanTrait_sub_limiting_le_exp_on_Ici`,
  `tendstoUniformlyOn_approxMeanTrait`: dissipative exponential contraction and uniform-on-compacts
  convergence of `IsApproxMeanTrait` toward `IsLimitingMeanTrait`.

## Source correspondence

* Approximate and limiting mean-trait ODEs: `\label{eqn:approx_mean_trait}`, `\label{thm:IP_main}`.
-/

public section

namespace Papers.arxiv_2501_07379

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### Uniqueness, Global Existence, and Stability of `IsApproxMeanTrait` -/

/-- Uniqueness of solutions to `IsApproxMeanTrait m X z₀ Z` on `[0, T]` whenever `x ↦ ∂ₓm(x, t)`
is uniformly Lipschitz on compact spatial balls over `[0, T]`. -/
theorem approxMeanTrait_unique_on_Icc {T : ℝ}
    {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {z₀ : ℝ} {Z₁ Z₂ : ℝ → ℝ}
    (hX : ContinuousOn X (Icc 0 T))
    (hZ₁ : ContinuousOn Z₁ (Icc 0 T)) (hZ₂ : ContinuousOn Z₂ (Icc 0 T))
    (hZ₁_init : Z₁ 0 = z₀) (hZ₂_init : Z₂ 0 = z₀)
    (hZ₁_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt Z₁ (-deriv (fun x ↦ m x t) (Z₁ t - X t)) (Ici 0) t)
    (hZ₂_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt Z₂ (-deriv (fun x ↦ m x t) (Z₂ t - X t)) (Ici 0) t)
    (hlip : ∀ R > 0, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T,
      LipschitzOnWith K (fun x ↦ deriv (fun y ↦ m y t) x) (closedBall 0 R)) :
    ∀ t ∈ Icc 0 T, Z₁ t = Z₂ t := by
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_Icc.image_of_continuousOn (hZ₁.sub hX)).isBounded.subset_closedBall 0
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_Icc.image_of_continuousOn (hZ₂.sub hX)).isBounded.subset_closedBall 0
  let R : ℝ := max (max M₁ M₂) 0 + 1
  have hR_pos : 0 < R := by linarith [le_max_right (max M₁ M₂) 0]
  rcases hlip R hR_pos with ⟨K, hK⟩
  let v : ℝ → ℝ → ℝ := fun t z ↦ -deriv (fun y ↦ m y t) (z - X t)
  let s : ℝ → Set ℝ := fun t ↦ closedBall (X t) R
  have hv_lip : ∀ t ∈ Ico 0 T, LipschitzOnWith K (v t) (s t) := fun t ht ↦
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      have hx' : x - X t ∈ closedBall (0 : ℝ) R := by
        simpa [s, Metric.mem_closedBall, Real.dist_eq] using hx
      have hy' : y - X t ∈ closedBall (0 : ℝ) R := by
        simpa [s, Metric.mem_closedBall, Real.dist_eq] using hy
      have h1 := (hK t ⟨ht.1, ht.2.le⟩).dist_le_mul (x - X t) hx' (y - X t) hy'
      simpa [v, Real.dist_eq] using h1
  have hZ₁_mem : ∀ t ∈ Ico 0 T, Z₁ t ∈ s t := fun t ht ↦ by
    have h1 : |Z₁ t - X t| ≤ M₁ := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hM₁ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    have h2 : |Z₁ t - X t| ≤ R :=
      h1.trans ((le_max_left M₁ M₂).trans ((le_max_left _ 0).trans (by linarith)))
    simpa [s, Metric.mem_closedBall, Real.dist_eq] using h2
  have hZ₂_mem : ∀ t ∈ Ico 0 T, Z₂ t ∈ s t := fun t ht ↦ by
    have h1 : |Z₂ t - X t| ≤ M₂ := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hM₂ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    have h2 : |Z₂ t - X t| ≤ R :=
      h1.trans ((le_max_right M₁ M₂).trans ((le_max_left _ 0).trans (by linarith)))
    simpa [s, Metric.mem_closedBall, Real.dist_eq] using h2
  exact fun t ht ↦ ODE_solution_unique_of_mem_Icc_right hv_lip hZ₁
    (fun r hr ↦ (hZ₁_deriv r hr).mono (Ici_subset_Ici.mpr hr.1)) hZ₁_mem hZ₂
    (fun r hr ↦ (hZ₂_deriv r hr).mono (Ici_subset_Ici.mpr hr.1)) hZ₂_mem
    (hZ₁_init.trans hZ₂_init.symm) ht

/-- Global uniqueness of `IsApproxMeanTrait m X z₀ Z` on `[0, ∞)` under local-in-space Lipschitz
regularity of `∂ₓm` on compact time intervals. -/
theorem IsApproxMeanTrait.eq_on_Ici {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {z₀ : ℝ} {Z₁ Z₂ : ℝ → ℝ}
    (hZ₁ : IsApproxMeanTrait m X z₀ Z₁) (hZ₂ : IsApproxMeanTrait m X z₀ Z₂)
    (hX : ContinuousOn X (Ici 0))
    (hlip : ∀ T ≥ 0, ∀ R > 0, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T,
      LipschitzOnWith K (fun x ↦ deriv (fun y ↦ m y t) x) (closedBall 0 R)) :
    ∀ t ≥ 0, Z₁ t = Z₂ t := by
  rcases isApproxMeanTrait_iff.mp hZ₁ with ⟨h1_0, h1_c, h1_d⟩
  rcases isApproxMeanTrait_iff.mp hZ₂ with ⟨h2_0, h2_c, h2_d⟩
  intro t ht
  exact approxMeanTrait_unique_on_Icc (hX.mono Icc_subset_Ici_self)
    (h1_c.mono Icc_subset_Ici_self) (h2_c.mono Icc_subset_Ici_self) h1_0 h2_0
    (fun s hs ↦ h1_d s hs.1) (fun s hs ↦ h2_d s hs.1) (hlip t ht) t ⟨ht, le_rfl⟩

/-- Under `HasMortalityRegularity`, `HasThirdDerivPolyGrowth`, and a uniform `|∂ₓₓm(0, t)|` bound
on `[0, T]`, `x ↦ ∂ₓm(x, t)` is uniformly Lipschitz on every closed ball `closedBall 0 R` over
`t ∈ [0, T]`. -/
theorem lipschitzOnWith_deriv_mortality_of_polyGrowth {T : ℝ} {p : ℕ} {A_m M₂ : ℝ}
    {m : ℝ → ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hpoly : HasThirdDerivPolyGrowth p A_m m)
    (hM₂_nn : 0 ≤ M₂) (hM₂ : ∀ t ∈ Icc 0 T, |iteratedDeriv 2 (fun x ↦ m x t) 0| ≤ M₂)
    {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T,
      LipschitzOnWith K (fun x ↦ deriv (fun y ↦ m y t) x) (closedBall 0 R) := by
  rcases hasMortalityRegularity_iff.mp hreg with ⟨hC3, _, _⟩
  rcases hasThirdDerivPolyGrowth_iff.mp hpoly with ⟨_, hAm_pos, h3bd⟩
  let C : ℝ := M₂ + A_m * (1 + R ^ (p - 1)) * R
  let Cnn : ℝ≥0 := ⟨C, by positivity⟩
  refine ⟨Cnn, fun t ht ↦ ?_⟩
  have hC3t : ContDiff ℝ 3 (fun x ↦ m x t) := hC3 t ht.1
  have hdiff1 : Differentiable ℝ (fun x ↦ deriv (fun y ↦ m y t) x) := by
    simpa [iteratedDeriv_one] using hC3t.differentiable_iteratedDeriv 1 (by norm_num)
  have hdiff2 : Differentiable ℝ (fun x ↦ iteratedDeriv 2 (fun y ↦ m y t) x) :=
    hC3t.differentiable_iteratedDeriv 2 (by norm_num)
  have hderiv12 : ∀ x, deriv (fun z ↦ deriv (fun y ↦ m y t) z) x =
      iteratedDeriv 2 (fun y ↦ m y t) x := fun x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv23 : ∀ x, deriv (fun z ↦ iteratedDeriv 2 (fun y ↦ m y t) z) x =
      iteratedDeriv 3 (fun y ↦ m y t) x := fun x ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2)]
  refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hdiff1 x)
    (fun x hx ↦ ?_) (convex_closedBall 0 R)
  have hxR : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, hderiv12 x]
  let Bnn : ℝ≥0 := ⟨A_m * (1 + R ^ (p - 1)), by positivity⟩
  have hbd3 : ∀ z ∈ closedBall (0 : ℝ) R,
      ‖deriv (fun w ↦ iteratedDeriv 2 (fun y ↦ m y t) w) z‖₊ ≤ Bnn := fun z hz ↦ by
    have hzR : |z| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hz
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, hderiv23 z]
    change |iteratedDeriv 3 (fun y ↦ m y t) z| ≤ A_m * (1 + R ^ (p - 1))
    exact (h3bd t ht.1 z).trans (by gcongr)
  have hdist2 := (Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun z _ ↦ hdiff2 z) hbd3
    (convex_closedBall 0 R)).dist_le_mul x hx 0 (mem_closedBall_self hR.le)
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdist2
  have htri : |iteratedDeriv 2 (fun y ↦ m y t) x| ≤
      |iteratedDeriv 2 (fun y ↦ m y t) x - iteratedDeriv 2 (fun y ↦ m y t) 0| +
        |iteratedDeriv 2 (fun y ↦ m y t) 0| := by
    simpa only [sub_add_cancel] using abs_add_le
      (iteratedDeriv 2 (fun y ↦ m y t) x - iteratedDeriv 2 (fun y ↦ m y t) 0)
      (iteratedDeriv 2 (fun y ↦ m y t) 0)
  have hmul : A_m * (1 + R ^ (p - 1)) * |x| ≤ A_m * (1 + R ^ (p - 1)) * R :=
    mul_le_mul_of_nonneg_left hxR (by positivity)
  have hBcoe : (Bnn : ℝ) = A_m * (1 + R ^ (p - 1)) := rfl
  rw [hBcoe] at hdist2
  change |iteratedDeriv 2 (fun y ↦ m y t) x| ≤ C
  dsimp [C]
  linarith [hM₂ t ht]

/-- Picard-Lindelöf global existence on `[0, ∞)` for a time-dependent ODE `Z' t = f t (Z t)` whose
vector field `f` is continuous in `t`, globally Lipschitz on each `[0, n + 1]`, and uniformly
bounded on each `[0, n + 1] × ℝ`. -/
private theorem exists_global_ode_Ici_of_bounded_lipschitz
    {f : ℝ → ℝ → ℝ} (z₀ : ℝ)
    (hcont : ∀ x, ContinuousOn (fun t ↦ f t x) (Ici 0))
    (hlip : ∀ n : ℕ, ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) (n + 1 : ℕ), LipschitzWith K (f t))
    (hbd : ∀ n : ℕ, ∃ L : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) (n + 1 : ℕ), ∀ x, |f t x| ≤ L) :
    ∃ Z : ℝ → ℝ, Z 0 = z₀ ∧ ContinuousOn Z (Ici 0) ∧
      ∀ t ≥ 0, HasDerivWithinAt Z (f t (Z t)) (Ici 0) t := by
  have hstep : ∀ (n : ℕ) (x : ℝ),
      ∃ α : ℝ → ℝ, α (n : ℝ) = x ∧
        ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
          HasDerivWithinAt α (f t (α t)) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := by
    intro n x
    rcases hlip n with ⟨K, hK⟩
    rcases hbd n with ⟨L, hL⟩
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hsub : Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) :=
      Icc_subset_Icc_left (Nat.cast_nonneg n)
    have hpl : IsPicardLindelof f (tmin := (n : ℝ)) (tmax := ((n + 1 : ℕ) : ℝ))
        ⟨(n : ℝ), left_mem_Icc.mpr hn_le⟩ x L 0 L K :=
      { lipschitzOnWith := fun t ht ↦ (hK t (hsub ht)).lipschitzOnWith
        continuousOn := fun y _ ↦ (hcont y).mono (hsub.trans Icc_subset_Ici_self)
        norm_le := fun t ht y _ ↦ by simpa [Real.norm_eq_abs] using hL t (hsub ht) y
        mul_max_le := by simp }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose stepFun hstep_init hstep_deriv using hstep
  let val : ℕ → ℝ := Nat.rec z₀ (fun n x ↦ stepFun n x ((n + 1 : ℕ) : ℝ))
  let Z : ℝ → ℝ := fun t ↦ stepFun ⌊t⌋₊ (val ⌊t⌋₊) t
  have hZ_on_cell : ∀ n : ℕ, ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      Z t = stepFun n (val n) t := by
    intro n t ht
    by_cases hlt : t < ((n + 1 : ℕ) : ℝ)
    · have hfl : ⌊t⌋₊ = n := Nat.floor_eq_iff (Nat.cast_nonneg n |>.trans ht.1) |>.mpr
        ⟨ht.1, by simpa [Nat.cast_add, Nat.cast_one] using hlt⟩
      dsimp [Z]; rw [hfl]
    · have heq : t = ((n + 1 : ℕ) : ℝ) := le_antisymm ht.2 (not_lt.mp hlt)
      subst heq
      dsimp [Z]
      rw [Nat.floor_natCast (n + 1), hstep_init (n + 1) (val (n + 1))]
  have hZ_zero : Z 0 = z₀ := by
    rw [hZ_on_cell 0 0 ⟨by simp, by norm_num⟩]
    simpa [val] using hstep_init 0 z₀
  have hZ_deriv_cell : ∀ n : ℕ, ∀ t ∈ Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivWithinAt Z (f t (Z t)) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) t := fun n t ht ↦ by
    have hd := hstep_deriv n (val n) t ht
    rw [← hZ_on_cell n t ht] at hd
    exact hd.congr (fun s hs ↦ hZ_on_cell n s hs) (hZ_on_cell n t ht)
  have hZ_deriv_Ici : ∀ t ≥ 0, HasDerivWithinAt Z (f t (Z t)) (Ici 0) t := by
    intro t ht
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
    have ht_lt : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
    have hcell : HasDerivWithinAt Z (f t (Z t)) (Icc (⌊t⌋₊ : ℝ) ((⌊t⌋₊ + 1 : ℕ) : ℝ)) t :=
      hZ_deriv_cell ⌊t⌋₊ t ⟨hfl_le, ht_lt.le⟩
    by_cases hgt : (⌊t⌋₊ : ℝ) < t
    · exact (hcell.hasDerivAt (Icc_mem_nhds hgt ht_lt)).hasDerivWithinAt
    · have heq : t = (⌊t⌋₊ : ℝ) := le_antisymm (not_lt.mp hgt) hfl_le
      generalize hfl_eq : ⌊t⌋₊ = n at hcell heq
      cases n with
      | zero =>
        rw [heq, Nat.cast_zero] at hcell ⊢
        exact hcell.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num))
      | succ m =>
        have hleft := hZ_deriv_cell m t ⟨by
          have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          linarith, le_of_eq heq⟩
        have hright_nhds : Icc ((m + 1 : ℕ) : ℝ) (((m + 1) + 1 : ℕ) : ℝ) ∈ 𝓝[≥] t := by
          rw [heq]; exact Icc_mem_nhdsGE (by push_cast; linarith)
        have hleft_nhds : Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ∈ 𝓝[≤] t := by
          rw [heq]; exact Icc_mem_nhdsLE (by push_cast; linarith)
        have hcomb := (hleft.mono_of_mem_nhdsWithin hleft_nhds).union
          (hcell.mono_of_mem_nhdsWithin hright_nhds)
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at hcomb
        exact hcomb.hasDerivWithinAt
  exact ⟨Z, hZ_zero, fun t ht ↦ (hZ_deriv_Ici t ht).continuousWithinAt, hZ_deriv_Ici⟩

/-- Strong monotonicity of `y ↦ ∂ₓm(y, t)` on `(-L, L)` under `IsMortalityLocallyConvex`. -/
private theorem sub_mul_deriv_sub_deriv_ge_of_locallyConvex
    {L A₀ : ℝ} {m : ℝ → ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hconv : IsMortalityLocallyConvex L A₀ m)
    {t : ℝ} (ht : 0 ≤ t) {x y : ℝ} (hx : x ∈ Ioo (-L) L) (hy : y ∈ Ioo (-L) L) :
    A₀ * (x - y) ^ 2 ≤ (x - y) * (deriv (fun w ↦ m w t) x - deriv (fun w ↦ m w t) y) := by
  have hC3t : ContDiff ℝ 3 (fun w ↦ m w t) := (hasMortalityRegularity_iff.mp hreg).1 t ht
  have hm''_ge := (isMortalityLocallyConvex_iff.mp hconv).2.2.2 t ht
  have hdiff1 : Differentiable ℝ (fun w ↦ deriv (fun u ↦ m u t) w) := by
    simpa [iteratedDeriv_one] using hC3t.differentiable_iteratedDeriv 1 (by norm_num)
  have hderiv12 : ∀ w, deriv (fun z ↦ deriv (fun u ↦ m u t) z) w =
      iteratedDeriv 2 (fun u ↦ m u t) w := fun w ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun w ↦ deriv (fun u ↦ m u t) w)
      (fun w ↦ iteratedDeriv 2 (fun u ↦ m u t) w) hlt hdiff1.continuous.continuousOn
      (fun w _ ↦ (hdiff1 w).hasDerivAt.congr_deriv (hderiv12 w))
    have hge : A₀ ≤ (deriv (fun u ↦ m u t) y - deriv (fun u ↦ m u t) x) / (y - x) := by
      rw [← hslope]; exact hm''_ge c ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
    have hmul : A₀ * (y - x) ≤ deriv (fun u ↦ m u t) y - deriv (fun u ↦ m u t) x :=
      (le_div_iff₀ (sub_pos.mpr hlt)).mp hge
    nlinarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun w ↦ deriv (fun u ↦ m u t) w)
      (fun w ↦ iteratedDeriv 2 (fun u ↦ m u t) w) hgt hdiff1.continuous.continuousOn
      (fun w _ ↦ (hdiff1 w).hasDerivAt.congr_deriv (hderiv12 w))
    have hge : A₀ ≤ (deriv (fun u ↦ m u t) x - deriv (fun u ↦ m u t) y) / (x - y) := by
      rw [← hslope]; exact hm''_ge c ⟨hy.1.trans hc.1, hc.2.trans hx.2⟩
    have hmul : A₀ * (x - y) ≤ deriv (fun u ↦ m u t) x - deriv (fun u ↦ m u t) y :=
      (le_div_iff₀ (sub_pos.mpr hgt)).mp hge
    nlinarith

/-- Global existence of a solution `Z : ℝ → ℝ` to `IsApproxMeanTrait m X z₀ Z` on `[0, ∞)`
satisfying `HasUniformLagMargin L γ Z X`, whenever `m` is locally strictly convex on `(-L, L)`,
`∂ₓm` is locally Lipschitz in `x`, `|z₀ - X 0| ≤ L - γ`, and the drift `|X' t| ≤ A₀ * (L - γ)`
preserves the lag barrier `[-L + γ, L - γ]`. -/
theorem exists_isApproxMeanTrait_of_locallyConvex_drift
    {L A₀ γ : ℝ} {m : ℝ → ℝ → ℝ} {X X' : ℝ → ℝ} {z₀ : ℝ}
    (hreg : HasMortalityRegularity m)
    (hconv : IsMortalityLocallyConvex L A₀ m)
    (hγ0 : 0 < γ) (hγL : γ < L)
    (hX_cont : ContinuousOn X (Ici 0))
    (hX_deriv : ∀ t ≥ 0, HasDerivWithinAt X (X' t) (Ici 0) t)
    (hX'_bd : ∀ t ≥ 0, |X' t| ≤ A₀ * (L - γ))
    (hinit : |z₀ - X 0| ≤ L - γ)
    (hlip : ∀ T ≥ 0, ∀ R > 0, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T,
      LipschitzOnWith K (fun x ↦ deriv (fun y ↦ m y t) x) (closedBall 0 R)) :
    ∃ Z : ℝ → ℝ, IsApproxMeanTrait m X z₀ Z ∧ HasUniformLagMargin L γ Z X := by
  rcases hasMortalityRegularity_iff.mp hreg with ⟨_, _, hdm_cont⟩
  rcases isMortalityLocallyConvex_iff.mp hconv with ⟨hL_pos, hA₀_pos, hm'_zero, _⟩
  let R₀ : ℝ := L - γ / 2
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith
  have hR₀_lt : R₀ < L := by dsimp [R₀]; linarith
  have hR₀_gt : L - γ < R₀ := by dsimp [R₀]; linarith
  let proj : ℝ → ℝ := fun y ↦ max (-R₀) (min R₀ y)
  have hproj_cont : Continuous proj := continuous_const.max (continuous_const.min continuous_id)
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, proj]
    have h1 : |min R₀ x - min R₀ y| ≤ |x - y| := by
      simpa [Real.dist_eq] using (LipschitzWith.id.const_min R₀).dist_le_mul x y
    have h2 : |max (-R₀) (min R₀ x) - max (-R₀) (min R₀ y)| ≤ |min R₀ x - min R₀ y| := by
      simpa [Real.dist_eq] using
        (LipschitzWith.id.const_max (-R₀)).dist_le_mul (min R₀ x) (min R₀ y)
    exact h2.trans h1
  have hproj_mem : ∀ y, proj y ∈ Icc (-R₀) R₀ := fun y ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hproj_eq : ∀ y, |y| ≤ R₀ → proj y = y := fun y hy ↦ by
    have h1 := abs_le.mp hy
    dsimp [proj]; rw [min_eq_right h1.2, max_eq_right h1.1]
  let f : ℝ → ℝ → ℝ := fun t z ↦ -deriv (fun y ↦ m y t) (proj (z - X t))
  have hf_cont : ∀ z, ContinuousOn (fun t ↦ f t z) (Ici 0) := fun z ↦
    (hdm_cont.comp ((hproj_cont.comp_continuousOn (continuousOn_const.sub hX_cont)).prodMk
      continuousOn_id) (fun t ht ↦ ⟨trivial, ht⟩)).neg
  have hf_lip : ∀ n : ℕ, ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) (n + 1 : ℕ), LipschitzWith K (f t) := by
    intro n
    rcases hlip ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) R₀ hR₀_pos with ⟨K, hK⟩
    refine ⟨K, fun t ht ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have hx : proj (x - X t) ∈ closedBall (0 : ℝ) R₀ := by
      simpa [Metric.mem_closedBall, Real.dist_eq, abs_le] using hproj_mem (x - X t)
    have hy : proj (y - X t) ∈ closedBall (0 : ℝ) R₀ := by
      simpa [Metric.mem_closedBall, Real.dist_eq, abs_le] using hproj_mem (y - X t)
    have h1 := (hK t ht).dist_le_mul _ hx _ hy
    have h2 : dist (proj (x - X t)) (proj (y - X t)) ≤ dist x y := by
      simpa [Real.dist_eq] using hproj_lip.dist_le_mul (x - X t) (y - X t)
    rw [show dist (f t x) (f t y) =
      dist (deriv (fun w ↦ m w t) (proj (x - X t))) (deriv (fun w ↦ m w t) (proj (y - X t)))
      by simp [f, Real.dist_eq]]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  have hf_bd : ∀ n : ℕ, ∃ M : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) (n + 1 : ℕ), ∀ x, |f t x| ≤ M := by
    intro n
    have hsub : Icc (-R₀) R₀ ×ˢ Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ univ ×ˢ Ici 0 :=
      Set.prod_mono (subset_univ _) Icc_subset_Ici_self
    obtain ⟨M, hM⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hdm_cont.mono hsub)).isBounded.subset_closedBall 0
    refine ⟨⟨max M 0, le_max_right _ _⟩, fun t ht x ↦ ?_⟩
    have h1 : |deriv (fun y ↦ m y t) (proj (x - X t))| ≤ M := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using
        hM ⟨(proj (x - X t), t), ⟨hproj_mem (x - X t), ht⟩, rfl⟩
    change |-deriv (fun y ↦ m y t) (proj (x - X t))| ≤ max M 0
    rw [abs_neg]
    exact h1.trans (le_max_left M 0)
  obtain ⟨Z, hZ_0, hZ_cont, hZ_deriv⟩ :=
    exists_global_ode_Ici_of_bounded_lipschitz z₀ hf_cont hf_lip hf_bd
  have hmono_deriv : ∀ t ≥ 0, ∀ y ∈ Icc (-R₀) R₀, A₀ * y ^ 2 ≤ y * deriv (fun w ↦ m w t) y := by
    intro t ht y hy
    simpa [hm'_zero t ht] using sub_mul_deriv_sub_deriv_ge_of_locallyConvex hreg hconv ht
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨by linarith, hL_pos⟩
  have hY_bound : ∀ t ≥ 0, |Z t - X t| ≤ L - γ := by
    intro t ht
    by_contra hgt
    push Not at hgt
    let Y : ℝ → ℝ := fun s ↦ Z s - X s
    let g : ℝ → ℝ := fun s ↦ (Y s) ^ 2
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      ((hZ_cont.sub hX_cont).mono Icc_subset_Ici_self).pow 2
    let B : ℝ := (L - γ) ^ 2
    have hB_lt : B < g t := by
      dsimp [B, g, Y]; rw [← sq_abs (Z t - X t)]; exact sq_lt_sq' (by linarith) hgt
    let S : Set ℝ := {s ∈ Icc 0 t | g s ≤ B}
    have h0S : 0 ∈ S := ⟨⟨le_rfl, ht⟩, by
      dsimp [g, Y, B]; rw [hZ_0, ← sq_abs (z₀ - X 0)]
      exact sq_le_sq' (by linarith [abs_nonneg (z₀ - X 0)]) hinit⟩
    have hS_bdd : BddAbove S := ⟨t, fun s hs ↦ hs.1.2⟩
    let t₀ : ℝ := sSup S
    have ht₀_ge : 0 ≤ t₀ := le_csSup hS_bdd h0S
    have ht₀_le : t₀ ≤ t := csSup_le ⟨0, h0S⟩ fun s hs ↦ hs.1.2
    have ht₀_mem : t₀ ∈ S :=
      (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem ⟨0, h0S⟩ hS_bdd
    have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_le fun heq ↦ by
      rw [← heq] at hB_lt; linarith [ht₀_mem.2]
    have hg_gt : ∀ s ∈ Ioc t₀ t, B < g s := fun s hs ↦ by
      by_contra hle; push Not at hle
      linarith [le_csSup hS_bdd ⟨⟨ht₀_ge.trans hs.1.le, hs.2⟩, hle⟩, hs.1]
    have hderiv_nonpos : ∀ s ∈ Ioo t₀ t,
        HasDerivWithinAt g (2 * Y s * (f s (Z s) - X' s)) (Ioi s) s ∧
          2 * Y s * (f s (Z s) - X' s) ≤ 0 := by
      intro s hs
      have hs0 : 0 ≤ s := ht₀_ge.trans hs.1.le
      have hYs_gt : L - γ < |Y s| := by
        have hgs := hg_gt s ⟨hs.1, hs.2.le⟩
        dsimp [g, B] at hgs; rw [← sq_abs (Y s)] at hgs; nlinarith [abs_nonneg (Y s)]
      have hsub_Ioi : Ioi s ⊆ Ici 0 := fun u hu ↦ hs0.trans (le_of_lt hu)
      have hg_d : HasDerivWithinAt g (2 * Y s * (f s (Z s) - X' s)) (Ioi s) s :=
        ((((hZ_deriv s hs0).sub (hX_deriv s hs0)).mono hsub_Ioi).pow 2).congr_deriv
          (by simp only [Pi.sub_apply, Y]; ring)
      refine ⟨hg_d, ?_⟩
      have hproj_prod : A₀ * (L - γ) * |Y s| ≤ Y s * deriv (fun w ↦ m w s) (proj (Y s)) := by
        by_cases hleR : |Y s| ≤ R₀
        · rw [hproj_eq (Y s) hleR]
          have h1 := hmono_deriv s hs0 (Y s) (abs_le.mp hleR)
          have h2 : A₀ * (L - γ) * |Y s| ≤ A₀ * (Y s) ^ 2 := by
            rw [← sq_abs (Y s), sq]
            have h3 := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hYs_gt.le (abs_nonneg (Y s))) hA₀_pos.le
            linarith
          linarith
        · push Not at hleR
          have hY_ne : Y s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hleR; linarith
          rcases lt_or_gt_of_ne hY_ne with hneg | hpos
          · have hpy : proj (Y s) = -R₀ := by
              have h1 : Y s < -R₀ := by rw [abs_of_neg hneg] at hleR; linarith
              dsimp [proj]; rw [min_eq_right (by linarith), max_eq_left h1.le]
            have h1 := hmono_deriv s hs0 (-R₀) ⟨le_rfl, by linarith⟩
            rw [hpy, abs_of_neg hneg]
            have hneg_dm : deriv (fun w ↦ m w s) (-R₀) ≤ -(A₀ * R₀) := by nlinarith
            have h2 : A₀ * (L - γ) * (-Y s) ≤ A₀ * R₀ * (-Y s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR₀_gt.le hA₀_pos.le)
                (by linarith)
            have h3 : A₀ * R₀ * (-Y s) ≤ Y s * deriv (fun w ↦ m w s) (-R₀) := by nlinarith
            linarith
          · have hpy : proj (Y s) = R₀ := by
              have h1 : R₀ < Y s := by rw [abs_of_pos hpos] at hleR; linarith
              dsimp [proj]; rw [min_eq_left h1.le, max_eq_right (by linarith)]
            have h1 := hmono_deriv s hs0 R₀ ⟨by linarith, le_rfl⟩
            rw [hpy, abs_of_pos hpos]
            have hpos_dm : A₀ * R₀ ≤ deriv (fun w ↦ m w s) R₀ := by nlinarith
            have h2 : A₀ * (L - γ) * Y s ≤ A₀ * R₀ * Y s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR₀_gt.le hA₀_pos.le) hpos.le
            have h3 : A₀ * R₀ * Y s ≤ Y s * deriv (fun w ↦ m w s) R₀ := by
              have := mul_le_mul_of_nonneg_left hpos_dm hpos.le; linarith
            linarith
      have hX'_term : -Y s * X' s ≤ A₀ * (L - γ) * |Y s| := by
        calc
          -Y s * X' s ≤ |-Y s * X' s| := le_abs_self _
          _ = |Y s| * |X' s| := by rw [abs_mul, abs_neg]
          _ ≤ |Y s| * (A₀ * (L - γ)) := mul_le_mul_of_nonneg_left (hX'_bd s hs0) (abs_nonneg _)
          _ = A₀ * (L - γ) * |Y s| := mul_comm _ _
      rw [show 2 * Y s * (f s (Z s) - X' s) =
        2 * (-Y s * X' s - Y s * deriv (fun w ↦ m w s) (proj (Y s))) by dsimp [f, Y]; ring]
      linarith
    have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      ht₀_lt.le (hg_cont.mono (Icc_subset_Icc_left ht₀_ge))
      (fun s hs ↦ (hderiv_nonpos s hs).1)
      (continuousOn_const (c := (0 : ℝ))).integrableOn_Icc
      (fun s hs ↦ (hderiv_nonpos s hs).2)
    rw [intervalIntegral.integral_zero] at hftc
    linarith [ht₀_mem.2]
  refine ⟨Z, isApproxMeanTrait_iff.mpr ⟨hZ_0, hZ_cont, fun t ht ↦ ?_⟩,
    hasUniformLagMargin_iff.mpr ⟨hγ0, hγL, hY_bound⟩⟩
  refine (hZ_deriv t ht).congr_deriv ?_
  dsimp [f]
  rw [hproj_eq (Z t - X t) ((hY_bound t ht).trans hR₀_gt.le)]

/-- Dissipative exponential contraction bound between two adaptive mean-trait solutions:
when `m₀` is locally strictly convex on `(-L, L)` with constant `A₀ > 0`, `∂ₓm₀` is `K_m`-Lipschitz
on `(-L, L)`, both lags stay inside `(-L, L)`, `|∂ₓm_eps(y, t) - ∂ₓm₀(y, t)| ≤ δ_m` on `(-L, L)`,
and `|X_eps t - X₀ t| ≤ δ_X`, then for all `t ∈ [0, T]`,
`|Z_eps t - Z₀ t| ≤ |z_eps₀ - x₀| * exp (-A₀ * t) + (δ_m + K_m * δ_X) / A₀`. -/
theorem approxMeanTrait_sub_le_exp_of_locallyConvex
    {T L A₀ K_m δ_m δ_X z_eps₀ x₀ : ℝ}
    (hT : 0 ≤ T) (hK_m : 0 ≤ K_m) (hδ_m : 0 ≤ δ_m) (hδ_X : 0 ≤ δ_X)
    {m_eps m₀ : ℝ → ℝ → ℝ} {X_eps X₀ Z_eps Z₀ : ℝ → ℝ}
    (hreg₀ : HasMortalityRegularity m₀)
    (hconv₀ : IsMortalityLocallyConvex L A₀ m₀)
    (hZ_eps : IsApproxMeanTrait m_eps X_eps z_eps₀ Z_eps)
    (hZ₀ : IsApproxMeanTrait m₀ X₀ x₀ Z₀)
    (hlag_eps : ∀ t ∈ Icc 0 T, |Z_eps t - X_eps t| < L)
    (hlag₀ : ∀ t ∈ Icc 0 T, |Z₀ t - X₀ t| < L)
    (hlip₀ : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-L) L,
      |deriv (fun w ↦ m₀ w t) x - deriv (fun w ↦ m₀ w t) y| ≤ K_m * |x - y|)
    (hdm_diff : ∀ t ∈ Icc 0 T, ∀ y ∈ Ioo (-L) L,
      |deriv (fun w ↦ m_eps w t) y - deriv (fun w ↦ m₀ w t) y| ≤ δ_m)
    (hX_diff : ∀ t ∈ Icc 0 T, |X_eps t - X₀ t| ≤ δ_X)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |Z_eps t - Z₀ t| ≤
      |z_eps₀ - x₀| * Real.exp (-A₀ * t) + (δ_m + K_m * δ_X) / A₀ := by
  have hL_pos : 0 < L := (isMortalityLocallyConvex_iff.mp hconv₀).1
  have hA₀_pos : 0 < A₀ := (isMortalityLocallyConvex_iff.mp hconv₀).2.1
  rcases isApproxMeanTrait_iff.mp hZ_eps with ⟨hZe0, hZe_cont, hZe_deriv⟩
  rcases isApproxMeanTrait_iff.mp hZ₀ with ⟨hZ00, hZ0_cont, hZ0_deriv⟩
  let D : ℝ → ℝ := fun s ↦ Z_eps s - Z₀ s
  let δ_tot : ℝ := δ_m + K_m * δ_X
  have hδ_tot : 0 ≤ δ_tot := by positivity
  have hA₀_le_Km : A₀ ≤ K_m := by
    have hhalf_mem : L / 2 ∈ Ioo (-L) L := ⟨by linarith, by linarith⟩
    have h0_mem : (0 : ℝ) ∈ Ioo (-L) L := ⟨by linarith, hL_pos⟩
    have hm1 := sub_mul_deriv_sub_deriv_ge_of_locallyConvex hreg₀ hconv₀ le_rfl hhalf_mem h0_mem
    have hm2 := hlip₀ 0 ⟨le_rfl, hT⟩ (L / 2) hhalf_mem 0 h0_mem
    rw [sub_zero, abs_of_pos (half_pos hL_pos)] at hm2
    have h4 : deriv (fun w ↦ m₀ w 0) (L / 2) - deriv (fun w ↦ m₀ w 0) 0 ≤ K_m * (L / 2) :=
      (le_abs_self _).trans hm2
    have hsq : A₀ * (L / 2) ^ 2 ≤ K_m * (L / 2) ^ 2 := by
      have h5 : (L / 2) * (deriv (fun w ↦ m₀ w 0) (L / 2) - deriv (fun w ↦ m₀ w 0) 0) ≤
          (L / 2) * (K_m * (L / 2)) := mul_le_mul_of_nonneg_left h4 (half_pos hL_pos).le
      rw [sub_zero] at hm1
      nlinarith
    exact le_of_mul_le_mul_right hsq (sq_pos_of_pos (half_pos hL_pos))
  have hsmooth : ∀ η > 0,
      Real.sqrt ((D t) ^ 2 + η ^ 2) ≤
        Real.sqrt ((D 0) ^ 2 + η ^ 2) * Real.exp (-A₀ * t) + (δ_tot + A₀ * η) / A₀ := by
    intro η hη
    let v : ℝ → ℝ := fun s ↦ Real.sqrt ((D s) ^ 2 + η ^ 2)
    have hv_pos : ∀ s, 0 < v s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hv_cont : ContinuousOn v (Icc 0 T) :=
      Real.continuous_sqrt.comp_continuousOn
        ((((hZe_cont.sub hZ0_cont).mono Icc_subset_Ici_self).pow 2).add continuousOn_const)
    let D' : ℝ → ℝ := fun s ↦
      -deriv (fun w ↦ m_eps w s) (Z_eps s - X_eps s) + deriv (fun w ↦ m₀ w s) (Z₀ s - X₀ s)
    let v' : ℝ → ℝ := fun s ↦ D s * D' s / v s
    have hv_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt v (v' s) (Ici 0) s := fun s hs ↦ by
      have hDs : HasDerivWithinAt D (D' s) (Ici 0) s :=
        ((hZe_deriv s hs.1).sub (hZ0_deriv s hs.1)).congr_deriv (by dsimp [D']; ring)
      have hsq : HasDerivWithinAt (fun u ↦ (D u) ^ 2 + η ^ 2) (2 * D s * D' s) (Ici 0) s :=
        ((hDs.pow 2).add_const (η ^ 2)).congr_deriv (by ring)
      have hrt := (Real.hasDerivAt_sqrt (by positivity)).comp_hasDerivWithinAt s hsq
      refine hrt.congr_deriv ?_
      dsimp [v', v]
      have hvne : Real.sqrt ((D s) ^ 2 + η ^ 2) ≠ 0 := (hv_pos s).ne'
      field_simp [hvne]
    have hv_ineq : ∀ s ∈ Ico 0 T, v' s + A₀ * v s ≤ δ_tot + A₀ * η := by
      intro s hs
      have hsIcc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      have hy1 : Z_eps s - X_eps s ∈ Ioo (-L) L := abs_lt.mp (hlag_eps s hsIcc)
      have hy2 : Z₀ s - X₀ s ∈ Ioo (-L) L := abs_lt.mp (hlag₀ s hsIcc)
      have hmono := sub_mul_deriv_sub_deriv_ge_of_locallyConvex hreg₀ hconv₀ hs.1 hy1 hy2
      have hsecant :
          D s * (-(deriv (fun w ↦ m₀ w s) (Z_eps s - X_eps s) -
            deriv (fun w ↦ m₀ w s) (Z₀ s - X₀ s))) ≤
            -A₀ * (D s) ^ 2 + K_m * δ_X * |D s| := by
        set y1 := Z_eps s - X_eps s
        set y2 := Z₀ s - X₀ s
        have hdiff_y : y1 - y2 = D s - (X_eps s - X₀ s) := by dsimp [y1, y2, D]; ring
        by_cases heq : y1 = y2
        · have hDs_le : |D s| ≤ δ_X := by
            rw [show D s = X_eps s - X₀ s by linarith]; exact hX_diff s hsIcc
          rw [heq, sub_self, neg_zero, mul_zero]
          have h1 : A₀ * (D s) ^ 2 ≤ K_m * δ_X * |D s| := by
            rw [← sq_abs (D s), sq]
            calc
              A₀ * (|D s| * |D s|) ≤ K_m * (|D s| * |D s|) :=
                mul_le_mul_of_nonneg_right hA₀_le_Km (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              _ = K_m * |D s| * |D s| := by ring
              _ ≤ K_m * δ_X * |D s| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDs_le hK_m) (abs_nonneg _)
          linarith
        · let q : ℝ := (deriv (fun w ↦ m₀ w s) y1 - deriv (fun w ↦ m₀ w s) y2) / (y1 - y2)
          have hne : y1 - y2 ≠ 0 := sub_ne_zero.mpr heq
          have hq_ge : A₀ ≤ q := by
            have hsq_pos : 0 < (y1 - y2) ^ 2 := sq_pos_of_ne_zero hne
            have hq_mul : q * (y1 - y2) ^ 2 =
                (y1 - y2) * (deriv (fun w ↦ m₀ w s) y1 - deriv (fun w ↦ m₀ w s) y2) := by
              dsimp [q]; field_simp [hne]
            nlinarith
          have hq_le : q ≤ K_m := (le_abs_self q).trans <| by
            dsimp [q]; rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
            exact hlip₀ s hsIcc y1 hy1 y2 hy2
          have hq_pos : 0 < q := lt_of_lt_of_le hA₀_pos hq_ge
          have hdm_eq : deriv (fun w ↦ m₀ w s) y1 - deriv (fun w ↦ m₀ w s) y2 =
              q * (D s - (X_eps s - X₀ s)) := by rw [← hdiff_y]; dsimp [q]; field_simp [hne]
          have h1 : D s * (-(deriv (fun w ↦ m₀ w s) y1 - deriv (fun w ↦ m₀ w s) y2)) =
              -q * (D s) ^ 2 + q * (X_eps s - X₀ s) * D s := by rw [hdm_eq]; ring
          have h2 : q * (X_eps s - X₀ s) * D s ≤ K_m * δ_X * |D s| := by
            calc
              q * (X_eps s - X₀ s) * D s ≤ |q * (X_eps s - X₀ s) * D s| := le_abs_self _
              _ = q * |X_eps s - X₀ s| * |D s| := by rw [abs_mul, abs_mul, abs_of_pos hq_pos]
              _ ≤ K_m * δ_X * |D s| := mul_le_mul_of_nonneg_right
                (mul_le_mul hq_le (hX_diff s hsIcc) (abs_nonneg _) hK_m) (abs_nonneg _)
          have h3 : -q * (D s) ^ 2 ≤ -A₀ * (D s) ^ 2 := by nlinarith [sq_nonneg (D s)]
          linarith
      have herr_term :
          D s * (-(deriv (fun w ↦ m_eps w s) (Z_eps s - X_eps s) -
            deriv (fun w ↦ m₀ w s) (Z_eps s - X_eps s))) ≤ δ_m * |D s| := by
        calc
          D s * (-(deriv (fun w ↦ m_eps w s) (Z_eps s - X_eps s) -
              deriv (fun w ↦ m₀ w s) (Z_eps s - X_eps s)))
              ≤ |D s * (-(deriv (fun w ↦ m_eps w s) (Z_eps s - X_eps s) -
                  deriv (fun w ↦ m₀ w s) (Z_eps s - X_eps s)))| := le_abs_self _
          _ = |D s| * |deriv (fun w ↦ m_eps w s) (Z_eps s - X_eps s) -
                deriv (fun w ↦ m₀ w s) (Z_eps s - X_eps s)| := by rw [abs_mul, abs_neg]
          _ ≤ |D s| * δ_m := mul_le_mul_of_nonneg_left (hdm_diff s hsIcc _ hy1) (abs_nonneg _)
          _ = δ_m * |D s| := mul_comm _ _
      have hDD' : D s * D' s ≤ -A₀ * (D s) ^ 2 + δ_tot * |D s| := by
        have hsplit : D s * D' s =
            D s * (-(deriv (fun w ↦ m_eps w s) (Z_eps s - X_eps s) -
              deriv (fun w ↦ m₀ w s) (Z_eps s - X_eps s))) +
            D s * (-(deriv (fun w ↦ m₀ w s) (Z_eps s - X_eps s) -
              deriv (fun w ↦ m₀ w s) (Z₀ s - X₀ s))) := by dsimp [D']; ring
        dsimp [δ_tot]; linarith
      have hvs_pos : 0 < v s := hv_pos s
      have hD_le_v : |D s| ≤ v s := by
        rw [← Real.sqrt_sq_eq_abs (D s)]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
      have hv_sq : (v s) ^ 2 = (D s) ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
      have hη_le_v : η ≤ v s := by
        rw [← Real.sqrt_sq hη.le]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (D s)])
      dsimp [v']
      have hnum : D s * D' s + A₀ * (v s) ^ 2 ≤ (δ_tot + A₀ * η) * v s := by
        have h1 : A₀ * η ^ 2 ≤ A₀ * η * v s := by
          have : η ^ 2 ≤ η * v s := by rw [sq]; exact mul_le_mul_of_nonneg_left hη_le_v hη.le
          nlinarith
        have h2 : δ_tot * |D s| ≤ δ_tot * v s := mul_le_mul_of_nonneg_left hD_le_v hδ_tot
        rw [hv_sq, mul_add, add_mul]
        linarith
      have hdiv := (div_le_iff₀ hvs_pos).mpr hnum
      have hrew : (D s * D' s + A₀ * (v s) ^ 2) / v s = D s * D' s / v s + A₀ * v s := by
        field_simp [hvs_pos.ne']
      linarith
    have hduh := le_duhamel_const_of_hasDerivWithinAt_Ici hT hv_cont continuousOn_const
      hv_deriv hv_ineq ht
    have hI : (∫ s in (0 : ℝ)..t, (δ_tot + A₀ * η) * Real.exp (-A₀ * (t - s))) =
        ((δ_tot + A₀ * η) / A₀) * (1 - Real.exp (-A₀ * t)) := by
      rw [intervalIntegral.integral_const_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (f := fun s ↦ A₀⁻¹ * Real.exp (-A₀ * (t - s)))
        (f' := fun s ↦ Real.exp (-A₀ * (t - s)))
        (fun s _ ↦ by
          have hlin : HasDerivAt (fun x ↦ -A₀ * (t - x)) A₀ s := by
            simpa using ((hasDerivAt_id s).const_sub t).const_mul (-A₀)
          refine (((Real.hasDerivAt_exp _).comp s hlin).const_mul A₀⁻¹).congr_deriv ?_
          field_simp [hA₀_pos.ne'])
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
      rw [hftc, sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]
      field_simp [hA₀_pos.ne']
    rw [hI] at hduh
    have hle1 : ((δ_tot + A₀ * η) / A₀) * (1 - Real.exp (-A₀ * t)) ≤ (δ_tot + A₀ * η) / A₀ :=
      mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-A₀ * t)])
    exact hduh.trans (by linarith)
  have hD0 : D 0 = z_eps₀ - x₀ := by dsimp [D]; rw [hZe0, hZ00]
  by_contra hlt
  push Not at hlt
  let gap : ℝ := |D t| - (|z_eps₀ - x₀| * Real.exp (-A₀ * t) + δ_tot / A₀)
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  let η : ℝ := gap / 4
  have hη_pos : 0 < η := by positivity
  have hsm := hsmooth η hη_pos
  have hlhs : |D t| ≤ Real.sqrt ((D t) ^ 2 + η ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs (D t)]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
  have hrhs0 : Real.sqrt ((D 0) ^ 2 + η ^ 2) ≤ |z_eps₀ - x₀| + η := by
    rw [← hD0]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs (D 0), abs_nonneg (D 0)]⟩
  have hexp_le1 : Real.exp (-A₀ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hterm1 : Real.sqrt ((D 0) ^ 2 + η ^ 2) * Real.exp (-A₀ * t) ≤
      |z_eps₀ - x₀| * Real.exp (-A₀ * t) + η := by
    have h1 := mul_le_mul_of_nonneg_right hrhs0 (Real.exp_pos (-A₀ * t)).le
    have h2 : η * Real.exp (-A₀ * t) ≤ η := mul_le_of_le_one_right hη_pos.le hexp_le1
    rw [add_mul] at h1
    linarith
  have hterm2 : (δ_tot + A₀ * η) / A₀ = δ_tot / A₀ + η := by field_simp [hA₀_pos.ne']
  rw [hterm2] at hsm
  dsimp [η, gap] at hsm hterm1 hgap_pos
  linarith

/-- Global `[0, ∞)` dissipative contraction bound between `IsApproxMeanTrait` and
`IsLimitingMeanTrait`. -/
theorem approxMeanTrait_sub_limiting_le_exp_on_Ici
    {L A₀ K_m δ_m δ_X z_eps₀ x₀ : ℝ}
    (hK_m : 0 ≤ K_m) (hδ_m : 0 ≤ δ_m) (hδ_X : 0 ≤ δ_X)
    {m_eps m₀ : ℝ → ℝ → ℝ} {X_eps X₀ Z_eps Z₀ : ℝ → ℝ}
    (hreg₀ : HasMortalityRegularity m₀)
    (hconv₀ : IsMortalityLocallyConvex L A₀ m₀)
    (hZ_eps : IsApproxMeanTrait m_eps X_eps z_eps₀ Z_eps)
    (hZ₀ : IsLimitingMeanTrait m₀ X₀ x₀ Z₀)
    (hlag_eps : ∀ t ≥ 0, |Z_eps t - X_eps t| < L)
    (hlag₀ : ∀ t ≥ 0, |Z₀ t - X₀ t| < L)
    (hlip₀ : ∀ t ≥ 0, ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-L) L,
      |deriv (fun w ↦ m₀ w t) x - deriv (fun w ↦ m₀ w t) y| ≤ K_m * |x - y|)
    (hdm_diff : ∀ t ≥ 0, ∀ y ∈ Ioo (-L) L,
      |deriv (fun w ↦ m_eps w t) y - deriv (fun w ↦ m₀ w t) y| ≤ δ_m)
    (hX_diff : ∀ t ≥ 0, |X_eps t - X₀ t| ≤ δ_X)
    {t : ℝ} (ht : 0 ≤ t) :
    |Z_eps t - Z₀ t| ≤
      |z_eps₀ - x₀| * Real.exp (-A₀ * t) + (δ_m + K_m * δ_X) / A₀ :=
  approxMeanTrait_sub_le_exp_of_locallyConvex ht hK_m hδ_m hδ_X hreg₀ hconv₀ hZ_eps
    (isLimitingMeanTrait_iff_isApproxMeanTrait.mp hZ₀)
    (fun s hs ↦ hlag_eps s hs.1) (fun s hs ↦ hlag₀ s hs.1)
    (fun s hs ↦ hlip₀ s hs.1) (fun s hs ↦ hdm_diff s hs.1) (fun s hs ↦ hX_diff s hs.1)
    ⟨ht, le_rfl⟩

/-- Uniform-on-compacts convergence `TendstoUniformlyOn Z_eps Z₀ (𝓝[>] 0) (Icc 0 T)` when initial
means, mortality spatial derivatives on `(-L, L)`, and moving optima `X_eps` converge uniformly as
`ε → 0⁺`. -/
theorem tendstoUniformlyOn_approxMeanTrait {T L A₀ K_m x₀ : ℝ}
    (hT : 0 ≤ T) (hK_m : 0 ≤ K_m)
    {m_eps : ℝ → ℝ → ℝ → ℝ} {m₀ : ℝ → ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X₀ : ℝ → ℝ}
    {z_eps₀ : ℝ → ℝ} {Z_eps : ℝ → ℝ → ℝ} {Z₀ : ℝ → ℝ}
    (hreg₀ : HasMortalityRegularity m₀)
    (hconv₀ : IsMortalityLocallyConvex L A₀ m₀)
    (hZ₀ : IsLimitingMeanTrait m₀ X₀ x₀ Z₀)
    (hlag₀ : ∀ t ∈ Icc 0 T, |Z₀ t - X₀ t| < L)
    (hlip₀ : ∀ t ∈ Icc 0 T, ∀ x ∈ Ioo (-L) L, ∀ y ∈ Ioo (-L) L,
      |deriv (fun w ↦ m₀ w t) x - deriv (fun w ↦ m₀ w t) y| ≤ K_m * |x - y|)
    (hZ_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsApproxMeanTrait (m_eps ε) (X_eps ε) (z_eps₀ ε) (Z_eps ε))
    (hlag_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, |Z_eps ε t - X_eps ε t| < L)
    (hinit_lim : Tendsto z_eps₀ (𝓝[>] (0 : ℝ)) (𝓝 x₀))
    (hdm_lim : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ y ∈ Ioo (-L) L,
      |deriv (fun w ↦ m_eps ε w t) y - deriv (fun w ↦ m₀ w t) y| ≤ δ)
    (hX_lim : TendstoUniformlyOn X_eps X₀ (𝓝[>] (0 : ℝ)) (Icc 0 T)) :
    TendstoUniformlyOn Z_eps Z₀ (𝓝[>] (0 : ℝ)) (Icc 0 T) := by
  have hA₀_pos : 0 < A₀ := (isMortalityLocallyConvex_iff.mp hconv₀).2.1
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hη3 : 0 < η / 3 := by linarith
  have hδm_pos : 0 < A₀ * (η / 3) := mul_pos hA₀_pos hη3
  have hδX_pos : 0 < A₀ * (η / 3) / (K_m + 1) := div_pos hδm_pos (by linarith)
  have hev_init : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |z_eps₀ ε - x₀| < η / 3 := by
    filter_upwards [Metric.tendsto_nhds.mp hinit_lim (η / 3) hη3] with ε hε
    simpa [Real.dist_eq] using hε
  have hev_dm := hdm_lim (A₀ * (η / 3)) hδm_pos
  have hev_X : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Icc 0 T, |X_eps ε t - X₀ t| ≤ A₀ * (η / 3) / (K_m + 1) := by
    have h1 := (Metric.tendstoUniformlyOn_iff.mp hX_lim) (A₀ * (η / 3) / (K_m + 1)) hδX_pos
    filter_upwards [h1] with ε hε t ht
    have h2 := (hε t ht).le
    rwa [Real.dist_eq, abs_sub_comm] at h2
  filter_upwards [hZ_eps, hlag_eps, hev_init, hev_dm, hev_X] with ε hZe hle hinit hdm hX t ht
  have hbound := approxMeanTrait_sub_le_exp_of_locallyConvex hT hK_m hδm_pos.le hδX_pos.le
    hreg₀ hconv₀ hZe (isLimitingMeanTrait_iff_isApproxMeanTrait.mp hZ₀) hle hlag₀ hlip₀ hdm hX ht
  have hexp_le : Real.exp (-A₀ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have h1 : |z_eps₀ ε - x₀| * Real.exp (-A₀ * t) ≤ |z_eps₀ ε - x₀| :=
    mul_le_of_le_one_right (abs_nonneg _) hexp_le
  have hKm_ratio : K_m * (A₀ * (η / 3) / (K_m + 1)) ≤ A₀ * (η / 3) := by
    have hle1 : K_m / (K_m + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    rw [show K_m * (A₀ * (η / 3) / (K_m + 1)) = (K_m / (K_m + 1)) * (A₀ * (η / 3)) by ring]
    exact mul_le_of_le_one_left hδm_pos.le hle1
  have h2 : (A₀ * (η / 3) + K_m * (A₀ * (η / 3) / (K_m + 1))) / A₀ ≤ 2 * (η / 3) := by
    rw [div_le_iff₀ hA₀_pos]; linarith
  rw [Real.dist_eq, abs_sub_comm]
  linarith

end Papers.arxiv_2501_07379
