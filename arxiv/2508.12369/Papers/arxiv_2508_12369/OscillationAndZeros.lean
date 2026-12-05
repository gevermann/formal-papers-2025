module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalmali Bandyopadhyay, F. Ayça Çetinkaya,
   Tom Cuchta, "Prüfer Transformation and Spectral Analysis for a Sturm--Liouville-Type Equation",
   arXiv:2508.12369, https://arxiv.org/abs/2508.12369. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12369.PruferSystem

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quasi-Wronskian Identity, Sturm Comparison, and Eigenvalue Zero Monotonicity

This module formalizes in Lean with standard Lean axioms Section 3 of `arXiv:2508.12369v2`:
the quasi-momentum `y^[1] = p(y' + s y)` and quasi-Wronskian derivative/integral identities of
Remark 3.1 (`(3.1)` `\label{sturm_osc}`), the Sturm comparison theorems for the linear
quasi-derivative equation `(1.1)` under `q₂ ≤ q₁`, and strict leftward monotonicity of the `k`-th
eigenvalue zero `x_k(λ)` as `λ` increases in Theorem 3.2 for the
eigenvalue problem `(3.2)`.

## Main declarations

- `Papers.arxiv_2508_12369.quasiMomentum`,
  `Papers.arxiv_2508_12369.quasiWronskian`,
  `Papers.arxiv_2508_12369.hasDerivWithinAt_quasiWronskian`,
  `Papers.arxiv_2508_12369.quasiWronskian_sub_eq_integral`,
  `Papers.arxiv_2508_12369.quasiWronskian_boundary_eq_integral`:
  quasi-momentum, quasi-Wronskian, derivative identity `W' = (q₂ - q₁) y₁ y₂`, and boundary
  integral formula from Remark 3.1 (`(3.1)`).
- `Papers.arxiv_2508_12369.linearQuasiSL_sturm_comparison_Ioc`,
  `Papers.arxiv_2508_12369.linearQuasiSL_sturm_comparison_Ioo`:
  Sturm oscillation comparison theorems on `(x₁, x₂]` and `(x₁, x₂)` for `IsLinearQuasiSLSolOn`
  under `q₂ ≤ q₁`.
- `Papers.arxiv_2508_12369.eigenPhaseFun`,
  `Papers.arxiv_2508_12369.eigenPhaseFun_strictAnti_lam`,
  `Papers.arxiv_2508_12369.IsKthEigenZero`,
  `Papers.arxiv_2508_12369.isKthEigenZero_iff_eigenPhaseFun`,
  `Papers.arxiv_2508_12369.isKthEigenZero_unique`,
  `Papers.arxiv_2508_12369.isKthEigenZero_strictMono_index`,
  `Papers.arxiv_2508_12369.eigen_zero_strict_anti_lam`,
  `Papers.arxiv_2508_12369.eigen_zero_strict_anti_lam_benchmark`:
  spectral Prüfer phase function, strict anti-monotonicity in `λ`, characterization, uniqueness,
  and index ordering of the `k`-th zero on `(a, b]`, Theorem 3.2 (`x_k(μ) < x_k(λ)` for `μ > λ`),
  and an explicit benchmark on `[0, π]`.

## Source correspondence

- Source paper: `arXiv:2508.12369v2` (`PruferCTSarXiv.tex`),
  Section 3, Remark 3.1 (`(3.1)` `\label{sturm_osc}`), Section 3.1 (`(3.2)` `\label{14}`), and
  Theorem 3.2.

## Formalization notes

None. While Remark 3.1 observes that the naive Wronskian comparison argument under `q₁ < q₂` does
not close, `linearQuasiSL_sturm_comparison_Ioc` and `linearQuasiSL_sturm_comparison_Ioo` establish
Sturm comparison for `(1.1)` under `q₂ ≤ q₁`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2508_12369

/-! ### 1. Quasi-Momentum and Quasi-Wronskian Identity (Remark 3.1) -/

/-- Quasi-momentum `p(x)(y'(x) + s(x)y(x))` relative to `S : Set ℝ`. -/
noncomputable def quasiMomentum (p s y : ℝ → ℝ) (S : Set ℝ) (x : ℝ) : ℝ :=
  p x * quasiDerivWithin s y S x

theorem quasiMomentum_def (p s y : ℝ → ℝ) (S : Set ℝ) :
    quasiMomentum p s y S = fun x ↦ p x * quasiDerivWithin s y S x := by rfl

@[simp, grind =] theorem quasiMomentum_apply (p s y : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :
    quasiMomentum p s y S x = p x * quasiDerivWithin s y S x := by rfl

/-- Quasi-Wronskian `W(x) = y₁(x) y₂^[1](x) - y₂(x) y₁^[1](x)` relative to `S : Set ℝ`. -/
noncomputable def quasiWronskian (p s y₁ y₂ : ℝ → ℝ) (S : Set ℝ) (x : ℝ) : ℝ :=
  y₁ x * quasiMomentum p s y₂ S x - y₂ x * quasiMomentum p s y₁ S x

theorem quasiWronskian_def (p s y₁ y₂ : ℝ → ℝ) (S : Set ℝ) :
    quasiWronskian p s y₁ y₂ S =
      fun x ↦ y₁ x * quasiMomentum p s y₂ S x - y₂ x * quasiMomentum p s y₁ S x := by rfl

@[simp, grind =] theorem quasiWronskian_apply (p s y₁ y₂ : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :
    quasiWronskian p s y₁ y₂ S x =
      y₁ x * quasiMomentum p s y₂ S x - y₂ x * quasiMomentum p s y₁ S x := by rfl

/-- Derivative identity `W'(x) = (q₂(x) - q₁(x)) y₁(x) y₂(x)` on `[a, b]` for solutions
`y₁` and `y₂` of the linear quasi-derivative Sturm--Liouville-type equations with potentials `q₁`
and `q₂`. -/
theorem hasDerivWithinAt_quasiWronskian {p s q₁ q₂ y₁ y₂ : ℝ → ℝ} {a b : ℝ}
    (hy₁ : IsLinearQuasiSLSolOn p s q₁ y₁ (Icc a b))
    (hy₂ : IsLinearQuasiSLSolOn p s q₂ y₂ (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt (quasiWronskian p s y₁ y₂ (Icc a b))
      ((q₂ x - q₁ x) * y₁ x * y₂ x) (Icc a b) x := by
  intro x hx
  obtain ⟨hy₁_diff, hy₁_eq⟩ := isLinearQuasiSLSolOn_iff.mp hy₁
  obtain ⟨hy₂_diff, hy₂_eq⟩ := isLinearQuasiSLSolOn_iff.mp hy₂
  have hd₁ : HasDerivWithinAt y₁ (derivWithin y₁ (Icc a b) x) (Icc a b) x :=
    (hy₁_diff x hx).hasDerivWithinAt
  have hd₂ : HasDerivWithinAt y₂ (derivWithin y₂ (Icc a b) x) (Icc a b) x :=
    (hy₂_diff x hx).hasDerivWithinAt
  have hm₁ : HasDerivWithinAt (quasiMomentum p s y₁ (Icc a b))
      (s x * p x * quasiDerivWithin s y₁ (Icc a b) x + q₁ x * y₁ x) (Icc a b) x :=
    hy₁_eq x hx
  have hm₂ : HasDerivWithinAt (quasiMomentum p s y₂ (Icc a b))
      (s x * p x * quasiDerivWithin s y₂ (Icc a b) x + q₂ x * y₂ x) (Icc a b) x :=
    hy₂_eq x hx
  rw [quasiWronskian_def]
  refine ((hd₁.mul hm₂).sub (hd₂.mul hm₁)).congr_deriv ?_
  simp only [quasiMomentum_apply, quasiDerivWithin_apply]
  ring

/-- Integral form of the quasi-Wronskian identity:
`W(x₂) - W(x₁) = ∫ x in x₁..x₂, (q₂(x) - q₁(x)) y₁(x) y₂(x)` for `a ≤ x₁ ≤ x₂ ≤ b`. -/
theorem quasiWronskian_sub_eq_integral {p s q₁ q₂ y₁ y₂ : ℝ → ℝ} {a b x₁ x₂ : ℝ}
    (hq₁ : ContinuousOn q₁ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hy₁ : IsLinearQuasiSLSolOn p s q₁ y₁ (Icc a b))
    (hy₂ : IsLinearQuasiSLSolOn p s q₂ y₂ (Icc a b))
    (hx₁ : a ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ b) :
    quasiWronskian p s y₁ y₂ (Icc a b) x₂ - quasiWronskian p s y₁ y₂ (Icc a b) x₁ =
      ∫ x in x₁..x₂, (q₂ x - q₁ x) * y₁ x * y₂ x := by
  have hderiv := hasDerivWithinAt_quasiWronskian hy₁ hy₂
  have hsub : Icc x₁ x₂ ⊆ Icc a b := Icc_subset_Icc hx₁ hx₂
  have hW_cont : ContinuousOn (quasiWronskian p s y₁ y₂ (Icc a b)) (Icc x₁ x₂) :=
    (show ContinuousOn (quasiWronskian p s y₁ y₂ (Icc a b)) (Icc a b) from
      fun x hx ↦ (hderiv x hx).continuousWithinAt).mono hsub
  have hW_deriv : ∀ x ∈ Ioo x₁ x₂,
      HasDerivAt (quasiWronskian p s y₁ y₂ (Icc a b)) ((q₂ x - q₁ x) * y₁ x * y₂ x) x :=
    fun x hx ↦ (hderiv x (hsub (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (hx₁.trans_lt hx.1) (hx.2.trans_le hx₂))
  have hy₁_cont : ContinuousOn y₁ (Icc a b) := (isLinearQuasiSLSolOn_iff.mp hy₁).1.continuousOn
  have hy₂_cont : ContinuousOn y₂ (Icc a b) := (isLinearQuasiSLSolOn_iff.mp hy₂).1.continuousOn
  have hint : IntervalIntegrable (fun x ↦ (q₂ x - q₁ x) * y₁ x * y₂ x) volume x₁ x₂ :=
    ((((hq₂.sub hq₁).mul hy₁_cont).mul hy₂_cont).mono hsub).intervalIntegrable_of_Icc hx₁₂
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₁₂ hW_cont hW_deriv hint).symm

/-- Boundary specialization of `quasiWronskian_sub_eq_integral` when `y₁(x₁) = 0` and
`y₁(x₂) = 0`. -/
theorem quasiWronskian_boundary_eq_integral {p s q₁ q₂ y₁ y₂ : ℝ → ℝ} {a b x₁ x₂ : ℝ}
    (hq₁ : ContinuousOn q₁ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hy₁ : IsLinearQuasiSLSolOn p s q₁ y₁ (Icc a b))
    (hy₂ : IsLinearQuasiSLSolOn p s q₂ y₂ (Icc a b))
    (hx₁ : a ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ b)
    (hy₁_x₁ : y₁ x₁ = 0) (hy₁_x₂ : y₁ x₂ = 0) :
    -y₂ x₂ * quasiMomentum p s y₁ (Icc a b) x₂ +
        y₂ x₁ * quasiMomentum p s y₁ (Icc a b) x₁ =
      ∫ x in x₁..x₂, (q₂ x - q₁ x) * y₁ x * y₂ x := by
  have h := quasiWronskian_sub_eq_integral hq₁ hq₂ hy₁ hy₂ hx₁ hx₁₂ hx₂
  rw [← h, quasiWronskian_apply, quasiWronskian_apply, hy₁_x₁, hy₁_x₂]
  ring

/-! ### 2. Sturm Comparison Theorems for `IsLinearQuasiSLSolOn` -/

private lemma exists_lt_right_of_hasDerivWithinAt_neg {f : ℝ → ℝ} {a b d : ℝ}
    (hf : HasDerivWithinAt f d (Icc a b) a) (hd : d < 0) :
    ∃ δ > 0, ∀ x ∈ Ioo a (min b (a + δ)), f x < f a := by
  have hev := (hasDerivWithinAt_iff_tendsto_slope.mp hf).eventually (gt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hx_icc : x ∈ Icc a b := ⟨hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
  have hx_dist : dist x a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    linarith [lt_of_lt_of_le hx.2 (min_le_right _ _)]
  have hsl := hδ hx_dist ⟨hx_icc, hx.1.ne'⟩
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hx.1), zero_mul] at hsl; linarith

private lemma exists_gt_left_of_hasDerivWithinAt_neg {f : ℝ → ℝ} {a b d : ℝ}
    (hf : HasDerivWithinAt f d (Icc a b) b) (hd : d < 0) :
    ∃ δ > 0, ∀ x ∈ Ioo (max a (b - δ)) b, f b < f x := by
  have hev := (hasDerivWithinAt_iff_tendsto_slope.mp hf).eventually (gt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hx_icc : x ∈ Icc a b := ⟨(le_max_left _ _).trans hx.1.le, hx.2.le⟩
  have hx_dist : dist x b < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
    linarith [lt_of_le_of_lt (le_max_right a (b - δ)) hx.1]
  have hsl := hδ hx_dist ⟨hx_icc, hx.2.ne⟩
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hx.2), zero_mul] at hsl; linarith

private lemma derivWithin_eq_zero_of_eqOn_zero {y : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b)
    (hx₀ : x₀ ∈ Icc a b) (hy : ∀ t ∈ Icc a b, y t = 0) :
    derivWithin y (Icc a b) x₀ = 0 :=
  ((hasDerivWithinAt_const x₀ (Icc a b) 0).congr
    (fun t ht ↦ hy t ht) (hy x₀ hx₀)).derivWithin (uniqueDiffOn_Icc hab x₀ hx₀)

private lemma isLinearQuasiSLSolOn_mono_Icc {p s q y : ℝ → ℝ} {a b x₁ x₂ : ℝ}
    (hx₁_ge : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂_le : x₂ ≤ b)
    (hy : IsLinearQuasiSLSolOn p s q y (Icc a b)) :
    IsLinearQuasiSLSolOn p s q y (Icc x₁ x₂) := by
  obtain ⟨hy_diff, hy_eq⟩ := isLinearQuasiSLSolOn_iff.mp hy
  have hsub : Icc x₁ x₂ ⊆ Icc a b := Icc_subset_Icc hx₁_ge hx₂_le
  have hU1 := uniqueDiffOn_Icc hx₁₂
  have hU2 := uniqueDiffOn_Icc (hx₁_ge.trans_lt (hx₁₂.trans_le hx₂_le))
  have hqd : ∀ t ∈ Icc x₁ x₂,
      quasiDerivWithin s y (Icc x₁ x₂) t = quasiDerivWithin s y (Icc a b) t := fun t ht ↦ by
    have hd1 := ((hy_diff t (hsub ht)).hasDerivWithinAt.mono hsub).derivWithin (hU1 t ht)
    have hd2 := (hy_diff t (hsub ht)).hasDerivWithinAt.derivWithin (hU2 t (hsub ht))
    simp only [quasiDerivWithin_apply, hd1]
  refine isLinearQuasiSLSolOn_iff.mpr ⟨hy_diff.mono hsub, fun x hx ↦ ?_⟩
  exact (((hy_eq x (hsub hx)).mono hsub).congr_deriv (by rw [hqd x hx])).congr
    (fun t ht ↦ by rw [hqd t ht]) (by rw [hqd x hx])

private lemma linearPruferPhaseRHS_add_int_mul_pi (p s q : ℝ → ℝ) (x θ : ℝ) (m : ℤ) :
    linearPruferPhaseRHS p s q x (θ + m * Real.pi) = linearPruferPhaseRHS p s q x θ := by
  simp only [linearPruferPhaseRHS_apply, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
  have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp
  calc -(((-1 : ℝ) ^ m * Real.cos θ) ^ 2 / p x) -
        2 * s x * ((-1 : ℝ) ^ m * Real.sin θ) * ((-1 : ℝ) ^ m * Real.cos θ) +
        q x * ((-1 : ℝ) ^ m * Real.sin θ) ^ 2
      = -(((-1 : ℝ) ^ m) ^ 2 * Real.cos θ ^ 2 / p x) -
          2 * s x * ((-1 : ℝ) ^ m) ^ 2 * Real.sin θ * Real.cos θ +
          q x * ((-1 : ℝ) ^ m) ^ 2 * Real.sin θ ^ 2 := by ring
    _ = -(Real.cos θ ^ 2 / p x) - 2 * s x * Real.sin θ * Real.cos θ + q x * Real.sin θ ^ 2 := by
        rw [hsq]; ring

private lemma linearPruferPhaseRHS_int_mul_pi (p s q : ℝ → ℝ) (x : ℝ) (m : ℤ) :
    linearPruferPhaseRHS p s q x (m * Real.pi) = -(1 / p x) := by
  have h := linearPruferPhaseRHS_add_int_mul_pi p s q x 0 m
  rw [zero_add] at h; rw [h, linearPruferPhaseRHS_apply]; simp

private lemma sin_eq_zero_of_add_int_mul_pi_eq {θ : ℝ} {m k : ℤ}
    (h : θ + m * Real.pi = k * Real.pi) : Real.sin θ = 0 := by
  have hsin : Real.sin (θ + m * Real.pi) = 0 := by rw [h]; exact Real.sin_int_mul_pi k
  rw [Real.sin_add_int_mul_pi] at hsin
  exact (mul_eq_zero.mp hsin).resolve_left (zpow_ne_zero m (by norm_num))

private lemma linearPruferPhaseRHS_lipschitz_Icc {p s q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ θ₁ θ₂ : ℝ,
      |linearPruferPhaseRHS p s q t θ₁ - linearPruferPhaseRHS p s q t θ₂| ≤ K * |θ₁ - θ₂| := by
  have hp_ne : ∀ t ∈ Icc a b, p t ≠ 0 := fun t ht ↦ (hp_pos t ht).ne'
  let L : ℝ → ℝ := fun t ↦ 1 / p t + 2 * |s t| + |q t|
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
    (((continuousOn_const.div hp hp_ne).add (continuousOn_const.mul hs.abs)).add hq.abs :
      ContinuousOn L (Icc a b))
  refine ⟨L t_max, by dsimp only [L]; have := hp_pos t_max ht_max; positivity, fun t ht θ₁ θ₂ ↦ ?_⟩
  exact (abs_linearPruferPhaseRHS_sub_le (hp_pos t ht) θ₁ θ₂).trans
    (mul_le_mul_of_nonneg_right (hmax ht) (abs_nonneg _))

private lemma phase_endpoint_sub_pi {p s q y : ℝ → ℝ} {x₁ x₂ : ℝ} (hx₁₂ : x₁ < x₂)
    (hp : ContinuousOn p (Icc x₁ x₂)) (hp_pos : ∀ x ∈ Icc x₁ x₂, 0 < p x)
    (hs : ContinuousOn s (Icc x₁ x₂)) (hq : ContinuousOn q (Icc x₁ x₂))
    (hy : IsLinearQuasiSLSolOn p s q y (Icc x₁ x₂))
    (hy_x₁ : y x₁ = 0) (hy_x₂ : y x₂ = 0) (hy_ne : ∀ x ∈ Ioo x₁ x₂, y x ≠ 0) :
    ∃ (k₀ : ℤ) (r θ : ℝ → ℝ), θ x₁ = k₀ * Real.pi ∧ θ x₂ = (k₀ - 1 : ℤ) * Real.pi ∧
      IsLinearPruferSystemSolOn p s q r θ (Icc x₁ x₂) ∧
      PruferSubstitutionOn p s y r θ (Icc x₁ x₂) ∧ ∀ x ∈ Icc x₁ x₂, 0 < r x := by
  have hmid : (x₁ + x₂) / 2 ∈ Ioo x₁ x₂ := ⟨by linarith, by linarith⟩
  have hnt : ∃ x₀ ∈ Icc x₁ x₂, y x₀ ≠ 0 :=
    ⟨(x₁ + x₂) / 2, Ioo_subset_Icc_self hmid, hy_ne _ hmid⟩
  have ha_mem : x₁ ∈ Icc x₁ x₂ := left_mem_Icc.mpr hx₁₂.le
  have hb_mem : x₂ ∈ Icc x₁ x₂ := right_mem_Icc.mpr hx₁₂.le
  have hamp_pos :=
    pruferAmplitudeSq_pos_of_isLinearQuasiSLSolOn hx₁₂ hp hp_pos hs hq hy hnt x₁ ha_mem
  set u₀ := p x₁ * quasiDerivWithin s y (Icc x₁ x₂) x₁
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0; rw [pruferAmplitudeSq_apply, hy_x₁] at hamp_pos
    change 0 ^ 2 + u₀ ^ 2 > 0 at hamp_pos; rw [h0] at hamp_pos; norm_num at hamp_pos
  let k₀ : ℤ := if 0 < u₀ then 1 else 0
  have hcos₀ : -Real.sqrt (pruferAmplitudeSq p s y (Icc x₁ x₂) x₁) *
      Real.cos (k₀ * Real.pi) = u₀ := by
    rw [pruferAmplitudeSq_apply, hy_x₁, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    dsimp only [k₀]; split_ifs with hpos
    · rw [Int.cast_one, one_mul, Real.cos_pi, abs_of_pos hpos]; ring
    · rw [Int.cast_zero, zero_mul, Real.cos_zero, abs_of_nonpos (not_lt.mp hpos)]; ring
  have hsin₀ : Real.sqrt (pruferAmplitudeSq p s y (Icc x₁ x₂) x₁) *
      Real.sin (k₀ * Real.pi) = y x₁ := by
    rw [hy_x₁, Real.sin_int_mul_pi, mul_zero]
  obtain ⟨r, θ, hθ₁, _, _, hpr, hsub, hr_pos⟩ :=
    exists_isLinearPruferSystemSolOn_of_init hx₁₂ hp hp_pos hs hq hy hnt hcos₀ hsin₀
  have hθ_d : ∀ x ∈ Icc x₁ x₂,
      HasDerivWithinAt θ (linearPruferPhaseRHS p s q x (θ x)) (Icc x₁ x₂) x :=
    fun x hx ↦ (isLinearPruferSystemSolOn_iff.mp hpr x hx).2
  have hsub' : ∀ x ∈ Icc x₁ x₂, y x = r x * Real.sin (θ x) :=
    fun x hx ↦ (pruferSubstitutionOn_iff.mp hsub x hx).2
  have hθ_cont : ContinuousOn θ (Icc x₁ x₂) := fun x hx ↦ (hθ_d x hx).continuousWithinAt
  have hθ_no_pi : ∀ x ∈ Ioo x₁ x₂, ∀ m : ℤ, θ x ≠ m * Real.pi := fun x hx m hm ↦
    hy_ne x hx (by rw [hsub' x (Ioo_subset_Icc_self hx), hm, Real.sin_int_mul_pi, mul_zero])
  have hθ_d_x₁ : HasDerivWithinAt θ (-(1 / p x₁)) (Icc x₁ x₂) x₁ := by
    simpa only [hθ₁, linearPruferPhaseRHS_int_mul_pi] using hθ_d x₁ ha_mem
  have hθ_lt_right : ∃ δ > 0, ∀ x ∈ Ioo x₁ (min x₂ (x₁ + δ)), θ x < k₀ * Real.pi := by
    simpa only [hθ₁] using exists_lt_right_of_hasDerivWithinAt_neg hθ_d_x₁
      (neg_lt_zero.mpr (one_div_pos.mpr (hp_pos x₁ ha_mem)))
  have hθ_Ioo : ∀ x ∈ Ioo x₁ x₂, (k₀ - 2 : ℤ) * Real.pi < θ x ∧ θ x < k₀ * Real.pi := by
    obtain ⟨δ, hδ_pos, hδ⟩ := hθ_lt_right
    have hmin_gt : x₁ < min x₂ (x₁ + δ) := lt_min hx₁₂ (by linarith)
    let w := (x₁ + min x₂ (x₁ + δ)) / 2
    have hw_mem : w ∈ Ioo x₁ (min x₂ (x₁ + δ)) :=
      ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩
    have hw_Ioo : w ∈ Ioo x₁ x₂ := ⟨hw_mem.1, hw_mem.2.trans_le (min_le_left _ _)⟩
    have hw_lt : θ w < k₀ * Real.pi := hδ w hw_mem
    refine fun x hx ↦ ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc' hx.1.le
        (hθ_cont.mono (Icc_subset_Icc_right hx.2.le))
        ⟨hle, by rw [hθ₁]; push_cast; linarith [Real.pi_pos]⟩
      rcases eq_or_lt_of_le hz_icc.1 with rfl | hz1
      · rw [hθ₁] at hz_eq; push_cast at hz_eq; linarith [Real.pi_pos]
      · exact hθ_no_pi z ⟨hz1, hz_icc.2.trans_lt hx.2⟩ (k₀ - 2) hz_eq
    · by_contra hge; push Not at hge
      rcases le_total w x with hwx | hxw
      · obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc hwx
          (hθ_cont.mono (Icc_subset_Icc hw_Ioo.1.le hx.2.le)) ⟨hw_lt.le, hge⟩
        exact hθ_no_pi z ⟨hw_Ioo.1.trans_le hz_icc.1, hz_icc.2.trans_lt hx.2⟩ k₀ hz_eq
      · obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc' hxw
          (hθ_cont.mono (Icc_subset_Icc hx.1.le hw_Ioo.2.le)) ⟨hw_lt.le, hge⟩
        exact hθ_no_pi z ⟨hx.1.trans_le hz_icc.1, hz_icc.2.trans_lt hw_Ioo.2⟩ k₀ hz_eq
  obtain ⟨k₂, hk₂⟩ := (eq_zero_iff_exists_int_mul_pi_of_prufer_pos
    (hsub' x₂ hb_mem) (hr_pos x₂ hb_mem)).mp hy_x₂
  have hle_nhds_x₂ : 𝓝[<] x₂ ≤ 𝓝[Icc x₁ x₂] x₂ :=
    (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hx₁₂)).trans (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hk₂_ge : k₀ - 2 ≤ k₂ := by
    have hlim : (k₀ - 2 : ℤ) * Real.pi ≤ θ x₂ := by
      have htend : Tendsto θ (𝓝[<] x₂) (𝓝 (θ x₂)) :=
        (hθ_cont x₂ hb_mem).mono_left hle_nhds_x₂
      exact ge_of_tendsto htend (by
        filter_upwards [Ioo_mem_nhdsLT hx₁₂] with x hx; exact (hθ_Ioo x hx).1.le)
    rw [hk₂] at hlim
    exact Int.cast_le.mp (le_of_mul_le_mul_right hlim Real.pi_pos)
  have hk₂_lt : k₂ < k₀ := by
    have hle : θ x₂ ≤ k₀ * Real.pi := by
      have htend : Tendsto θ (𝓝[<] x₂) (𝓝 (θ x₂)) :=
        (hθ_cont x₂ hb_mem).mono_left hle_nhds_x₂
      exact le_of_tendsto htend (by
        filter_upwards [Ioo_mem_nhdsLT hx₁₂] with x hx; exact (hθ_Ioo x hx).2.le)
    rw [hk₂] at hle
    rcases lt_or_eq_of_le (Int.cast_le.mp (le_of_mul_le_mul_right hle Real.pi_pos)) with hlt | heq
    · exact hlt
    · exfalso; subst heq
      have hθ_d_x₂ : HasDerivWithinAt θ (-(1 / p x₂)) (Icc x₁ x₂) x₂ := by
        simpa only [hk₂, linearPruferPhaseRHS_int_mul_pi] using hθ_d x₂ hb_mem
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_gt_left_of_hasDerivWithinAt_neg hθ_d_x₂
        (neg_lt_zero.mpr (one_div_pos.mpr (hp_pos x₂ hb_mem)))
      have hmax_lt : max x₁ (x₂ - δ) < x₂ := max_lt hx₁₂ (by linarith)
      let z := (max x₁ (x₂ - δ) + x₂) / 2
      have hz_mem : z ∈ Ioo (max x₁ (x₂ - δ)) x₂ :=
        ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
      have hz_Ioo : z ∈ Ioo x₁ x₂ := ⟨(le_max_left _ _).trans_lt hz_mem.1, hz_mem.2⟩
      have hgt := hδ z hz_mem
      rw [hk₂] at hgt
      linarith [(hθ_Ioo z hz_Ioo).2]
  have hk₂_ne : k₂ ≠ k₀ - 2 := by
    intro heq; subst heq
    have ⟨z, hz_icc, hz_eq⟩ : ∃ z ∈ Icc x₁ x₂, θ z = ((k₀ - 1 : ℤ) : ℝ) * Real.pi :=
      intermediate_value_Icc' hx₁₂.le hθ_cont
        ⟨by rw [hk₂]; push_cast; linarith [Real.pi_pos],
         by rw [hθ₁]; push_cast; linarith [Real.pi_pos]⟩
    rcases eq_or_lt_of_le hz_icc.1 with rfl | hz1
    · rw [hθ₁] at hz_eq; push_cast at hz_eq; linarith [Real.pi_pos]
    · rcases eq_or_lt_of_le hz_icc.2 with rfl | hz2
      · rw [hk₂] at hz_eq
        have h1 : ((k₀ - 2 : ℤ) : ℝ) = ((k₀ - 1 : ℤ) : ℝ) :=
          mul_right_cancel₀ Real.pi_ne_zero hz_eq
        have h2 : k₀ - 2 = k₀ - 1 := Int.cast_injective h1
        omega
      · exact hθ_no_pi z ⟨hz1, hz2⟩ (k₀ - 1) hz_eq
  have hk₂_eq : k₂ = k₀ - 1 := by omega
  exact ⟨k₀, r, θ, hθ₁, by rw [hk₂, hk₂_eq], hpr, hsub, hr_pos⟩

private lemma isLinearQuasiSLSolOn_nontrivial_sub {p s q y : ℝ → ℝ} {a b x₁ x₂ : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hy : IsLinearQuasiSLSolOn p s q y (Icc a b))
    (hx₁_ge : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂_le : x₂ ≤ b)
    (hnt : ∃ x₀ ∈ Icc a b, y x₀ ≠ 0) :
    ∃ x₀ ∈ Icc x₁ x₂, y x₀ ≠ 0 := by
  have hsub : Icc x₁ x₂ ⊆ Icc a b := Icc_subset_Icc hx₁_ge hx₂_le
  by_contra hall; push Not at hall
  have ha_mem : x₁ ∈ Icc x₁ x₂ := left_mem_Icc.mpr hx₁₂.le
  have hy_x₁ : y x₁ = 0 := hall x₁ ha_mem
  have hqd_x₁ : quasiDerivWithin s y (Icc a b) x₁ = 0 := by
    have hU1 := uniqueDiffOn_Icc hx₁₂; have hU2 := uniqueDiffOn_Icc hab
    have hd1 := derivWithin_eq_zero_of_eqOn_zero hx₁₂ ha_mem hall
    have hd2 := (((isLinearQuasiSLSolOn_iff.mp hy).1 x₁ (hsub ha_mem)).hasDerivWithinAt.mono
      hsub).derivWithin (hU1 x₁ ha_mem)
    have hd3 :=
      ((isLinearQuasiSLSolOn_iff.mp hy).1 x₁ (hsub ha_mem)).hasDerivWithinAt.derivWithin
        (hU2 x₁ (hsub ha_mem))
    rw [quasiDerivWithin_apply, hd3, ← hd2, hd1, hy_x₁]; ring
  obtain ⟨x₀, hx₀, hy₀⟩ := hnt
  exact hy₀ (eqOn_zero_of_isLinearQuasiSLSolOn hab hp hp_pos hs hq (hsub ha_mem) hy
    hy_x₁ hqd_x₁ hx₀)

/-- **Repaired Sturm oscillation theorem on `(x₁, x₂]`**: if `0 < p`, `q₂ ≤ q₁`, and a linear
quasi-derivative solution `y₁` for `q₁` has consecutive zeros `x₁ < x₂` in `[a, b]`, then every
nontrivial linear quasi-derivative solution `y₂` for `q₂` vanishes at some `z ∈ (x₁, x₂]`. -/
theorem linearQuasiSL_sturm_comparison_Ioc {p s q₁ q₂ y₁ y₂ : ℝ → ℝ} {a b x₁ x₂ : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq₁ : ContinuousOn q₁ (Icc a b))
    (hq₂ : ContinuousOn q₂ (Icc a b)) (hq_le : ∀ x ∈ Icc a b, q₂ x ≤ q₁ x)
    (hy₁ : IsLinearQuasiSLSolOn p s q₁ y₁ (Icc a b))
    (hx₁_ge : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂_le : x₂ ≤ b)
    (hy₁_x₁ : y₁ x₁ = 0) (hy₁_x₂ : y₁ x₂ = 0)
    (hy₁_ne : ∀ x ∈ Ioo x₁ x₂, y₁ x ≠ 0)
    (hy₂ : IsLinearQuasiSLSolOn p s q₂ y₂ (Icc a b))
    (hnt₂ : ∃ x₀ ∈ Icc a b, y₂ x₀ ≠ 0) :
    ∃ z ∈ Ioc x₁ x₂, y₂ z = 0 := by
  have hsub : Icc x₁ x₂ ⊆ Icc a b := Icc_subset_Icc hx₁_ge hx₂_le
  have hy₁_sub := isLinearQuasiSLSolOn_mono_Icc hx₁_ge hx₁₂ hx₂_le hy₁
  have hy₂_sub := isLinearQuasiSLSolOn_mono_Icc hx₁_ge hx₁₂ hx₂_le hy₂
  obtain ⟨k₀, r₁, θ₁, hθ₁_x₁, hθ₁_x₂, hpr₁, _, _⟩ := phase_endpoint_sub_pi hx₁₂ (hp.mono hsub)
    (fun x hx ↦ hp_pos x (hsub hx)) (hs.mono hsub) (hq₁.mono hsub) hy₁_sub hy₁_x₁ hy₁_x₂ hy₁_ne
  have hnt₂_sub := isLinearQuasiSLSolOn_nontrivial_sub hab hp hp_pos hs hq₂ hy₂
    hx₁_ge hx₁₂ hx₂_le hnt₂
  obtain ⟨r₂, θ₂_raw, _, _, hpr₂_raw, hsub₂_raw, _⟩ :=
    exists_isLinearPruferSystemSolOn_of_nontrivial hx₁₂ (hp.mono hsub)
      (fun x hx ↦ hp_pos x (hsub hx)) (hs.mono hsub) (hq₂.mono hsub) hy₂_sub hnt₂_sub
  have hθ₁_d : ∀ x ∈ Icc x₁ x₂,
      HasDerivWithinAt θ₁ (linearPruferPhaseRHS p s q₁ x (θ₁ x)) (Icc x₁ x₂) x :=
    fun x hx ↦ (isLinearPruferSystemSolOn_iff.mp hpr₁ x hx).2
  have hθ₂_raw_d : ∀ x ∈ Icc x₁ x₂,
      HasDerivWithinAt θ₂_raw (linearPruferPhaseRHS p s q₂ x (θ₂_raw x)) (Icc x₁ x₂) x :=
    fun x hx ↦ (isLinearPruferSystemSolOn_iff.mp hpr₂_raw x hx).2
  let m : ℤ := ⌊(k₀ * Real.pi - θ₂_raw x₁) / Real.pi⌋
  let θ₂ : ℝ → ℝ := fun x ↦ θ₂_raw x + m * Real.pi
  have hθ₂_x₁_gt : (k₀ - 1 : ℤ) * Real.pi < θ₂ x₁ := by
    have hlt := Int.lt_floor_add_one ((k₀ * Real.pi - θ₂_raw x₁) / Real.pi)
    rw [div_lt_iff₀ Real.pi_pos] at hlt; dsimp only [θ₂]; push_cast; linarith
  have hθ₂_x₁_le : θ₂ x₁ ≤ k₀ * Real.pi := by
    have hle := Int.floor_le ((k₀ * Real.pi - θ₂_raw x₁) / Real.pi)
    rw [le_div_iff₀ Real.pi_pos] at hle; dsimp only [θ₂]; linarith
  obtain ⟨K, hK, hLip⟩ := linearPruferPhaseRHS_lipschitz_Icc hx₁₂.le (hp.mono hsub)
    (fun x hx ↦ hp_pos x (hsub hx)) (hs.mono hsub) (hq₁.mono hsub)
  have hcomp := ODE.ode_comparison_le_of_le hK
    (fun x hx ↦ ((hθ₂_raw_d x hx).add_const (m * Real.pi)).continuousWithinAt)
    (fun x hx ↦ (hθ₁_d x hx).continuousWithinAt)
    (fun x hx ↦ ((hθ₂_raw_d x (Ioo_subset_Icc_self hx)).add_const (m * Real.pi)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2))
    (fun x hx ↦ (hθ₁_d x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun t ht y₁' y₂' hy' ↦ (le_abs_self _).trans <| by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hy')] using hLip t (Ioo_subset_Icc_self ht) y₁' y₂')
    (fun t ht ↦ by
      have ht_icc := Ioo_subset_Icc_self ht
      rw [linearPruferPhaseRHS_add_int_mul_pi]; simp only [linearPruferPhaseRHS_apply]
      nlinarith [hq_le t (hsub ht_icc), sq_nonneg (Real.sin (θ₂ t))])
    (fun _ _ ↦ le_rfl) (hθ₁_x₁ ▸ hθ₂_x₁_le) x₂ (right_mem_Icc.mpr hx₁₂.le)
  rw [hθ₁_x₂] at hcomp
  obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc' hx₁₂.le
    (fun x hx ↦ ((hθ₂_raw_d x hx).add_const (m * Real.pi)).continuousWithinAt)
    ⟨hcomp, hθ₂_x₁_gt.le⟩
  have hz_gt : x₁ < z := by
    rcases eq_or_lt_of_le hz_icc.1 with rfl | hgt
    · linarith
    · exact hgt
  refine ⟨z, ⟨hz_gt, hz_icc.2⟩, ?_⟩
  rw [(pruferSubstitutionOn_iff.mp hsub₂_raw z hz_icc).2,
    sin_eq_zero_of_add_int_mul_pi_eq hz_eq, mul_zero]

/-- **Repaired Sturm oscillation theorem on `(x₁, x₂)`**: under the hypotheses of
`linearQuasiSL_sturm_comparison_Ioc`, if additionally `y₂ x₁ ≠ 0` or `q₂ x < q₁ x` at some
`x ∈ (x₁, x₂)`, then `y₂` has a zero strictly inside the open interval `(x₁, x₂)`. -/
theorem linearQuasiSL_sturm_comparison_Ioo {p s q₁ q₂ y₁ y₂ : ℝ → ℝ} {a b x₁ x₂ : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq₁ : ContinuousOn q₁ (Icc a b))
    (hq₂ : ContinuousOn q₂ (Icc a b)) (hq_le : ∀ x ∈ Icc a b, q₂ x ≤ q₁ x)
    (hy₁ : IsLinearQuasiSLSolOn p s q₁ y₁ (Icc a b))
    (hx₁_ge : a ≤ x₁) (hx₁₂ : x₁ < x₂) (hx₂_le : x₂ ≤ b)
    (hy₁_x₁ : y₁ x₁ = 0) (hy₁_x₂ : y₁ x₂ = 0)
    (hy₁_ne : ∀ x ∈ Ioo x₁ x₂, y₁ x ≠ 0)
    (hy₂ : IsLinearQuasiSLSolOn p s q₂ y₂ (Icc a b))
    (hnt₂ : ∃ x₀ ∈ Icc a b, y₂ x₀ ≠ 0)
    (hstrict : y₂ x₁ ≠ 0 ∨ ∃ x ∈ Ioo x₁ x₂, q₂ x < q₁ x) :
    ∃ z ∈ Ioo x₁ x₂, y₂ z = 0 := by
  have hnt₂_sub := isLinearQuasiSLSolOn_nontrivial_sub hab hp hp_pos hs hq₂ hy₂
    hx₁_ge hx₁₂ hx₂_le hnt₂
  by_contra hno; push Not at hno
  have hsub : Icc x₁ x₂ ⊆ Icc a b := Icc_subset_Icc hx₁_ge hx₂_le
  have hy₁_sub := isLinearQuasiSLSolOn_mono_Icc hx₁_ge hx₁₂ hx₂_le hy₁
  have hy₂_sub := isLinearQuasiSLSolOn_mono_Icc hx₁_ge hx₁₂ hx₂_le hy₂
  obtain ⟨k₀, r₁, θ₁, hθ₁_x₁, hθ₁_x₂, hpr₁, _, _⟩ := phase_endpoint_sub_pi hx₁₂ (hp.mono hsub)
    (fun x hx ↦ hp_pos x (hsub hx)) (hs.mono hsub) (hq₁.mono hsub) hy₁_sub hy₁_x₁ hy₁_x₂ hy₁_ne
  obtain ⟨r₂, θ₂_raw, _, _, hpr₂_raw, hsub₂_raw, _⟩ :=
    exists_isLinearPruferSystemSolOn_of_nontrivial hx₁₂ (hp.mono hsub)
      (fun x hx ↦ hp_pos x (hsub hx)) (hs.mono hsub) (hq₂.mono hsub) hy₂_sub hnt₂_sub
  have hθ₁_d_icc : ∀ x ∈ Icc x₁ x₂,
      HasDerivWithinAt θ₁ (linearPruferPhaseRHS p s q₁ x (θ₁ x)) (Icc x₁ x₂) x :=
    fun x hx ↦ (isLinearPruferSystemSolOn_iff.mp hpr₁ x hx).2
  have hθ₂_raw_d : ∀ x ∈ Icc x₁ x₂,
      HasDerivWithinAt θ₂_raw (linearPruferPhaseRHS p s q₂ x (θ₂_raw x)) (Icc x₁ x₂) x :=
    fun x hx ↦ (isLinearPruferSystemSolOn_iff.mp hpr₂_raw x hx).2
  let m : ℤ := ⌊(k₀ * Real.pi - θ₂_raw x₁) / Real.pi⌋
  let θ₂ : ℝ → ℝ := fun x ↦ θ₂_raw x + m * Real.pi
  have hθ₂_cont : ContinuousOn θ₂ (Icc x₁ x₂) := fun x hx ↦
    ((hθ₂_raw_d x hx).add_const (m * Real.pi)).continuousWithinAt
  have hθ₁_cont : ContinuousOn θ₁ (Icc x₁ x₂) := fun x hx ↦ (hθ₁_d_icc x hx).continuousWithinAt
  have hθ₂_d : ∀ x ∈ Ioo x₁ x₂,
      HasDerivAt θ₂ (linearPruferPhaseRHS p s q₂ x (θ₂ x)) x := fun x hx ↦ by
    have hd := ((hθ₂_raw_d x (Ioo_subset_Icc_self hx)).add_const (m * Real.pi)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
    rwa [linearPruferPhaseRHS_add_int_mul_pi]
  have hθ₁_d : ∀ x ∈ Ioo x₁ x₂,
      HasDerivAt θ₁ (linearPruferPhaseRHS p s q₁ x (θ₁ x)) x := fun x hx ↦
    (hθ₁_d_icc x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hθ₂_x₁_gt : (k₀ - 1 : ℤ) * Real.pi < θ₂ x₁ := by
    have hlt := Int.lt_floor_add_one ((k₀ * Real.pi - θ₂_raw x₁) / Real.pi)
    rw [div_lt_iff₀ Real.pi_pos] at hlt; dsimp only [θ₂]; push_cast; linarith
  have hθ₂_x₁_le : θ₂ x₁ ≤ k₀ * Real.pi := by
    have hle := Int.floor_le ((k₀ * Real.pi - θ₂_raw x₁) / Real.pi)
    rw [le_div_iff₀ Real.pi_pos] at hle; dsimp only [θ₂]; linarith
  obtain ⟨K, hK, hLip⟩ := linearPruferPhaseRHS_lipschitz_Icc hx₁₂.le (hp.mono hsub)
    (fun x hx ↦ hp_pos x (hsub hx)) (hs.mono hsub) (hq₁.mono hsub)
  have hrhs_le : ∀ t ∈ Icc x₁ x₂, ∀ θVal : ℝ,
      linearPruferPhaseRHS p s q₂ t θVal ≤ linearPruferPhaseRHS p s q₁ t θVal := fun t ht θVal ↦ by
    simp only [linearPruferPhaseRHS_apply]; nlinarith [hq_le t (hsub ht), sq_nonneg (Real.sin θVal)]
  have hθ₂_end_lt : θ₂ x₂ < (k₀ - 1 : ℤ) * Real.pi := by
    rcases hstrict with hy₂_ne_x₁ | ⟨x₀, hx₀, hq_lt⟩
    · have hlt_init : θ₂ x₁ < θ₁ x₁ := by
        rw [hθ₁_x₁]; refine lt_of_le_of_ne hθ₂_x₁_le (fun heq ↦ hy₂_ne_x₁ ?_)
        rw [(pruferSubstitutionOn_iff.mp hsub₂_raw x₁ (left_mem_Icc.mpr hx₁₂.le)).2,
          sin_eq_zero_of_add_int_mul_pi_eq heq, mul_zero]
      have hlt := ODE.ode_comparison_lt_of_lt hK hθ₂_cont hθ₁_cont hθ₂_d hθ₁_d
        (fun t ht y₁' y₂' ↦ hLip t (Ioo_subset_Icc_self ht) y₁' y₂')
        (fun t ht ↦ hrhs_le t (Ioo_subset_Icc_self ht) (θ₂ t))
        (fun _ _ ↦ le_rfl) hlt_init x₂ (right_mem_Icc.mpr hx₁₂.le)
      rwa [hθ₁_x₂] at hlt
    · have hle_x₀ := ODE.ode_comparison_le_of_le hK hθ₂_cont hθ₁_cont hθ₂_d hθ₁_d
        (fun t ht y₁' y₂' hy' ↦ (le_abs_self _).trans <| by
          simpa only [abs_of_nonneg (sub_nonneg.mpr hy')] using
            hLip t (Ioo_subset_Icc_self ht) y₁' y₂')
        (fun t ht ↦ hrhs_le t (Ioo_subset_Icc_self ht) (θ₂ t))
        (fun _ _ ↦ le_rfl) (hθ₁_x₁ ▸ hθ₂_x₁_le) x₀ (Ioo_subset_Icc_self hx₀)
      have hsin_x₀ : Real.sin (θ₂ x₀) ≠ 0 := by
        have h1 := Real.sin_add_int_mul_pi (θ₂_raw x₀) m
        change Real.sin (θ₂ x₀) = (-1 : ℝ) ^ m * Real.sin (θ₂_raw x₀) at h1
        rw [h1]; refine mul_ne_zero (zpow_ne_zero m (by norm_num)) (fun hs0 ↦ hno x₀ hx₀ ?_)
        rw [(pruferSubstitutionOn_iff.mp hsub₂_raw x₀ (Ioo_subset_Icc_self hx₀)).2, hs0, mul_zero]
      have hcont_diff : ContinuousWithinAt (fun t ↦ q₁ t - q₂ t) (Icc x₁ x₂) x₀ :=
        (hq₁.mono hsub x₀ (Ioo_subset_Icc_self hx₀)).sub
          (hq₂.mono hsub x₀ (Ioo_subset_Icc_self hx₀))
      have hev_q := hcont_diff.eventually (lt_mem_nhds (sub_pos.mpr hq_lt))
      have hev_s : ∀ᶠ t in 𝓝 x₀, Real.sin (θ₂ t) ≠ 0 :=
        (Real.continuous_sin.continuousAt.comp
          ((hθ₂_cont x₀ (Ioo_subset_Icc_self hx₀)).continuousAt
            (Icc_mem_nhds hx₀.1 hx₀.2))).eventually_ne hsin_x₀
      rw [eventually_nhdsWithin_iff] at hev_q
      obtain ⟨δ₁, hδ₁, hq_ball⟩ := Metric.eventually_nhds_iff.mp hev_q
      obtain ⟨δ₂, hδ₂, hs_ball⟩ := Metric.eventually_nhds_iff.mp hev_s
      have hmin_gt : x₀ < min x₂ (x₀ + min δ₁ δ₂) := lt_min hx₀.2 (by linarith [lt_min hδ₁ hδ₂])
      let c := (x₀ + min x₂ (x₀ + min δ₁ δ₂)) / 2
      have hc_gt : x₀ < c := by dsimp only [c]; linarith
      have hc_lt : c < min x₂ (x₀ + min δ₁ δ₂) := by dsimp only [c]; linarith
      have hc_lt_x₂ : c < x₂ := hc_lt.trans_le (min_le_left _ _)
      have hsub_c : Icc x₀ c ⊆ Icc x₁ x₂ := Icc_subset_Icc hx₀.1.le hc_lt_x₂.le
      have hlt_c := ODE.ode_comparison_lt_of_le_of_strict hK
        (hθ₂_cont.mono hsub_c) (hθ₁_cont.mono hsub_c)
        (fun t ht ↦ hθ₂_d t ⟨lt_trans hx₀.1 ht.1, lt_trans ht.2 hc_lt_x₂⟩)
        (fun t ht ↦ hθ₁_d t ⟨lt_trans hx₀.1 ht.1, lt_trans ht.2 hc_lt_x₂⟩)
        (fun t ht y₁' y₂' ↦ hLip t (hsub_c (Ioo_subset_Icc_self ht)) y₁' y₂')
        (fun t ht ↦ by
          have ht_icc := hsub_c (Ioo_subset_Icc_self ht)
          have hdist : dist t x₀ < min δ₁ δ₂ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
            linarith [lt_of_lt_of_le (lt_trans ht.2 hc_lt) (min_le_right _ _)]
          have hqt : q₂ t < q₁ t := by
            linarith [hq_ball (lt_of_lt_of_le hdist (min_le_left _ _)) ht_icc]
          have hst : Real.sin (θ₂ t) ≠ 0 :=
            hs_ball (lt_of_lt_of_le hdist (min_le_right _ _))
          simp only [linearPruferPhaseRHS_apply]
          nlinarith [sq_pos_of_ne_zero hst])
        (fun _ _ ↦ le_rfl) hle_x₀ c (right_mem_Ioc.mpr hc_gt)
      have hsub_end : Icc c x₂ ⊆ Icc x₁ x₂ :=
        Icc_subset_Icc (le_of_lt (lt_trans hx₀.1 hc_gt)) le_rfl
      have hlt := ODE.ode_comparison_lt_of_lt hK
        (hθ₂_cont.mono hsub_end) (hθ₁_cont.mono hsub_end)
        (fun t ht ↦ hθ₂_d t ⟨lt_trans (lt_trans hx₀.1 hc_gt) ht.1, ht.2⟩)
        (fun t ht ↦ hθ₁_d t ⟨lt_trans (lt_trans hx₀.1 hc_gt) ht.1, ht.2⟩)
        (fun t ht y₁' y₂' ↦ hLip t (hsub_end (Ioo_subset_Icc_self ht)) y₁' y₂')
        (fun t ht ↦ hrhs_le t (hsub_end (Ioo_subset_Icc_self ht)) (θ₂ t))
        (fun _ _ ↦ le_rfl) hlt_c x₂ (right_mem_Icc.mpr hc_lt_x₂.le)
      rwa [hθ₁_x₂] at hlt
  obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc' hx₁₂.le hθ₂_cont
    ⟨hθ₂_end_lt.le, hθ₂_x₁_gt.le⟩
  have hz1 : x₁ < z := by
    rcases eq_or_lt_of_le hz_icc.1 with rfl | hgt
    · linarith
    · exact hgt
  have hz2 : z < x₂ := by
    rcases eq_or_lt_of_le hz_icc.2 with rfl | hlt
    · linarith
    · exact hlt
  refine hno z ⟨hz1, hz2⟩ ?_
  rw [(pruferSubstitutionOn_iff.mp hsub₂_raw z hz_icc).2,
    sin_eq_zero_of_add_int_mul_pi_eq hz_eq, mul_zero]

/-! ### 3. Spectral Prüfer Phase and Monotonicity of Zeros (Theorem 3.2) -/

/-- Canonical linear Prüfer phase solution `θ_λ` on `[a, b]` for
`-(p(y' + s y))' + s p(y' + s y) + q y = λ ω y` with initial value `θ_λ(a) = π`
(corresponding to `y(a) = 0`, `y'(a) > 0`). -/
noncomputable def eigenPhaseFun (p s q ω : ℝ → ℝ) (lam a b : ℝ) : ℝ → ℝ :=
  @dite _ (a ≤ b ∧ ContinuousOn p (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < p x) ∧
      ContinuousOn s (Icc a b) ∧ ContinuousOn q (Icc a b) ∧ ContinuousOn ω (Icc a b))
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_linearPruferPhase_Icc h.2.1 h.2.2.1 h.2.2.2.1
      (h.2.2.2.2.1.sub (continuousOn_const.mul h.2.2.2.2.2) :
        ContinuousOn (fun t ↦ q t - lam * ω t) (Icc a b))
      (left_mem_Icc.mpr h.1) Real.pi))
    (fun _ ↦ fun _ ↦ Real.pi)

theorem eigenPhaseFun_def (p s q ω : ℝ → ℝ) (lam a b : ℝ) :
    eigenPhaseFun p s q ω lam a b =
      @dite _ (a ≤ b ∧ ContinuousOn p (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < p x) ∧
          ContinuousOn s (Icc a b) ∧ ContinuousOn q (Icc a b) ∧ ContinuousOn ω (Icc a b))
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose (existsUnique_linearPruferPhase_Icc h.2.1 h.2.2.1 h.2.2.2.1
          (h.2.2.2.2.1.sub (continuousOn_const.mul h.2.2.2.2.2) :
            ContinuousOn (fun t ↦ q t - lam * ω t) (Icc a b))
          (left_mem_Icc.mpr h.1) Real.pi))
        (fun _ ↦ fun _ ↦ Real.pi) := by rfl

private lemma eigenPhaseFun_spec {p s q ω : ℝ → ℝ} {lam a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) :
    ContinuousOn (eigenPhaseFun p s q ω lam a b) (Icc a b) ∧
      eigenPhaseFun p s q ω lam a b a = Real.pi ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt (eigenPhaseFun p s q ω lam a b)
        (linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x
          (eigenPhaseFun p s q ω lam a b x)) (Icc a b) x) ∧
      ∀ θ : ℝ → ℝ, θ a = Real.pi →
        (∀ x ∈ Icc a b, HasDerivWithinAt θ
          (linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x (θ x)) (Icc a b) x) →
        EqOn θ (eigenPhaseFun p s q ω lam a b) (Icc a b) := by
  have h : a ≤ b ∧ ContinuousOn p (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < p x) ∧
      ContinuousOn s (Icc a b) ∧ ContinuousOn q (Icc a b) ∧ ContinuousOn ω (Icc a b) :=
    ⟨hab, hp, hp_pos, hs, hq, hω⟩
  have hq_lam : ContinuousOn (fun t ↦ q t - lam * ω t) (Icc a b) :=
    hq.sub (continuousOn_const.mul hω)
  have heq : eigenPhaseFun p s q ω lam a b =
      Classical.choose (existsUnique_linearPruferPhase_Icc h.2.1 h.2.2.1 h.2.2.2.1
        (h.2.2.2.2.1.sub (continuousOn_const.mul h.2.2.2.2.2) :
          ContinuousOn (fun t ↦ q t - lam * ω t) (Icc a b))
        (left_mem_Icc.mpr h.1) Real.pi) := by
    rw [eigenPhaseFun_def]
    split_ifs
    rfl
  rw [heq]
  exact Classical.choose_spec (existsUnique_linearPruferPhase_Icc h.2.1 h.2.2.1 h.2.2.2.1
    hq_lam (left_mem_Icc.mpr h.1) Real.pi)

theorem eigenPhaseFun_continuousOn {p s q ω : ℝ → ℝ} {lam a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) :
    ContinuousOn (eigenPhaseFun p s q ω lam a b) (Icc a b) :=
  (eigenPhaseFun_spec hab hp hp_pos hs hq hω).1

theorem eigenPhaseFun_init {p s q ω : ℝ → ℝ} {lam a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) :
    eigenPhaseFun p s q ω lam a b a = Real.pi :=
  (eigenPhaseFun_spec hab hp hp_pos hs hq hω).2.1

theorem eigenPhaseFun_hasDerivWithinAt {p s q ω : ℝ → ℝ} {lam a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt (eigenPhaseFun p s q ω lam a b)
      (linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x
        (eigenPhaseFun p s q ω lam a b x)) (Icc a b) x :=
  (eigenPhaseFun_spec hab hp hp_pos hs hq hω).2.2.1

theorem eigenPhaseFun_eqOn_of_hasDerivWithinAt {p s q ω θ : ℝ → ℝ} {lam a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hθa : θ a = Real.pi)
    (hθd : ∀ x ∈ Icc a b, HasDerivWithinAt θ
      (linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x (θ x)) (Icc a b) x) :
    EqOn θ (eigenPhaseFun p s q ω lam a b) (Icc a b) :=
  (eigenPhaseFun_spec hab hp hp_pos hs hq hω).2.2.2 θ hθa hθd

/-- **Strict anti-monotonicity of the spectral Prüfer phase in `λ`**: if `lam < μ` and `ω > 0`,
then `eigenPhaseFun p s q ω μ a b x < eigenPhaseFun p s q ω lam a b x` for every `x ∈ (a, b]`. -/
theorem eigenPhaseFun_strictAnti_lam {p s q ω : ℝ → ℝ} {a b lam μ : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x)
    (hlam : lam < μ) :
    ∀ x ∈ Ioc a b,
      eigenPhaseFun p s q ω μ a b x < eigenPhaseFun p s q ω lam a b x := by
  let θ₁ := eigenPhaseFun p s q ω μ a b
  let θ₂ := eigenPhaseFun p s q ω lam a b
  have hθ₁_c := eigenPhaseFun_continuousOn (lam := μ) hab.le hp hp_pos hs hq hω
  have hθ₂_c := eigenPhaseFun_continuousOn (lam := lam) hab.le hp hp_pos hs hq hω
  have hθ₁_a := eigenPhaseFun_init (lam := μ) hab.le hp hp_pos hs hq hω
  have hθ₂_a := eigenPhaseFun_init (lam := lam) hab.le hp hp_pos hs hq hω
  have hθ₁_d := eigenPhaseFun_hasDerivWithinAt (lam := μ) hab.le hp hp_pos hs hq hω
  have hθ₂_d := eigenPhaseFun_hasDerivWithinAt (lam := lam) hab.le hp hp_pos hs hq hω
  obtain ⟨K, hK, hLip0⟩ := linearPruferPhaseRHS_lipschitz_Icc hab.le hp hp_pos hs
    (hq.sub (continuousOn_const.mul hω))
  have hLip_lam : ∀ t ∈ Icc a b, ∀ θ₁ θ₂ : ℝ,
      |linearPruferPhaseRHS p s (fun r ↦ q r - lam * ω r) t θ₁ -
        linearPruferPhaseRHS p s (fun r ↦ q r - lam * ω r) t θ₂| ≤ K * |θ₁ - θ₂| := hLip0
  have hrhs_le : ∀ t ∈ Icc a b, ∀ θ : ℝ,
      linearPruferPhaseRHS p s (fun r ↦ q r - μ * ω r) t θ ≤
        linearPruferPhaseRHS p s (fun r ↦ q r - lam * ω r) t θ := fun t ht θ ↦ by
    simp only [linearPruferPhaseRHS_apply]
    have h1 : (q t - μ * ω t) * Real.sin θ ^ 2 ≤ (q t - lam * ω t) * Real.sin θ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [hω_pos t ht]) (sq_nonneg _)
    linarith
  have hθ₁_da : HasDerivWithinAt θ₁ (-(1 / p a)) (Icc a b) a := by
    have hd := hθ₁_d a (left_mem_Icc.mpr hab.le)
    rw [hθ₁_a, show Real.pi = (1 : ℤ) * Real.pi by norm_num,
      linearPruferPhaseRHS_int_mul_pi] at hd
    exact hd
  obtain ⟨δ₁, hδ₁, hlt₁⟩ := exists_lt_right_of_hasDerivWithinAt_neg hθ₁_da
    (neg_lt_zero.mpr (one_div_pos.mpr (hp_pos a (left_mem_Icc.mpr hab.le))))
  have hev_pos := (hθ₁_c a (left_mem_Icc.mpr hab.le)).eventually
    (lt_mem_nhds (by rw [hθ₁_a]; exact Real.pi_pos))
  rw [eventually_nhdsWithin_iff] at hev_pos
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hev_pos
  intro x hx
  have hmin_gt : a < min x (a + min δ₁ δ₂) := lt_min hx.1 (by linarith [lt_min hδ₁ hδ₂])
  let c := (a + min x (a + min δ₁ δ₂)) / 2
  have hc_gt : a < c := by dsimp only [c]; linarith
  have hc_lt : c < min x (a + min δ₁ δ₂) := by dsimp only [c]; linarith
  have hc_le_x : c ≤ x := (hc_lt.trans_le (min_le_left _ _)).le
  have hsub_c : Icc a c ⊆ Icc a b := Icc_subset_Icc_right (hc_le_x.trans hx.2)
  have hlt_c := ODE.ode_comparison_lt_of_le_of_strict hK
    (hθ₁_c.mono hsub_c) (hθ₂_c.mono hsub_c)
    (fun t ht ↦ (hθ₁_d t (hsub_c (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le (hc_le_x.trans hx.2))))
    (fun t ht ↦ (hθ₂_d t (hsub_c (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le (hc_le_x.trans hx.2))))
    (fun t ht y₁ y₂ ↦ hLip_lam t (hsub_c (Ioo_subset_Icc_self ht)) y₁ y₂)
    (fun t ht ↦ by
      have ht_icc := hsub_c (Ioo_subset_Icc_self ht)
      have hdist : dist t a < min δ₁ δ₂ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        linarith [lt_of_lt_of_le (ht.2.trans hc_lt) (min_le_right _ _)]
      have ht_lt_δ₁ : t < a + δ₁ := by
        have h1 : t - a < δ₁ := by
          have h2 : dist t a < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
          rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)] at h2
        linarith
      have ht_mem₁ : t ∈ Ioo a (min b (a + δ₁)) :=
        ⟨ht.1, lt_min ((ht.2.trans hc_lt).trans_le ((min_le_left _ _).trans hx.2)) ht_lt_δ₁⟩
      have hlt_pi : θ₁ t < Real.pi := by rw [← hθ₁_a]; exact hlt₁ t ht_mem₁
      have hpos : 0 < θ₁ t := hball₂ (lt_of_lt_of_le hdist (min_le_right _ _)) ht_icc
      have hsin : Real.sin (θ₁ t) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne'
      simp only [linearPruferPhaseRHS_apply]
      have h1 : (q t - μ * ω t) * Real.sin (θ₁ t) ^ 2 <
          (q t - lam * ω t) * Real.sin (θ₁ t) ^ 2 :=
        mul_lt_mul_of_pos_right (by nlinarith [hω_pos t ht_icc]) (sq_pos_of_ne_zero hsin)
      linarith)
    (fun _ _ ↦ le_rfl) (by rw [hθ₁_a, hθ₂_a]) c (right_mem_Ioc.mpr hc_gt)
  have hsub_x : Icc c x ⊆ Icc a b := Icc_subset_Icc hc_gt.le hx.2
  exact ODE.ode_comparison_lt_of_lt hK (hθ₁_c.mono hsub_x) (hθ₂_c.mono hsub_x)
    (fun t ht ↦ (hθ₁_d t (hsub_x (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds (hc_gt.trans ht.1) (ht.2.trans_le hx.2)))
    (fun t ht ↦ (hθ₂_d t (hsub_x (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds (hc_gt.trans ht.1) (ht.2.trans_le hx.2)))
    (fun t ht y₁ y₂ ↦ hLip_lam t (hsub_x (Ioo_subset_Icc_self ht)) y₁ y₂)
    (fun t ht ↦ hrhs_le t (hsub_x (Ioo_subset_Icc_self ht)) (θ₁ t))
    (fun _ _ ↦ le_rfl) hlt_c x (right_mem_Icc.mpr hc_le_x)

/-- `IsKthEigenZero p s q ω a b lam k x` asserts that `1 ≤ k`, `x ∈ (a, b]`, and `x` is the
`k`-th zero in `(a, b]` of the nontrivial solution `y` of
`-(p(y' + s y))' + s p(y' + s y) + q y = λ ω y` satisfying `y(a) = 0` and `y'(a) > 0`. -/
def IsKthEigenZero (p s q ω : ℝ → ℝ) (a b lam : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  1 ≤ k ∧ x ∈ Ioc a b ∧
    ∃ y : ℝ → ℝ, IsQuasiSLEigenSolOn p s q ω lam y (Icc a b) ∧
      y a = 0 ∧ 0 < derivWithin y (Icc a b) a ∧ y x = 0 ∧
      ∃ S : Finset ℝ, (∀ t, t ∈ S ↔ t ∈ Ioc a x ∧ y t = 0) ∧ S.card = k

theorem isKthEigenZero_def (p s q ω : ℝ → ℝ) (a b lam : ℝ) (k : ℕ) (x : ℝ) :
    IsKthEigenZero p s q ω a b lam k x = (1 ≤ k ∧ x ∈ Ioc a b ∧
      ∃ y : ℝ → ℝ, IsQuasiSLEigenSolOn p s q ω lam y (Icc a b) ∧
        y a = 0 ∧ 0 < derivWithin y (Icc a b) a ∧ y x = 0 ∧
        ∃ S : Finset ℝ, (∀ t, t ∈ S ↔ t ∈ Ioc a x ∧ y t = 0) ∧ S.card = k) := by rfl

theorem isKthEigenZero_iff {p s q ω : ℝ → ℝ} {a b lam : ℝ} {k : ℕ} {x : ℝ} :
    IsKthEigenZero p s q ω a b lam k x ↔ 1 ≤ k ∧ x ∈ Ioc a b ∧
      ∃ y : ℝ → ℝ, IsQuasiSLEigenSolOn p s q ω lam y (Icc a b) ∧
        y a = 0 ∧ 0 < derivWithin y (Icc a b) a ∧ y x = 0 ∧
        ∃ S : Finset ℝ, (∀ t, t ∈ S ↔ t ∈ Ioc a x ∧ y t = 0) ∧ S.card = k := by rfl

private lemma phase_strict_below_after_int_mul_pi {p s q θ : ℝ → ℝ} {a b t₀ : ℝ}
    (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hθ_c : ContinuousOn θ (Icc a b))
    (hθ_d : ∀ x ∈ Icc a b, HasDerivWithinAt θ (linearPruferPhaseRHS p s q x (θ x)) (Icc a b) x)
    (ht₀ : t₀ ∈ Icc a b) {m : ℤ} (hm : θ t₀ ≤ m * Real.pi) :
    ∀ t ∈ Ioc t₀ b, θ t < m * Real.pi := by
  intro t ht
  by_contra hge; push Not at hge
  have hw₀_lt_pi : ∃ w₀ ∈ Ioo t₀ t, θ w₀ < m * Real.pi := by
    rcases lt_or_eq_of_le hm with hlt | heq
    · have hle_nhds : 𝓝[>] t₀ ≤ 𝓝[Icc a b] t₀ :=
        (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT (ht.1.trans_le ht.2))).trans
          (nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht₀.1)))
      have htend : Tendsto θ (𝓝[>] t₀) (𝓝 (θ t₀)) := (hθ_c t₀ ht₀).mono_left hle_nhds
      have hev := htend.eventually (gt_mem_nhds hlt)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hmin_gt : t₀ < min t (t₀ + δ) := lt_min ht.1 (by linarith)
      let w₀ := (t₀ + min t (t₀ + δ)) / 2
      have hw₀_gt : t₀ < w₀ := by dsimp only [w₀]; linarith
      have hw₀_lt : w₀ < min t (t₀ + δ) := by dsimp only [w₀]; linarith
      have hdist : dist w₀ t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw₀_gt)]
        linarith [lt_of_lt_of_le hw₀_lt (min_le_right t (t₀ + δ))]
      exact ⟨w₀, ⟨hw₀_gt, hw₀_lt.trans_le (min_le_left _ _)⟩, hball hdist hw₀_gt⟩
    · have hda : HasDerivWithinAt θ (-(1 / p t₀)) (Icc t₀ b) t₀ :=
        ((hθ_d t₀ ht₀).mono (Icc_subset_Icc_left ht₀.1)).congr_deriv
          (by rw [heq, linearPruferPhaseRHS_int_mul_pi])
      obtain ⟨δ, hδ, hlt_r⟩ := exists_lt_right_of_hasDerivWithinAt_neg hda
        (neg_lt_zero.mpr (one_div_pos.mpr (hp_pos t₀ ht₀)))
      have hmin_gt : t₀ < min t (t₀ + δ) := lt_min ht.1 (by linarith)
      let w₀ := (t₀ + min t (t₀ + δ)) / 2
      have hw₀_gt : t₀ < w₀ := by dsimp only [w₀]; linarith
      have hw₀_lt : w₀ < min t (t₀ + δ) := by dsimp only [w₀]; linarith
      have hw₀_lt_b : w₀ < b := (hw₀_lt.trans_le (min_le_left _ _)).trans_le ht.2
      have hlt_w₀ :=
        hlt_r w₀ ⟨hw₀_gt, lt_min hw₀_lt_b (by linarith [lt_of_lt_of_le hw₀_lt (min_le_right _ _)])⟩
      exact ⟨w₀, ⟨hw₀_gt, hw₀_lt.trans_le (min_le_left _ _)⟩, by linarith⟩
  obtain ⟨w₀, hw₀_ioo, hw₀_lt⟩ := hw₀_lt_pi
  have hw₀_ge_a : a ≤ w₀ := ht₀.1.trans hw₀_ioo.1.le
  let Z : Set ℝ := {s ∈ Icc w₀ t | m * Real.pi ≤ θ s}
  have hZ_bdd : BddBelow Z := ⟨w₀, fun _ hs ↦ hs.1.1⟩
  have hZ_ne : Z.Nonempty := ⟨t, ⟨hw₀_ioo.2.le, le_rfl⟩, hge⟩
  let s₀ := sInf Z
  have hs₀_ge : w₀ ≤ s₀ := le_csInf hZ_ne (fun _ hs ↦ hs.1.1)
  have hs₀_le : s₀ ≤ t := csInf_le hZ_bdd ⟨⟨hw₀_ioo.2.le, le_rfl⟩, hge⟩
  have hs₀_icc : s₀ ∈ Icc a b := ⟨hw₀_ge_a.trans hs₀_ge, hs₀_le.trans ht.2⟩
  have hZ_eq : Z = Icc w₀ t ∩ {z | m * Real.pi ≤ θ (projIcc w₀ t hw₀_ioo.2.le z)} := by
    ext z; simp only [Z, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun ⟨hz1, hz2⟩ ↦ ⟨hz1, by simpa [projIcc_of_mem hw₀_ioo.2.le hz1] using hz2⟩,
      fun ⟨hz1, hz2⟩ ↦ ⟨hz1, by simpa [projIcc_of_mem hw₀_ioo.2.le hz1] using hz2⟩⟩
  have hZ_closed : IsClosed Z := by
    rw [hZ_eq]
    exact isClosed_Icc.inter (isClosed_le continuous_const
      ((hθ_c.mono (Icc_subset_Icc hw₀_ge_a ht.2)).comp_continuous
        (continuous_subtype_val.comp (continuous_projIcc (h := hw₀_ioo.2.le)))
        fun z ↦ (projIcc w₀ t hw₀_ioo.2.le z).2))
  have hs₀_mem : s₀ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hs₀_gt : w₀ < s₀ := lt_of_le_of_ne hs₀_ge (fun heq ↦ by linarith [heq ▸ hs₀_mem.2])
  have hs₀_eq : θ s₀ = m * Real.pi := by
    refine le_antisymm ?_ hs₀_mem.2
    have hle_nhds : 𝓝[<] s₀ ≤ 𝓝[Icc a b] s₀ :=
      (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT (hw₀_ge_a.trans_lt hs₀_gt))).trans
        (nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs₀_icc.2)))
    have htend : Tendsto θ (𝓝[<] s₀) (𝓝 (θ s₀)) := (hθ_c s₀ hs₀_icc).mono_left hle_nhds
    exact le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsLT hs₀_gt] with w hw
      by_contra hwm; push Not at hwm
      exact not_lt.mpr (csInf_le hZ_bdd ⟨⟨hw.1.le, hw.2.le.trans hs₀_le⟩, hwm.le⟩) hw.2)
  have hda : HasDerivWithinAt θ (-(1 / p s₀)) (Icc a s₀) s₀ :=
    ((hθ_d s₀ hs₀_icc).mono (Icc_subset_Icc_right hs₀_icc.2)).congr_deriv
      (by rw [hs₀_eq, linearPruferPhaseRHS_int_mul_pi])
  obtain ⟨δ, hδ, hgt_l⟩ := exists_gt_left_of_hasDerivWithinAt_neg hda
    (neg_lt_zero.mpr (one_div_pos.mpr (hp_pos s₀ hs₀_icc)))
  have hmax_lt : max w₀ (s₀ - δ) < s₀ := max_lt hs₀_gt (by linarith)
  let w := (max w₀ (s₀ - δ) + s₀) / 2
  have hw_lt : w < s₀ := by dsimp only [w]; linarith
  have hw_gt : max w₀ (s₀ - δ) < w := by dsimp only [w]; linarith
  have hw_gt_a : a < w := hw₀_ge_a.trans_lt ((le_max_left _ _).trans_lt hw_gt)
  have hgt_w := hgt_l w ⟨max_lt hw_gt_a (by linarith [le_max_right w₀ (s₀ - δ)]), hw_lt⟩
  have hw_memZ : w ∈ Z := ⟨⟨(le_max_left _ _).trans hw_gt.le, hw_lt.le.trans hs₀_le⟩, by linarith⟩
  linarith [csInf_le hZ_bdd hw_memZ]

private lemma card_zeros_eq_of_eigenPhaseFun {p s q ω y r θ : ℝ → ℝ} {a b lam x : ℝ} (hab : a < b)
    (hp_pos : ∀ t ∈ Icc a b, 0 < p t)
    (hθ_c : ContinuousOn θ (Icc a b))
    (hθ_a : θ a = Real.pi)
    (hθ_d : ∀ t ∈ Icc a b, HasDerivWithinAt θ
      (linearPruferPhaseRHS p s (fun v ↦ q v - lam * ω v) t (θ t)) (Icc a b) t)
    (hsub : PruferSubstitutionOn p s y r θ (Icc a b))
    (hr_pos : ∀ t ∈ Icc a b, 0 < r t)
    (hx : x ∈ Ioc a b) {k : ℕ} (hk : 1 ≤ k) (hθ_x : θ x = (1 - (k : ℝ)) * Real.pi) :
    ∃ S : Finset ℝ, (∀ t, t ∈ S ↔ t ∈ Ioc a x ∧ y t = 0) ∧ S.card = k := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hsub' : ∀ t ∈ Icc a b, y t = r t * Real.sin (θ t) :=
    fun t ht ↦ (pruferSubstitutionOn_iff.mp hsub t ht).2
  have hbelow_pi : ∀ t ∈ Ioc a b, θ t < Real.pi := fun t ht ↦ by
    simpa using phase_strict_below_after_int_mul_pi hp_pos hθ_c hθ_d ha_mem
      (m := 1) (by simp [hθ_a]) t ht
  have hex_j : ∀ j ∈ Finset.Icc 1 k, ∃! t ∈ Ioc a x, θ t = (1 - (j : ℝ)) * Real.pi := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hle_x : θ x ≤ (1 - (j : ℝ)) * Real.pi := by
      rw [hθ_x]; have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
      nlinarith [Real.pi_pos]
    have hgt_a : (1 - (j : ℝ)) * Real.pi < θ a := by
      rw [hθ_a]; have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
      nlinarith [Real.pi_pos]
    obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc' hx.1.le
      (hθ_c.mono (Icc_subset_Icc_right hx.2)) ⟨hle_x, hgt_a.le⟩
    have ht_gt : a < t := by
      rcases eq_or_lt_of_le ht_icc.1 with rfl | hgt
      · linarith
      · exact hgt
    refine ⟨t, ⟨⟨ht_gt, ht_icc.2⟩, ht_eq⟩, fun t' ⟨ht'_ioc, ht'_eq⟩ ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := phase_strict_below_after_int_mul_pi hp_pos hθ_c hθ_d
        ⟨ht'_ioc.1.le, ht'_ioc.2.trans hx.2⟩ (m := 1 - (j : ℤ))
        (by push_cast; exact ht'_eq.le) t ⟨hlt, ht_icc.2.trans hx.2⟩
      push_cast at h1; linarith
    · have h1 := phase_strict_below_after_int_mul_pi hp_pos hθ_c hθ_d
        ⟨ht_icc.1, ht_icc.2.trans hx.2⟩ (m := 1 - (j : ℤ))
        (by push_cast; exact ht_eq.le) t' ⟨hgt, ht'_ioc.2.trans hx.2⟩
      push_cast at h1; linarith
  choose f hf_mem hf_uniq using hex_j
  let S : Finset ℝ := (Finset.Icc 1 k).attach.image (fun j ↦ f j.1 j.2)
  refine ⟨S, fun t ↦ ⟨fun ht ↦ ?_, fun ⟨ht_ioc, hyt⟩ ↦ ?_⟩, ?_⟩
  · obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨(hf_mem j hj).1, ?_⟩
    have ht_icc : f j hj ∈ Icc a b := ⟨(hf_mem j hj).1.1.le, (hf_mem j hj).1.2.trans hx.2⟩
    rw [hsub' _ ht_icc, (hf_mem j hj).2,
      show (1 - (j : ℝ)) * Real.pi = ((1 - (j : ℤ)) : ℤ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi, mul_zero]
  · have ht_icc : t ∈ Icc a b := ⟨ht_ioc.1.le, ht_ioc.2.trans hx.2⟩
    obtain ⟨m, hm⟩ := (eq_zero_iff_exists_int_mul_pi_of_prufer_pos
      (hsub' t ht_icc) (hr_pos t ht_icc)).mp hyt
    have hm_lt1 : m < 1 := by
      have hlt := hbelow_pi t ⟨ht_ioc.1, ht_ioc.2.trans hx.2⟩
      rw [hm] at hlt
      have h1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
      exact Int.cast_lt.mp h1
    have hm_ge : (1 - (k : ℤ)) ≤ m := by
      by_contra hlt; push Not at hlt
      have h1 := phase_strict_below_after_int_mul_pi hp_pos hθ_c hθ_d ht_icc (m := m) hm.le
        x ⟨?_, hx.2⟩
      · rw [hθ_x] at h1
        have hcast : (m : ℝ) ≤ (1 - (k : ℝ)) - 1 := by
          have : m ≤ 1 - (k : ℤ) - 1 := by omega
          have h2 : (m : ℝ) ≤ ((1 - (k : ℤ) - 1 : ℤ) : ℝ) := Int.cast_le.mpr this
          push_cast at h2; exact h2
        nlinarith [Real.pi_pos]
      · rcases eq_or_lt_of_le ht_ioc.2 with rfl | htx
        · rw [hθ_x] at hm
          have heq : (m : ℝ) = 1 - (k : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hm.symm
          have hcast : (m : ℝ) = ((1 - (k : ℤ) : ℤ) : ℝ) := by push_cast; exact heq
          have : m = 1 - (k : ℤ) := Int.cast_injective hcast
          omega
        · exact htx
    let j : ℕ := (1 - m).toNat
    have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hteq : t = f j hj_mem := hf_uniq j hj_mem t ⟨ht_ioc, by
      rw [hm]; congr 1; exact_mod_cast (show m = 1 - (j : ℤ) by omega)⟩
    exact Finset.mem_image.mpr ⟨⟨j, hj_mem⟩, Finset.mem_attach _ _, hteq.symm⟩
  · have hinj : Function.Injective (fun j : {j // j ∈ Finset.Icc 1 k} ↦ f j.1 j.2) := by
      intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
      have h1 := (hf_mem j₁ hj₁).2
      have h2 := (hf_mem j₂ hj₂).2
      dsimp only at heq
      rw [heq] at h1
      have h3 : (1 - (j₁ : ℝ)) = 1 - (j₂ : ℝ) :=
        mul_right_cancel₀ Real.pi_ne_zero (h1.symm.trans h2)
      have h4 : (j₁ : ℝ) = (j₂ : ℝ) := by linarith
      ext; exact Nat.cast_injective h4
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Nat.card_Icc]
    omega

/-- **Phase characterization of the `k`-th eigenvalue zero**: for `1 ≤ k`, `x ∈ (a, b]` is
the `k`-th zero in `(a, b]` of the eigenfunction `y_λ` (`y_λ(a) = 0`, `y_λ'(a) > 0`) if and
only if `eigenPhaseFun p s q ω lam a b x = (1 - k) * π`. -/
theorem isKthEigenZero_iff_eigenPhaseFun {p s q ω : ℝ → ℝ} {a b lam : ℝ} {k : ℕ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ t ∈ Icc a b, 0 < p t)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hk : 1 ≤ k) (x : ℝ) :
    IsKthEigenZero p s q ω a b lam k x ↔
      x ∈ Ioc a b ∧ eigenPhaseFun p s q ω lam a b x = (1 - (k : ℝ)) * Real.pi := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hq_lam : ContinuousOn (fun t ↦ q t - lam * ω t) (Icc a b) :=
    hq.sub (continuousOn_const.mul hω)
  constructor
  · rintro ⟨_, hx, y, hsol, hya, hdy_pos, hyx, S, hS_mem, hS_card⟩
    have hsol_lin : IsLinearQuasiSLSolOn p s (fun t ↦ q t - lam * ω t) y (Icc a b) :=
      isQuasiSLEigenSolOn_iff.mp hsol
    have hqd_a : quasiDerivWithin s y (Icc a b) a = derivWithin y (Icc a b) a := by
      rw [quasiDerivWithin_apply, hya, mul_zero, add_zero]
    have hnt : ∃ x₀ ∈ Icc a b, y x₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 := derivWithin_eq_zero_of_eqOn_zero hab ha_mem hall
      linarith
    set u₀ := p a * quasiDerivWithin s y (Icc a b) a
    have hu₀_pos : 0 < u₀ := mul_pos (hp_pos a ha_mem) (hqd_a ▸ hdy_pos)
    have hcos₀ : -Real.sqrt (pruferAmplitudeSq p s y (Icc a b) a) * Real.cos Real.pi = u₀ := by
      rw [pruferAmplitudeSq_apply, hya, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
        Real.cos_pi, abs_of_pos hu₀_pos]; ring
    have hsin₀ : Real.sqrt (pruferAmplitudeSq p s y (Icc a b) a) * Real.sin Real.pi = y a := by
      rw [hya, Real.sin_pi, mul_zero]
    obtain ⟨r, θ, hθa, _, _, hpr, hsub, hr_pos⟩ :=
      exists_isLinearPruferSystemSolOn_of_init hab hp hp_pos hs hq_lam hsol_lin hnt hcos₀ hsin₀
    have hθ_d : ∀ t ∈ Icc a b, HasDerivWithinAt θ
        (linearPruferPhaseRHS p s (fun v ↦ q v - lam * ω v) t (θ t)) (Icc a b) t :=
      fun t ht ↦ (isLinearPruferSystemSolOn_iff.mp hpr t ht).2
    have hsub' : ∀ t ∈ Icc a b, y t = r t * Real.sin (θ t) :=
      fun t ht ↦ (pruferSubstitutionOn_iff.mp hsub t ht).2
    have hθ_eq := eigenPhaseFun_eqOn_of_hasDerivWithinAt (lam := lam) hab.le hp hp_pos hs hq hω
      hθa hθ_d
    have hθ_c : ContinuousOn θ (Icc a b) := fun t ht ↦ (hθ_d t ht).continuousWithinAt
    have hx_icc : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    obtain ⟨m, hm⟩ := (eq_zero_iff_exists_int_mul_pi_of_prufer_pos
      (hsub' x hx_icc) (hr_pos x hx_icc)).mp hyx
    have hbelow_pi : ∀ t ∈ Ioc a b, θ t < Real.pi := fun t ht ↦ by
      simpa using phase_strict_below_after_int_mul_pi hp_pos hθ_c hθ_d ha_mem
        (m := 1) (by simp [hθa]) t ht
    have hm_lt1 : m < 1 := by
      have hlt := hbelow_pi x hx
      rw [hm] at hlt
      have h1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
      exact Int.cast_lt.mp h1
    let j : ℕ := (1 - m).toNat
    have hj_ge1 : 1 ≤ j := by omega
    obtain ⟨S', hS'_mem, hS'_card⟩ := card_zeros_eq_of_eigenPhaseFun hab hp_pos hθ_c hθa
      hθ_d hsub hr_pos hx hj_ge1
      (by rw [hm]; congr 1; exact_mod_cast (show m = 1 - (j : ℤ) by omega))
    have hS_eq : S = S' := Finset.ext fun t ↦ (hS_mem t).trans (hS'_mem t).symm
    have hjk : j = k := by rw [← hS'_card, ← hS_eq, hS_card]
    refine ⟨hx, ?_⟩
    rw [← hθ_eq hx_icc, hm]; congr 1
    exact_mod_cast (show m = 1 - (k : ℤ) by omega)
  · rintro ⟨hx, hθ_x⟩
    have hx_icc : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    obtain ⟨y, _, hsol, hya, hqda, _⟩ :=
      existsUnique_linearQuasiSLSolOn_Icc hab hp hp_pos hs hq_lam ha_mem 0 1
    have hdya : derivWithin y (Icc a b) a = 1 := by
      have h1 := quasiDerivWithin_apply s y (Icc a b) a
      rw [hqda, hya, mul_zero, add_zero] at h1; exact h1.symm
    have hnt : ∃ x₀ ∈ Icc a b, y x₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 := derivWithin_eq_zero_of_eqOn_zero hab ha_mem hall
      linarith
    set u₀ := p a * quasiDerivWithin s y (Icc a b) a
    have hu₀_pos : 0 < u₀ := by dsimp only [u₀]; rw [hqda, mul_one]; exact hp_pos a ha_mem
    have hcos₀ : -Real.sqrt (pruferAmplitudeSq p s y (Icc a b) a) * Real.cos Real.pi = u₀ := by
      rw [pruferAmplitudeSq_apply, hya, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
        Real.cos_pi, abs_of_pos hu₀_pos]; ring
    have hsin₀ : Real.sqrt (pruferAmplitudeSq p s y (Icc a b) a) * Real.sin Real.pi = y a := by
      rw [hya, Real.sin_pi, mul_zero]
    obtain ⟨r, θ, hθa, _, _, hpr, hsub, hr_pos⟩ :=
      exists_isLinearPruferSystemSolOn_of_init hab hp hp_pos hs hq_lam hsol hnt hcos₀ hsin₀
    have hθ_d : ∀ t ∈ Icc a b, HasDerivWithinAt θ
        (linearPruferPhaseRHS p s (fun v ↦ q v - lam * ω v) t (θ t)) (Icc a b) t :=
      fun t ht ↦ (isLinearPruferSystemSolOn_iff.mp hpr t ht).2
    have hsub' : ∀ t ∈ Icc a b, y t = r t * Real.sin (θ t) :=
      fun t ht ↦ (pruferSubstitutionOn_iff.mp hsub t ht).2
    have hθ_eq := eigenPhaseFun_eqOn_of_hasDerivWithinAt (lam := lam) hab.le hp hp_pos hs hq hω
      hθa hθ_d
    have hθ_c : ContinuousOn θ (Icc a b) := fun t ht ↦ (hθ_d t ht).continuousWithinAt
    have hθ_x' : θ x = (1 - (k : ℝ)) * Real.pi := (hθ_eq hx_icc).trans hθ_x
    have hyx : y x = 0 := by
      rw [hsub' x hx_icc, hθ_x',
        show (1 - (k : ℝ)) * Real.pi = ((1 - (k : ℤ)) : ℤ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi, mul_zero]
    obtain ⟨S, hS_mem, hS_card⟩ := card_zeros_eq_of_eigenPhaseFun hab hp_pos hθ_c hθa
      hθ_d hsub hr_pos hx hk hθ_x'
    exact ⟨hk, hx, y, isQuasiSLEigenSolOn_iff.mpr hsol, hya, by linarith, hyx, S, hS_mem, hS_card⟩

/-- **Strict monotonicity of eigenvalue zeros with respect to `λ`**: for `lam < μ` and `1 ≤ k`,
if `x₁ ∈ (a, b]` is the `k`-th zero of `y_λ` (`y_λ(a) = 0`, `y_λ'(a) > 0`), then `y_μ` has a
`k`-th zero `x₂ ∈ (a, b]` satisfying `x₂ < x₁`. -/
theorem eigen_zero_strict_anti_lam {p s q ω : ℝ → ℝ} {a b lam μ x₁ : ℝ} {k : ℕ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ t ∈ Icc a b, 0 < p t)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ t ∈ Icc a b, 0 < ω t)
    (hlam : lam < μ) (hk : 1 ≤ k) (hx₁ : IsKthEigenZero p s q ω a b lam k x₁) :
    ∃ x₂ ∈ Ioc a b, IsKthEigenZero p s q ω a b μ k x₂ ∧ x₂ < x₁ := by
  obtain ⟨hx₁_ioc, hθ_lam⟩ :=
    (isKthEigenZero_iff_eigenPhaseFun hab hp hp_pos hs hq hω hk x₁).mp hx₁
  have hlt_x₁ : eigenPhaseFun p s q ω μ a b x₁ < (1 - (k : ℝ)) * Real.pi := by
    rw [← hθ_lam]; exact eigenPhaseFun_strictAnti_lam hab hp hp_pos hs hq hω hω_pos hlam x₁ hx₁_ioc
  have hgt_a : (1 - (k : ℝ)) * Real.pi < eigenPhaseFun p s q ω μ a b a := by
    rw [eigenPhaseFun_init hab.le hp hp_pos hs hq hω]
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    nlinarith [Real.pi_pos]
  obtain ⟨x₂, hx₂_icc, hθ_mu⟩ := intermediate_value_Icc' hx₁_ioc.1.le
    ((eigenPhaseFun_continuousOn (lam := μ) hab.le hp hp_pos hs hq hω).mono
      (Icc_subset_Icc_right hx₁_ioc.2))
    ⟨hlt_x₁.le, hgt_a.le⟩
  have hx₂_gt : a < x₂ := by
    rcases eq_or_lt_of_le hx₂_icc.1 with rfl | hgt
    · linarith
    · exact hgt
  have hx₂_lt : x₂ < x₁ := by
    rcases eq_or_lt_of_le hx₂_icc.2 with rfl | hlt
    · linarith
    · exact hlt
  have hx₂_ioc : x₂ ∈ Ioc a b := ⟨hx₂_gt, hx₂_lt.le.trans hx₁_ioc.2⟩
  exact ⟨x₂, hx₂_ioc,
    (isKthEigenZero_iff_eigenPhaseFun hab hp hp_pos hs hq hω hk x₂).mpr ⟨hx₂_ioc, hθ_mu⟩,
    hx₂_lt⟩

/-- Uniqueness of the `k`-th eigenvalue zero in `(a, b]`. -/
theorem isKthEigenZero_unique {p s q ω : ℝ → ℝ} {a b lam : ℝ} {k : ℕ} {x₁ x₂ : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ t ∈ Icc a b, 0 < p t)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b))
    (hx₁ : IsKthEigenZero p s q ω a b lam k x₁)
    (hx₂ : IsKthEigenZero p s q ω a b lam k x₂) : x₁ = x₂ := by
  have hk : 1 ≤ k := hx₁.1
  have hab : a < b := hx₁.2.1.1.trans_le hx₁.2.1.2
  obtain ⟨hx₁_ioc, hθ₁⟩ :=
    (isKthEigenZero_iff_eigenPhaseFun hab hp hp_pos hs hq hω hk x₁).mp hx₁
  obtain ⟨hx₂_ioc, hθ₂⟩ :=
    (isKthEigenZero_iff_eigenPhaseFun hab hp hp_pos hs hq hω hk x₂).mp hx₂
  have hθ_c := eigenPhaseFun_continuousOn (lam := lam) hab.le hp hp_pos hs hq hω
  have hθ_d := eigenPhaseFun_hasDerivWithinAt (lam := lam) hab.le hp hp_pos hs hq hω
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := phase_strict_below_after_int_mul_pi hp_pos hθ_c hθ_d
      ⟨hx₁_ioc.1.le, hx₁_ioc.2⟩ (m := 1 - (k : ℤ)) (by push_cast; exact hθ₁.le)
      x₂ ⟨hlt, hx₂_ioc.2⟩
    push_cast at hstrict; linarith
  · have hstrict := phase_strict_below_after_int_mul_pi hp_pos hθ_c hθ_d
      ⟨hx₂_ioc.1.le, hx₂_ioc.2⟩ (m := 1 - (k : ℤ)) (by push_cast; exact hθ₂.le)
      x₁ ⟨hgt, hx₁_ioc.2⟩
    push_cast at hstrict; linarith

/-- Strict monotonicity of the eigenvalue zeros with respect to the zero index: if `1 ≤ j < k`
and the `k`-th zero `x₂ ∈ (a, b]` exists, then the `j`-th zero `x₁ ∈ (a, b]` exists with
`x₁ < x₂`. -/
theorem isKthEigenZero_strictMono_index {p s q ω : ℝ → ℝ} {a b lam x₂ : ℝ} {j k : ℕ}
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ t ∈ Icc a b, 0 < p t)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b))
    (hj : 1 ≤ j) (hjk : j < k) (hx₂ : IsKthEigenZero p s q ω a b lam k x₂) :
    ∃ x₁ ∈ Ioc a b, IsKthEigenZero p s q ω a b lam j x₁ ∧ x₁ < x₂ := by
  have hk : 1 ≤ k := hj.trans hjk.le
  have hab : a < b := hx₂.2.1.1.trans_le hx₂.2.1.2
  obtain ⟨hx₂_ioc, hθ_x₂⟩ :=
    (isKthEigenZero_iff_eigenPhaseFun hab hp hp_pos hs hq hω hk x₂).mp hx₂
  have hlt_x₂ : eigenPhaseFun p s q ω lam a b x₂ < (1 - (j : ℝ)) * Real.pi := by
    rw [hθ_x₂]
    have hjk_r : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
    nlinarith [Real.pi_pos]
  have hgt_a : (1 - (j : ℝ)) * Real.pi < eigenPhaseFun p s q ω lam a b a := by
    rw [eigenPhaseFun_init hab.le hp hp_pos hs hq hω]
    have hj_r : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    nlinarith [Real.pi_pos]
  obtain ⟨x₁, hx₁_icc, hθ_x₁⟩ := intermediate_value_Icc' hx₂_ioc.1.le
    ((eigenPhaseFun_continuousOn (lam := lam) hab.le hp hp_pos hs hq hω).mono
      (Icc_subset_Icc_right hx₂_ioc.2))
    ⟨hlt_x₂.le, hgt_a.le⟩
  have hx₁_gt : a < x₁ := by
    rcases eq_or_lt_of_le hx₁_icc.1 with rfl | hgt
    · linarith
    · exact hgt
  have hx₁_lt : x₁ < x₂ := by
    rcases eq_or_lt_of_le hx₁_icc.2 with rfl | hlt
    · linarith
    · exact hlt
  have hx₁_ioc : x₁ ∈ Ioc a b := ⟨hx₁_gt, hx₁_lt.le.trans hx₂_ioc.2⟩
  exact ⟨x₁, hx₁_ioc,
    (isKthEigenZero_iff_eigenPhaseFun hab hp hp_pos hs hq hω hj x₁).mpr ⟨hx₁_ioc, hθ_x₁⟩,
    hx₁_lt⟩

/-- Non-degenerate benchmark instantiating `eigen_zero_strict_anti_lam` and
`isKthEigenZero_unique` on `[0, π]` with `p = 1`, `s = 1`, `q = 0`, `ω = 1`, `lam = 2`, and
`μ = 5`: `y₁ = sin` realizes the first zero `x₁ = π`, `y₂(x) = (1 / 2) * sin (2 * x)` realizes
the unique first zero `x₂ = π / 2 < π`, and `eigen_zero_strict_anti_lam` witnesses `x₂ < π`. -/
theorem eigen_zero_strict_anti_lam_benchmark :
    let p : ℝ → ℝ := fun _ ↦ 1; let s : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun _ ↦ 0; let ω : ℝ → ℝ := fun _ ↦ 1
    let y₁ : ℝ → ℝ := Real.sin; let y₂ : ℝ → ℝ := fun x ↦ (1 / 2) * Real.sin (2 * x)
    IsQuasiSLEigenSolOn p s q ω 2 y₁ (Icc 0 Real.pi) ∧
      IsKthEigenZero p s q ω 0 Real.pi 2 1 Real.pi ∧
      IsQuasiSLEigenSolOn p s q ω 5 y₂ (Icc 0 Real.pi) ∧
      IsKthEigenZero p s q ω 0 Real.pi 5 1 (Real.pi / 2) ∧
      ∃ x₂ ∈ Ioc 0 Real.pi, IsKthEigenZero p s q ω 0 Real.pi 5 1 x₂ ∧ x₂ < Real.pi ∧
        x₂ = Real.pi / 2 := by
  intro p s q ω y₁ y₂
  have hU : UniqueDiffOn ℝ (Icc 0 Real.pi) := uniqueDiffOn_Icc Real.pi_pos
  have hpqd₁ : ∀ t ∈ Icc 0 Real.pi,
      p t * quasiDerivWithin s y₁ (Icc 0 Real.pi) t = Real.cos t + Real.sin t := fun t ht ↦ by
    rw [quasiDerivWithin_apply, (Real.hasDerivAt_sin t).hasDerivWithinAt.derivWithin (hU t ht)]
    dsimp only [p, s, y₁]; ring
  have hsol₁ : IsQuasiSLEigenSolOn p s q ω 2 y₁ (Icc 0 Real.pi) := by
    refine isQuasiSLEigenSolOn_iff.mpr (isLinearQuasiSLSolOn_iff.mpr
      ⟨fun x _ ↦ (Real.hasDerivAt_sin x).differentiableAt.differentiableWithinAt,
        fun x hx ↦ ?_⟩)
    have hqd_x : quasiDerivWithin s y₁ (Icc 0 Real.pi) x = Real.cos x + Real.sin x := by
      have h := hpqd₁ x hx; dsimp only [p] at h; linarith
    exact (((Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x)).hasDerivWithinAt.congr_deriv
      (by rw [hqd_x]; dsimp only [p, s, q, ω, y₁]; ring)).congr hpqd₁ (hpqd₁ x hx)
  have hzero₁ : IsKthEigenZero p s q ω 0 Real.pi 2 1 Real.pi := by
    refine ⟨le_rfl, ⟨Real.pi_pos, le_rfl⟩, y₁, hsol₁, Real.sin_zero, ?_, Real.sin_pi,
      {Real.pi}, fun t ↦ ⟨fun ht ↦ ?_, fun ⟨ht_ioc, hsin⟩ ↦ ?_⟩, Finset.card_singleton _⟩
    · rw [(Real.hasDerivAt_sin 0).hasDerivWithinAt.derivWithin
        (hU 0 (left_mem_Icc.mpr Real.pi_pos.le)), Real.cos_zero]
      exact zero_lt_one
    · rw [Finset.mem_singleton] at ht; subst ht
      exact ⟨⟨Real.pi_pos, le_rfl⟩, Real.sin_pi⟩
    · rw [Finset.mem_singleton]
      rcases eq_or_lt_of_le ht_ioc.2 with rfl | hlt
      · rfl
      · exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi ht_ioc.1 hlt).ne'
  have hy₂_d : ∀ x : ℝ, HasDerivAt y₂ (Real.cos (2 * x)) x := fun x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact (h2.sin.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hpqd₂ : ∀ t ∈ Icc 0 Real.pi,
      p t * quasiDerivWithin s y₂ (Icc 0 Real.pi) t = Real.cos (2 * t) + y₂ t := fun t ht ↦ by
    rw [quasiDerivWithin_apply, (hy₂_d t).hasDerivWithinAt.derivWithin (hU t ht)]
    dsimp only [p, s]; ring
  have hsol₂ : IsQuasiSLEigenSolOn p s q ω 5 y₂ (Icc 0 Real.pi) := by
    refine isQuasiSLEigenSolOn_iff.mpr (isLinearQuasiSLSolOn_iff.mpr
      ⟨fun x _ ↦ (hy₂_d x).differentiableAt.differentiableWithinAt, fun x hx ↦ ?_⟩)
    have hcos2 : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-2 * Real.sin (2 * x)) x := by
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact h2.cos.congr_deriv (by ring)
    have hqd_x : quasiDerivWithin s y₂ (Icc 0 Real.pi) x = Real.cos (2 * x) + y₂ x := by
      have h := hpqd₂ x hx; dsimp only [p] at h; linarith
    exact ((hcos2.add (hy₂_d x)).hasDerivWithinAt.congr_deriv
      (by rw [hqd_x]; dsimp only [p, s, q, ω, y₂]; ring)).congr hpqd₂ (hpqd₂ x hx)
  have hzero₂ : IsKthEigenZero p s q ω 0 Real.pi 5 1 (Real.pi / 2) := by
    have hy₂_zero : y₂ 0 = 0 := by simp [y₂]
    have hy₂_half : y₂ (Real.pi / 2) = 0 := by
      dsimp only [y₂]; rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_pi, mul_zero]
    refine ⟨le_rfl, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      y₂, hsol₂, hy₂_zero, ?_, hy₂_half, {Real.pi / 2},
      fun t ↦ ⟨fun ht ↦ ?_, fun ⟨ht_ioc, hy2t⟩ ↦ ?_⟩, Finset.card_singleton _⟩
    · rw [(hy₂_d 0).hasDerivWithinAt.derivWithin (hU 0 (left_mem_Icc.mpr Real.pi_pos.le))]
      simp
    · rw [Finset.mem_singleton] at ht; subst ht
      exact ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, hy₂_half⟩
    · rw [Finset.mem_singleton]
      rcases eq_or_lt_of_le ht_ioc.2 with rfl | hlt
      · rfl
      · exfalso
        have hsin : Real.sin (2 * t) = 0 := by
          dsimp only [y₂] at hy2t; linarith
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht_ioc.1])
          (by linarith)).ne' hsin
  obtain ⟨x₂, hx₂_ioc, hx₂_zero, hx₂_lt⟩ := eigen_zero_strict_anti_lam Real.pi_pos
    continuousOn_const (fun _ _ ↦ zero_lt_one) continuousOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ zero_lt_one) (by norm_num : (2 : ℝ) < 5) le_rfl hzero₁
  have hx₂_eq : x₂ = Real.pi / 2 := isKthEigenZero_unique continuousOn_const
    (fun _ _ ↦ zero_lt_one) continuousOn_const continuousOn_const continuousOn_const
    hx₂_zero hzero₂
  exact ⟨hsol₁, hzero₁, hsol₂, hzero₂, x₂, hx₂_ioc, hx₂_zero, hx₂_lt, hx₂_eq⟩

end Papers.arxiv_2508_12369
