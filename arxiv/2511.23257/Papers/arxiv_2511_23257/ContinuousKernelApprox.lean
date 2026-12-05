module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import PaperLib.Analysis.PositiveDefinite.CaratheodoryToeplitz
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Continuous Difference-Kernel Integral Operators on `L²([0, L])` and Toeplitz Approximants

Formalizes the integral-operator construction, self-adjointness, compactness, and finite-rank
piecewise-constant Toeplitz approximation from Section 3 (Theorem 3.1, lines 918–950) of
Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral
Action* (`arXiv:2511.23257v1`, `Araki-final-oct25.tex`).

Specifically, for a real function `h` continuous on `[-L, L]`, we construct the bounded operator
`(K f)(x) = ∫_0^L h(x - y) f(y) dy` on `L²([0, L]; ℂ)` (Eq. (2)), prove that `K` is
self-adjoint when `h` is even on `[-L, L]`, define the equal-width subinterval indicators `χ_j`
and Toeplitz approximants `R_N = ∑ T_{ij} |χ_i⟩⟨χ_j|` (`T_{nm} = h((n - m) L / (N + 1))`), prove
operator-norm convergence `‖K - R_N‖ → 0` as `N → ∞`, and deduce compactness of `K`.

## Main declarations

- `isRegularKernelLp_convKernel`, `convKernelCLM`, `convKernelCLM_def`, `coeFn_convKernelCLM`,
  `convKernelCLM_eq_iff`, `convKernelCLM_neg`, `isSymmetric_convKernelCLM`,
  `isSelfAdjoint_convKernelCLM`: boundedness, a.e. integral formula, negation covariance, and
  self-adjointness of `(K f)(x) = ∫_0^L h(x - y) f(y) dy` (Eq. (2)).
- `convSubinterval`, `measurableSet_convSubinterval`, `convSubinterval_subset_Icc`,
  `pairwise_disjoint_convSubinterval`, `iUnion_convSubinterval_eq_Ico`,
  `volume_restrict_Icc_convSubinterval`, `volume_restrict_Icc_convSubinterval_real`:
  equal-width partition `{I_j}_{j=0}^N` of `[0, L)`.
- `convIndicatorLp`, `coeFn_convIndicatorLp`, `inner_convIndicatorLp`, `convToeplitzMatrix`,
  `isHermitian_convToeplitzMatrix`: subinterval indicators `χ_j ∈ L²([0, L])` and real symmetric
  Toeplitz matrix `T_{nm} = h((n - m) α)`.
- `convApproxOp`, `convApproxOp_apply`, `convApproxOp_sum_indicator`, `range_convApproxOp_le_span`,
  `isCompactOperator_convApproxOp`, `isSelfAdjoint_convApproxOp`, `coeFn_convApproxOp`,
  `integral_norm_le_sqrt_mul_norm`, `lp_norm_le_of_ae_norm_le`, `tendsto_convApproxOp`,
  `isCompactOperator_convKernelCLM`: finite-rank Toeplitz approximants `R_N`, uniform operator-norm
  convergence `R_N → K`, and compactness of `K`.

## Source correspondence

- `Araki-final-oct25.tex`, Section 3 (lines 918–950):
  - Operator `(K f)(x) = ∫ h(x - y) f(y) dy` (Eq. (2), lines 919–924): `convKernelCLM`,
    `isSymmetric_convKernelCLM`, `isSelfAdjoint_convKernelCLM`, `isCompactOperator_convKernelCLM`.
  - Equal-width grid partition `I_j`, characteristic functions `χ_j`, and Toeplitz matrix `T`
    (lines 926–945): `convSubinterval`, `convIndicatorLp`, `convToeplitzMatrix`,
    `isHermitian_convToeplitzMatrix`.
  - Finite-rank Toeplitz approximants `R_N` and norm convergence `‖K - R_N‖ → 0` (lines 947–950):
    `convApproxOp`, `convApproxOp_sum_indicator`, `isSelfAdjoint_convApproxOp`,
    `tendsto_convApproxOp`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real Matrix

namespace Papers.arxiv_2511_23257

/-! ### Part 1: Continuous Difference-Kernel Integral Operators on `L²([0, L])` -/

section ConvKernel

private lemma isFiniteMeasure_restrict_Icc (L : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 L)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩

private lemma volume_restrict_Icc_real (L : ℝ) (hL : 0 ≤ L) :
    ((volume : Measure ℝ).restrict (Set.Icc 0 L)).real Set.univ = L := by
  rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hL]

/-- A real function `h` continuous on `[-L, L]` induces an `L²`-regular difference kernel
`(t, s) ↦ (Set.Icc 0 L).indicator (fun y ↦ (h (t - y) : ℂ)) s` on `[0, L]`. -/
theorem isRegularKernelLp_convKernel (L : ℝ) (h : ℝ → ℝ)
    (hh : ContinuousOn h (Set.Icc (-L) L)) :
    IsRegularKernelLp ((volume : Measure ℝ).restrict (Set.Icc 0 L)) 2
      (fun t s ↦ (Set.Icc 0 L).indicator (fun y ↦ (h (t - y) : ℂ)) s) := by
  have hK : ContinuousOn (Function.uncurry fun t s : ℝ ↦ (h (t - s) : ℂ))
      (Set.Icc 0 L ×ˢ Set.Icc 0 L) := by
    refine Complex.continuous_ofReal.comp_continuousOn
      (hh.comp (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦ ?_)
    exact ⟨by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2],
      by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩
  exact isRegularKernelLp_of_continuousOn_compact isCompact_Icc isCompact_Icc measurableSet_Icc
    measurableSet_Icc Set.Subset.rfl isCompact_Icc.measure_lt_top.ne hK (by norm_num)

/-- Bounded difference-kernel integral operator `f ↦ (x ↦ ∫ y in [0, L], h(x - y) f(y) dy)` on
`L²([0, L]; ℂ)` associated with a real function `h` continuous on `[-L, L]`. -/
@[expose]
def convKernelCLM (L : ℝ) (h : ℝ → ℝ) (hh : ContinuousOn h (Set.Icc (-L) L)) :
    Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) →L[ℂ] Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  regularKernelCLM (fun t s ↦ (Set.Icc 0 L).indicator (fun y ↦ (h (t - y) : ℂ)) s) 2
    (isRegularKernelLp_convKernel L h hh)

/-- Definitional formula for `convKernelCLM` in terms of `regularKernelCLM`. -/
theorem convKernelCLM_def (L : ℝ) (h : ℝ → ℝ) (hh : ContinuousOn h (Set.Icc (-L) L)) :
    convKernelCLM L h hh =
      have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
      regularKernelCLM (fun t s ↦ (Set.Icc 0 L).indicator (fun y ↦ (h (t - y) : ℂ)) s) 2
        (isRegularKernelLp_convKernel L h hh) := rfl

/-- `convKernelCLM` acts almost everywhere by `x ↦ ∫ y in Set.Icc 0 L, (h (x - y) : ℂ) * u y`. -/
theorem coeFn_convKernelCLM {L : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (-L) L))
    (u : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    (convKernelCLM L h hh u : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 L)]
      fun x ↦ ∫ y in Set.Icc 0 L, (h (x - y) : ℂ) * u y := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  filter_upwards [coeFn_regularKernelCLM (isRegularKernelLp_convKernel L h hh) u] with x hx
  rw [convKernelCLM_def, hx]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simp [Set.indicator_of_mem hy]

/-- Equality characterization for `convKernelCLM`. -/
theorem convKernelCLM_eq_iff {L : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (-L) L))
    {u v : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} :
    convKernelCLM L h hh u = v ↔
      (fun x ↦ ∫ y in Set.Icc 0 L, (h (x - y) : ℂ) * u y) =ᵐ[volume.restrict (Set.Icc 0 L)] v :=
  ⟨fun heq ↦ heq ▸ (coeFn_convKernelCLM hh u).symm,
    fun h_ae ↦ Lp.ext ((coeFn_convKernelCLM hh u).trans h_ae)⟩

/-- Negating the kernel `h` negates `convKernelCLM`. -/
theorem convKernelCLM_neg {L : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (-L) L)) :
    convKernelCLM L (-h) hh.neg = -convKernelCLM L h hh := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_convKernelCLM hh.neg u,
    Lp.coeFn_neg (convKernelCLM L h hh u), coeFn_convKernelCLM hh u] with x h1 h2 h3
  rw [h1, neg_apply, h2, Pi.neg_apply, h3, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [Pi.neg_apply]

/-- If `h` is continuous and even on `[-L, L]`, then `convKernelCLM L h hh` is symmetric. -/
theorem isSymmetric_convKernelCLM {L : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (-L) L))
    (heven : ∀ x ∈ Set.Icc (-L) L, h (-x) = h x) :
    (convKernelCLM L h hh : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) →ₗ[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc 0 L))).IsSymmetric := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_Icc L
  intro u v
  have hu_conj : Integrable (fun x : ℝ ↦ conj (u x)) μ :=
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Lp.memLp u)).integrable one_le_two
  have hv_int : Integrable (fun x : ℝ ↦ v x) μ := (Lp.memLp v).integrable one_le_two
  have hcongrL : ⟪convKernelCLM L h hh u, v⟫_ℂ =
      ∫ x in Set.Icc 0 L, ∫ y in Set.Icc 0 L, (h (x - y) : ℂ) * conj (u y) * v x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_convKernelCLM hh u] with x hx
    rw [RCLike.inner_apply, hx, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have hcongrR : ⟪u, convKernelCLM L h hh v⟫_ℂ =
      ∫ y in Set.Icc 0 L, ∫ x in Set.Icc 0 L, (h (y - x) : ℂ) * conj (u y) * v x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_convKernelCLM hh v] with y hy
    rw [RCLike.inner_apply, hy, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hint_prod : Integrable (Function.uncurry fun x y : ℝ ↦
      (h (x - y) : ℂ) * conj (u y) * v x) (μ.prod μ) := by
    by_cases hL : L < 0
    · have hμ0 : μ = 0 := by simp [μ, Set.Icc_eq_empty (by linarith : ¬ 0 ≤ L)]
      simp [hμ0]
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
      have hmeas_h : AEStronglyMeasurable
          (Function.uncurry fun x y : ℝ ↦ (h (x - y) : ℂ)) (μ.prod μ) := by
        have hcont : ContinuousOn (Function.uncurry fun x y : ℝ ↦ (h (x - y) : ℂ))
            (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
          Complex.continuous_ofReal.comp_continuousOn
            (hh.comp (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦
              ⟨by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2],
               by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩)
        rw [show μ.prod μ = (volume.prod volume).restrict (Set.Icc 0 L ×ˢ Set.Icc 0 L) by
          rw [Measure.prod_restrict]]
        exact hcont.aestronglyMeasurable_of_isCompact (isCompact_Icc.prod isCompact_Icc)
          (measurableSet_Icc.prod measurableSet_Icc)
      have hbase : Integrable (Function.uncurry fun x y : ℝ ↦ v x * conj (u y)) (μ.prod μ) :=
        hv_int.mul_prod hu_conj
      have hbdd : ∀ᵐ p ∂(μ.prod μ), ‖(h (p.1 - p.2) : ℂ)‖ ≤ M := by
        rw [show μ.prod μ =
          ((volume : Measure ℝ).prod volume).restrict (Set.Icc 0 L ×ˢ Set.Icc 0 L) by
          rw [Measure.prod_restrict]]
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
        simpa [Complex.norm_real] using hM (p.1 - p.2)
          ⟨by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2],
           by linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩
      refine (hbase.bdd_mul hmeas_h hbdd).congr (.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry]
      ring
  change ⟪convKernelCLM L h hh u, v⟫_ℂ = ⟪u, convKernelCLM L h hh v⟫_ℂ
  rw [hcongrL, hcongrR, integral_integral_swap hint_prod]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hev : h (x - y) = h (y - x) := by
    rw [← heven (x - y) ⟨by linarith [hx.1, hx.2, hy.1, hy.2],
      by linarith [hx.1, hx.2, hy.1, hy.2]⟩]
    ring_nf
  rw [hev]

/-- If `h` is continuous and even on `[-L, L]`, then `convKernelCLM L h hh` is self-adjoint. -/
theorem isSelfAdjoint_convKernelCLM {L : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (-L) L))
    (heven : ∀ x ∈ Set.Icc (-L) L, h (-x) = h x) :
    IsSelfAdjoint (convKernelCLM L h hh) :=
  (isSymmetric_convKernelCLM hh heven).isSelfAdjoint

end ConvKernel

/-! ### Part 2: Piecewise-Constant Toeplitz Finite-Rank Approximations -/

section ApproxOp

/-- The `j`-th equal subinterval `[j L / (N + 1), (j + 1) L / (N + 1))` partitioning `[0, L)`. -/
@[expose]
def convSubinterval (L : ℝ) (N : ℕ) (j : Fin (N + 1)) : Set ℝ :=
  Set.Ico ((j : ℝ) * (L / (N + 1))) (((j : ℝ) + 1) * (L / (N + 1)))

/-- Explicit formula for `convSubinterval`. -/
theorem convSubinterval_def (L : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    convSubinterval L N j =
      Set.Ico ((j : ℝ) * (L / (N + 1))) (((j : ℝ) + 1) * (L / (N + 1))) := rfl

/-- Every subinterval `convSubinterval L N j` is measurable. -/
@[measurability]
theorem measurableSet_convSubinterval (L : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    MeasurableSet (convSubinterval L N j) :=
  measurableSet_Ico

/-- For `0 ≤ L`, every subinterval `convSubinterval L N j` lies inside `[0, L]`. -/
theorem convSubinterval_subset_Icc {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (j : Fin (N + 1)) :
    convSubinterval L N j ⊆ Set.Icc 0 L := by
  intro x hx
  have hα : 0 ≤ L / (N + 1 : ℝ) := by positivity
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hα) hx.1, ?_⟩
  have hle : ((j : ℝ) + 1) * (L / (N + 1 : ℝ)) ≤ (N + 1 : ℝ) * (L / (N + 1 : ℝ)) := by
    gcongr
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [mul_div_cancel₀ _ (by positivity : (N + 1 : ℝ) ≠ 0)] at hle
  exact le_trans hx.2.le hle

/-- For `0 ≤ L`, the subintervals `convSubinterval L N j` (`j : Fin (N + 1)`) are pairwise
disjoint. -/
theorem pairwise_disjoint_convSubinterval {L : ℝ} (hL : 0 ≤ L) (N : ℕ) :
    Pairwise (Disjoint on (convSubinterval L N)) := by
  intro i j hij
  have hα : 0 ≤ L / (N + 1 : ℝ) := by positivity
  rw [Function.onFun_apply, Set.disjoint_left]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · intro x hxi hxj
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxi.2, hxj.1, mul_le_mul_of_nonneg_right hij' hα]
  · intro x hxi hxj
    have hji' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxj.2, hxi.1, mul_le_mul_of_nonneg_right hji' hα]

/-- For `0 < L`, the `N + 1` subintervals `convSubinterval L N j` partition `[0, L)`. -/
theorem iUnion_convSubinterval_eq_Ico {L : ℝ} (hL : 0 < L) (N : ℕ) :
    (⋃ j : Fin (N + 1), convSubinterval L N j) = Set.Ico 0 L := by
  ext x
  simp only [Set.mem_iUnion, convSubinterval_def, Set.mem_Ico]
  constructor
  · rintro ⟨j, hlo, hhi⟩
    have hj := convSubinterval_subset_Icc hL.le N j ⟨hlo, hhi⟩
    exact ⟨hj.1, lt_of_lt_of_le hhi (by
      have hle : ((j : ℝ) + 1) * (L / (N + 1 : ℝ)) ≤ (N + 1 : ℝ) * (L / (N + 1 : ℝ)) := by
        gcongr; exact_mod_cast Nat.le_of_lt_succ j.isLt
      rwa [mul_div_cancel₀ _ (by positivity : (N + 1 : ℝ) ≠ 0)] at hle)⟩
  · rintro ⟨hx0, hxL⟩
    set α : ℝ := L / (N + 1 : ℝ)
    have hα : 0 < α := by positivity
    let k : ℕ := Nat.floor (x / α)
    have hk_lt : k < N + 1 := by
      rw [Nat.floor_lt (div_nonneg hx0 hα.le), div_lt_iff₀ hα]
      have hmul : ((N + 1 : ℕ) : ℝ) * α = L := by
        simp [α, mul_div_cancel₀ _ (by positivity : (N + 1 : ℝ) ≠ 0)]
      exact hmul.symm ▸ hxL
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · exact (le_div_iff₀ hα).mp (Nat.floor_le (div_nonneg hx0 hα.le))
    · exact (div_lt_iff₀ hα).mp (Nat.lt_floor_add_one (x / α))

/-- Restricted Lebesgue measure of `convSubinterval L N j` on `[0, L]` for `0 ≤ L`. -/
theorem volume_restrict_Icc_convSubinterval {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (j : Fin (N + 1)) :
    (volume.restrict (Set.Icc 0 L)) (convSubinterval L N j) = ENNReal.ofReal (L / (N + 1)) := by
  rw [Measure.restrict_apply (measurableSet_convSubinterval L N j),
    Set.inter_eq_left.mpr (convSubinterval_subset_Icc hL N j), convSubinterval_def,
    Real.volume_Ico]
  congr 1
  ring

/-- Real-valued restricted Lebesgue measure of `convSubinterval L N j` on `[0, L]` for `0 ≤ L`. -/
theorem volume_restrict_Icc_convSubinterval_real {L : ℝ} (hL : 0 ≤ L) (N : ℕ)
    (j : Fin (N + 1)) :
    ((volume : Measure ℝ).restrict (Set.Icc 0 L)).real (convSubinterval L N j) = L / (N + 1) := by
  rw [Measure.real_def, volume_restrict_Icc_convSubinterval hL N j,
    ENNReal.toReal_ofReal (by positivity)]

/-- Every subinterval `convSubinterval L N j` has finite restricted Lebesgue measure on `[0, L]`. -/
theorem volume_restrict_Icc_convSubinterval_ne_top (L : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    (volume.restrict (Set.Icc 0 L)) (convSubinterval L N j) ≠ ∞ := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 L)) :=
    isFiniteMeasure_restrict_Icc L
  exact measure_ne_top _ _

/-- Indicator of the `j`-th subinterval `convSubinterval L N j` as an element of `L²([0, L]; ℂ)`. -/
@[expose]
def convIndicatorLp (L : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) :=
  indicatorConstLp 2 (measurableSet_convSubinterval L N j)
    (volume_restrict_Icc_convSubinterval_ne_top L N j) (1 : ℂ)

/-- Definitional formula for `convIndicatorLp`. -/
theorem convIndicatorLp_def (L : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    convIndicatorLp L N j =
      indicatorConstLp 2 (measurableSet_convSubinterval L N j)
        (volume_restrict_Icc_convSubinterval_ne_top L N j) (1 : ℂ) := rfl

/-- Almost-everywhere evaluation of `convIndicatorLp`. -/
theorem coeFn_convIndicatorLp (L : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    (convIndicatorLp L N j : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 L)]
      (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) :=
  indicatorConstLp_coeFn

/-- Orthogonal inner-product formula for `convIndicatorLp`. -/
theorem inner_convIndicatorLp {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (i j : Fin (N + 1)) :
    ⟪convIndicatorLp L N i, convIndicatorLp L N j⟫_ℂ =
      if i = j then ((L / (N + 1) : ℝ) : ℂ) else 0 := by
  rw [convIndicatorLp_def, convIndicatorLp_def, L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Set.inter_self, volume_restrict_Icc_convSubinterval_real hL N i]
    simp
  · rw [ite_eq_right hij, (pairwise_disjoint_convSubinterval hL N hij).inter_eq]
    simp

private lemma grid_sub_mul_mem_Icc {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (i j : Fin (N + 1)) :
    (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * (L / (N + 1)) ∈ Set.Icc (-L) L := by
  have hbound : |(((i : ℤ) - (j : ℤ) : ℤ) : ℝ)| ≤ (N + 1 : ℝ) := by
    have hi : (i : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hj : (j : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
    constructor <;> linarith
  have hα : 0 ≤ L / (N + 1 : ℝ) := by positivity
  rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_nonneg hα]
  calc |(((i : ℤ) - (j : ℤ) : ℤ) : ℝ)| * (L / (N + 1))
      ≤ (N + 1 : ℝ) * (L / (N + 1)) := mul_le_mul_of_nonneg_right hbound hα
    _ = L := mul_div_cancel₀ _ (by positivity : (N + 1 : ℝ) ≠ 0)

/-- Real `(N + 1) × (N + 1)` Toeplitz matrix sampling `h` at grid multiples `k L / (N + 1)`. -/
@[expose]
def convToeplitzMatrix (L : ℝ) (h : ℝ → ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  TauCeti.toeplitzMatrix (N + 1) fun k : ℤ ↦ h ((k : ℝ) * (L / (N + 1)))

/-- Definitional formula for `convToeplitzMatrix`. -/
theorem convToeplitzMatrix_def (L : ℝ) (h : ℝ → ℝ) (N : ℕ) :
    convToeplitzMatrix L h N =
      TauCeti.toeplitzMatrix (N + 1) fun k : ℤ ↦ h ((k : ℝ) * (L / (N + 1))) := rfl

/-- Entry formula for `convToeplitzMatrix`. -/
@[simp, grind =]
theorem convToeplitzMatrix_apply (L : ℝ) (h : ℝ → ℝ) (N : ℕ) (i j : Fin (N + 1)) :
    convToeplitzMatrix L h N i j = h (((i : ℤ) - (j : ℤ) : ℤ) * (L / (N + 1))) := by
  rw [convToeplitzMatrix_def, TauCeti.toeplitzMatrix_apply]

/-- When `h` is even on `[-L, L]` and `0 ≤ L`, `convToeplitzMatrix L h N` is symmetric. -/
theorem isHermitian_convToeplitzMatrix {L : ℝ} (hL : 0 ≤ L) {h : ℝ → ℝ}
    (heven : ∀ x ∈ Set.Icc (-L) L, h (-x) = h x) (N : ℕ) :
    (convToeplitzMatrix L h N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, convToeplitzMatrix_apply]
  rw [← heven _ (grid_sub_mul_mem_Icc hL N j i)]
  congr 1
  push_cast
  ring

/-- Piecewise-constant finite-rank Toeplitz integral operator approximating `convKernelCLM`. -/
@[expose]
def convApproxOp (L : ℝ) (h : ℝ → ℝ) (N : ℕ) :
    Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) →L[ℂ] Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) :=
  ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
    (convToeplitzMatrix L h N i j : ℂ) •
      InnerProductSpace.rankOne ℂ (convIndicatorLp L N i) (convIndicatorLp L N j)

/-- Definitional formula for `convApproxOp`. -/
theorem convApproxOp_def (L : ℝ) (h : ℝ → ℝ) (N : ℕ) :
    convApproxOp L h N = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      (convToeplitzMatrix L h N i j : ℂ) •
        InnerProductSpace.rankOne ℂ (convIndicatorLp L N i) (convIndicatorLp L N j) := rfl

/-- Evaluation of `convApproxOp` on an arbitrary `L²([0, L]; ℂ)` function. -/
theorem convApproxOp_apply (L : ℝ) (h : ℝ → ℝ) (N : ℕ)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    convApproxOp L h N f = ∑ i : Fin (N + 1),
      (∑ j : Fin (N + 1), (convToeplitzMatrix L h N i j : ℂ) *
        ⟪convIndicatorLp L N j, f⟫_ℂ) • convIndicatorLp L N i := by
  rw [convApproxOp_def]
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_smul]

/-- Action of `convApproxOp` on a piecewise-constant linear combination
`∑ k, c k • convIndicatorLp L N k`. -/
theorem convApproxOp_sum_indicator {L : ℝ} (hL : 0 ≤ L) (h : ℝ → ℝ) (N : ℕ)
    (c : Fin (N + 1) → ℂ) :
    convApproxOp L h N (∑ k : Fin (N + 1), c k • convIndicatorLp L N k) =
      ∑ i : Fin (N + 1), (∑ j : Fin (N + 1),
        ((L / (N + 1) : ℝ) * convToeplitzMatrix L h N i j : ℂ) * c j) •
          convIndicatorLp L N i := by
  rw [convApproxOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  simp only [inner_smul_right, inner_convIndicatorLp hL]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
    push_cast
    ring
  · intro k _ hkj
    rw [ite_eq_right (Ne.symm hkj), mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The linear range of `convApproxOp L h N` is contained in the span of the subinterval
indicators `convIndicatorLp L N`. -/
theorem range_convApproxOp_le_span (L : ℝ) (h : ℝ → ℝ) (N : ℕ) :
    LinearMap.range (convApproxOp L h N).toLinearMap ≤
      Submodule.span ℂ (Set.range (convIndicatorLp L N)) := by
  rintro _ ⟨f, rfl⟩
  change convApproxOp L h N f ∈ _
  rw [convApproxOp_apply]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every `convApproxOp L h N` is a compact operator (being a finite sum of rank-one operators). -/
theorem isCompactOperator_convApproxOp (L : ℝ) (h : ℝ → ℝ) (N : ℕ) :
    IsCompactOperator (convApproxOp L h N) := by
  let S := compactOperator (RingHom.id ℂ) (Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))
    (Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))
  change convApproxOp L h N ∈ S
  rw [convApproxOp_def]
  refine Submodule.sum_mem S fun i _ ↦ Submodule.sum_mem S fun j _ ↦
    Submodule.smul_mem S _ ?_
  change IsCompactOperator (InnerProductSpace.rankOne ℂ
    (convIndicatorLp L N i) (convIndicatorLp L N j))
  rw [InnerProductSpace.rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom
    (innerSL ℂ (convIndicatorLp L N j))).continuous_comp
    (ContinuousLinearMap.toSpanSingleton ℂ (convIndicatorLp L N i)).continuous

/-- When `h` is even on `[-L, L]` and `0 ≤ L`, `convApproxOp L h N` is self-adjoint. -/
theorem isSelfAdjoint_convApproxOp {L : ℝ} (hL : 0 ≤ L) {h : ℝ → ℝ}
    (heven : ∀ x ∈ Set.Icc (-L) L, h (-x) = h x) (N : ℕ) :
    IsSelfAdjoint (convApproxOp L h N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', convApproxOp_def, map_sum]
  conv_lhs =>
    arg 2; ext i
    rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smulₛₗ, InnerProductSpace.adjoint_rankOne]
  have hsymm : convToeplitzMatrix L h N j i = convToeplitzMatrix L h N i j := by
    simpa using (isHermitian_convToeplitzMatrix hL heven N).apply i j
  rw [hsymm]
  simp

private lemma integrable_convApproxKernel_mul (L : ℝ) (h : ℝ → ℝ) (N : ℕ)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) (x : ℝ) (i j : Fin (N + 1)) :
    Integrable (fun y : ℝ ↦
      ((convToeplitzMatrix L h N i j : ℂ) *
        (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x *
        (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y) * f y)
      (volume.restrict (Set.Icc 0 L)) := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_Icc L
  have hf_int : Integrable (f : ℝ → ℂ) μ := (Lp.memLp f).integrable one_le_two
  have hm : AEStronglyMeasurable (fun y : ℝ ↦
      ((convToeplitzMatrix L h N i j : ℂ) *
        (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x *
        (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y)) μ :=
    aestronglyMeasurable_const.mul
      ((measurable_const.indicator
        (measurableSet_convSubinterval L N j)).aestronglyMeasurable)
  refine hf_int.bdd_mul (c := ‖(convToeplitzMatrix L h N i j : ℂ)‖) hm (.of_forall fun y ↦ ?_)
  by_cases hx : x ∈ convSubinterval L N i <;> by_cases hy : y ∈ convSubinterval L N j <;>
    simp [hx, hy]

/-- Almost-everywhere integral-kernel representation of `convApproxOp L h N f`. -/
theorem coeFn_convApproxOp (L : ℝ) (h : ℝ → ℝ) (N : ℕ)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    (convApproxOp L h N f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc 0 L)]
      fun x ↦ ∫ y in Set.Icc 0 L,
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (convToeplitzMatrix L h N i j : ℂ) *
          (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x *
          (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y) * f y := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 L)
  let c : Fin (N + 1) → ℂ := fun i ↦
    ∑ j : Fin (N + 1), (convToeplitzMatrix L h N i j : ℂ) * ⟪convIndicatorLp L N j, f⟫_ℂ
  have hsum_fn : (convApproxOp L h N f : ℝ → ℂ) =ᵐ[μ] fun x ↦
      ∑ i : Fin (N + 1), c i * (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x := by
    rw [convApproxOp_apply]
    change (⇑(∑ i : Fin (N + 1), c i • convIndicatorLp L N i) : ℝ → ℂ) =ᵐ[μ] _
    have hcoeff : ∀ i : Fin (N + 1),
        ((c i • convIndicatorLp L N i : Lp ℂ 2 μ) : ℝ → ℂ) =ᵐ[μ]
          fun x ↦ c i * (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x := by
      intro i
      filter_upwards [Lp.coeFn_smul (c i) (convIndicatorLp L N i),
        coeFn_convIndicatorLp L N i] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    have hfin_sum : ∀ s : Finset (Fin (N + 1)),
        (⇑(∑ i ∈ s, c i • convIndicatorLp L N i) : ℝ → ℂ) =ᵐ[μ]
          fun x ↦ ∑ i ∈ s, ((c i • convIndicatorLp L N i : Lp ℂ 2 μ) : ℝ → ℂ) x := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact (Lp.coeFn_zero ℂ 2 μ).trans (.of_forall fun _ ↦ rfl)
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • convIndicatorLp L N a)
          (∑ i ∈ s, c i • convIndicatorLp L N i), ih] with x hx hih
        rw [hx, Pi.add_apply, hih, Finset.sum_insert ha]
    filter_upwards [hfin_sum Finset.univ, ae_all_iff.mpr hcoeff] with x hx hcx
    rw [hx]
    exact Finset.sum_congr rfl fun i _ ↦ hcx i
  refine hsum_fn.trans (.of_forall fun x ↦ ?_)
  have hinner : ∀ j : Fin (N + 1), ⟪convIndicatorLp L N j, f⟫_ℂ =
      ∫ y in Set.Icc 0 L, (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y * f y := by
    intro j
    rw [convIndicatorLp_def, L2.inner_indicatorConstLp_one,
      ← integral_indicator (measurableSet_convSubinterval L N j)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ convSubinterval L N j <;> simp [hy]
  calc ∑ i : Fin (N + 1), c i * (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x
      = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          ((convToeplitzMatrix L h N i j : ℂ) *
            (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x) *
            (∫ y in Set.Icc 0 L, (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y * f y) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [c]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hinner j]; ring
    _ = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ∫ y in Set.Icc 0 L,
          ((convToeplitzMatrix L h N i j : ℂ) *
            (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x *
            (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y) * f y := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y ↦ by ring)
    _ = ∑ i : Fin (N + 1), ∫ y in Set.Icc 0 L, ∑ j : Fin (N + 1),
          ((convToeplitzMatrix L h N i j : ℂ) *
            (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x *
            (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y) * f y := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (integral_finsetSum _ fun j _ ↦ integrable_convApproxKernel_mul L h N f x i j).symm
    _ = ∫ y in Set.Icc 0 L, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          ((convToeplitzMatrix L h N i j : ℂ) *
            (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x *
            (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y) * f y := by
        exact (integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ integrable_convApproxKernel_mul L h N f x i j).symm
    _ = ∫ y in Set.Icc 0 L, (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          (convToeplitzMatrix L h N i j : ℂ) *
            (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x *
            (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y) * f y := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [Finset.sum_mul]

/-- Cauchy--Schwarz `L¹`--`L²` bound `∫ y in [0, L], ‖f y‖ ≤ √L ‖f‖` on `L²([0, L]; ℂ)` for
`0 ≤ L`. -/
theorem integral_norm_le_sqrt_mul_norm {L : ℝ} (hL : 0 ≤ L)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    ∫ y in Set.Icc 0 L, ‖f y‖ ≤ Real.sqrt L * ‖f‖ := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 L)
  let w : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ
    (by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top.ne) (1 : ℂ)
  have hw_norm : ‖w‖ = Real.sqrt L := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      volume_restrict_Icc_real L hL, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  let v : Lp ℂ 2 μ := (Lp.memLp f).norm.ofReal.toLp (fun y ↦ (‖f y‖ : ℂ))
  have hv_norm : ‖v‖ = ‖f‖ := by
    rw [Lp.norm_toLp _ _, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (Lp.memLp f).norm.ofReal.aestronglyMeasurable
      (Lp.memLp f).aestronglyMeasurable (.of_forall fun y ↦ by simp)
  have hinner : ⟪w, v⟫_ℂ = ((∫ y in Set.Icc 0 L, ‖f y‖ : ℝ) : ℂ) := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ, Measure.restrict_univ]
    have hcoe : (v : ℝ → ℂ) =ᵐ[μ] fun y ↦ (‖f y‖ : ℂ) := MemLp.coeFn_toLp _
    rw [integral_congr_ae hcoe, integral_complex_ofReal]
  calc ∫ y in Set.Icc 0 L, ‖f y‖
      ≤ ‖((∫ y in Set.Icc 0 L, ‖f y‖ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
    _ = ‖⟪w, v⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖w‖ * ‖v‖ := norm_inner_le_norm w v
    _ = Real.sqrt L * ‖f‖ := by rw [hw_norm, hv_norm]

/-- Pointwise almost-everywhere bound `‖g x‖ ≤ C` (`0 ≤ C`) on `[0, L]` (`0 ≤ L`) implies
`‖g‖ ≤ √L C` in `L²([0, L]; ℂ)`. -/
theorem lp_norm_le_of_ae_norm_le {L : ℝ} (hL : 0 ≤ L) {C : ℝ} (hC : 0 ≤ C)
    (g : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))
    (hg : ∀ᵐ x ∂(volume.restrict (Set.Icc 0 L)), ‖g x‖ ≤ C) :
    ‖g‖ ≤ Real.sqrt L * C := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_Icc L
  refine (Lp.norm_le_of_ae_bound hC hg).trans_eq ?_
  have hmeas : (measureUnivNNReal μ : ℝ) = L := volume_restrict_Icc_real L hL
  rw [hmeas, ENNReal.toReal_ofNat, ← one_div, Real.sqrt_eq_rpow]

/-- If `0 < L` and `h` is continuous on `[-L, L]`, then the piecewise-constant finite-rank
Toeplitz operators `convApproxOp L h N` converge in operator norm to `convKernelCLM L h hh`
as `N → ∞`. -/
theorem tendsto_convApproxOp {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-L) L)) :
    Tendsto (convApproxOp L h) atTop (𝓝 (convKernelCLM L h hh)) := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_Icc L
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc : UniformContinuousOn h (Set.Icc (-L) L) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hh
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (L + 1)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hδpos hL)
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hα_lt : L / (N + 1 : ℝ) < δ := by
    have hle : (1 : ℝ) / (N + 1 : ℝ) ≤ 1 / (N₀ + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN)
    have hlt := hle.trans_lt hN₀
    rw [lt_div_iff₀ hL] at hlt
    linarith [show (1 : ℝ) / (N + 1 : ℝ) * L = L / (N + 1 : ℝ) by ring]
  have hker_bd : ∀ x ∈ Set.Ico 0 L, ∀ y ∈ Set.Ico 0 L,
      ‖(h (x - y) : ℂ) -
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (convToeplitzMatrix L h N i j : ℂ) *
          (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x *
          (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y‖ ≤ ε / (L + 1) := by
    intro x hx y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((iUnion_convSubinterval_eq_Ico hL N).symm ▸ hx)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((iUnion_convSubinterval_eq_Ico hL N).symm ▸ hy)
    have hdisj_i : ∀ i' : Fin (N + 1), i' ≠ i → x ∉ convSubinterval L N i' := fun i' hii hmem ↦
      Set.disjoint_left.mp (pairwise_disjoint_convSubinterval hL.le N hii) hmem hi
    have hdisj_j : ∀ j' : Fin (N + 1), j' ≠ j → y ∉ convSubinterval L N j' := fun j' hjj hmem ↦
      Set.disjoint_left.mp (pairwise_disjoint_convSubinterval hL.le N hjj) hmem hj
    have hsum_eq : (∑ i' : Fin (N + 1), ∑ j' : Fin (N + 1),
        (convToeplitzMatrix L h N i' j' : ℂ) *
          (convSubinterval L N i').indicator (fun _ ↦ (1 : ℂ)) x *
          (convSubinterval L N j').indicator (fun _ ↦ (1 : ℂ)) y) =
        (h (((i : ℤ) - (j : ℤ) : ℤ) * (L / (N + 1))) : ℂ) := by
      rw [Finset.sum_eq_single i _ (fun hmem ↦ absurd (Finset.mem_univ i) hmem),
        Finset.sum_eq_single j _ (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
      · simp [Set.indicator_of_mem hi, Set.indicator_of_mem hj]
      · intro j' _ hjj; simp [Set.indicator_of_notMem (hdisj_j j' hjj)]
      · intro i' _ hii
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        simp [Set.indicator_of_notMem (hdisj_i i' hii)]
    rw [hsum_eq, ← Complex.ofReal_sub, Complex.norm_real]
    have hmem1 : x - y ∈ Set.Icc (-L) L :=
      ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hmem2 := grid_sub_mul_mem_Icc hL.le N i j
    have hdist : dist (x - y) ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * (L / (N + 1))) < δ := by
      rw [Real.dist_eq]
      have hdiff_abs : |x - y - (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * (L / (N + 1))| <
          L / (N + 1) := by
        push_cast
        rw [abs_lt]
        constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]
      exact hdiff_abs.trans hα_lt
    exact (hδ _ hmem1 _ hmem2 hdist).le
  have hIco_ae : ∀ᵐ z ∂μ, z ∈ Set.Ico 0 L := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := L))] with z hz hzIcc
    exact ⟨hzIcc.1, lt_of_le_of_ne hzIcc.2 hz⟩
  refine lt_of_le_of_lt
    (ContinuousLinearMap.opNorm_le_bound _ (M := L * (ε / (L + 1))) (by positivity) fun f ↦ ?_) ?_
  · have hpt : ∀ᵐ x ∂μ,
        ‖(convKernelCLM L h hh f - convApproxOp L h N f) x‖ ≤
          Real.sqrt L * (ε / (L + 1)) * ‖f‖ := by
      filter_upwards [Lp.coeFn_sub (convKernelCLM L h hh f) (convApproxOp L h N f),
        coeFn_convKernelCLM hh f, coeFn_convApproxOp L h N f, hIco_ae,
        (isRegularKernelLp_convKernel L h hh).ae_integrable_mul (by norm_num) f]
        with x hsub hK hR hxIco hxInt
      have hg₁ : Integrable (fun y : ℝ ↦ (h (x - y) : ℂ) * f y) μ := by
        refine hxInt.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        simp [Set.indicator_of_mem hy]
      have hg₂ : Integrable (fun y : ℝ ↦
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (convToeplitzMatrix L h N i j : ℂ) *
            (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x *
            (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y) * f y) μ := by
        simpa only [Finset.sum_mul] using
          integrable_finsetSum _ fun i _ ↦
            integrable_finsetSum _ fun j _ ↦ integrable_convApproxKernel_mul L h N f x i j
      rw [hsub, Pi.sub_apply, hK, hR, ← integral_sub hg₁ hg₂]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle_int : ∫ y in Set.Icc 0 L, ‖(h (x - y) : ℂ) * f y -
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (convToeplitzMatrix L h N i j : ℂ) *
            (convSubinterval L N i).indicator (fun _ ↦ (1 : ℂ)) x *
            (convSubinterval L N j).indicator (fun _ ↦ (1 : ℂ)) y) * f y‖ ≤
          ∫ y in Set.Icc 0 L, (ε / (L + 1)) * ‖f y‖ := by
        refine integral_mono_ae (hg₁.sub hg₂).norm
          (((Lp.memLp f).integrable one_le_two).norm.const_mul _) ?_
        filter_upwards [hIco_ae] with y hyIco
        rw [← sub_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (hker_bd x hxIco y hyIco) (norm_nonneg _)
      calc ∫ y in Set.Icc 0 L, ‖(h (x - y) : ℂ) * f y - _‖
          ≤ ∫ y in Set.Icc 0 L, (ε / (L + 1)) * ‖f y‖ := hle_int
        _ = (ε / (L + 1)) * ∫ y in Set.Icc 0 L, ‖f y‖ := integral_const_mul _ _
        _ ≤ (ε / (L + 1)) * (Real.sqrt L * ‖f‖) :=
            mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_mul_norm hL.le f) (by positivity)
        _ = Real.sqrt L * (ε / (L + 1)) * ‖f‖ := by ring
    have hnorm := lp_norm_le_of_ae_norm_le hL.le (by positivity)
      (convKernelCLM L h hh f - convApproxOp L h N f) hpt
    calc ‖(convKernelCLM L h hh - convApproxOp L h N) f‖
        = ‖convKernelCLM L h hh f - convApproxOp L h N f‖ := rfl
      _ ≤ Real.sqrt L * (Real.sqrt L * (ε / (L + 1)) * ‖f‖) := hnorm
      _ = (Real.sqrt L * Real.sqrt L) * (ε / (L + 1)) * ‖f‖ := by ring
      _ = L * (ε / (L + 1)) * ‖f‖ := by rw [Real.mul_self_sqrt hL.le]
  · calc L * (ε / (L + 1)) = (L / (L + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right (div_lt_one (by positivity) |>.mpr (by linarith)) hε
      _ = ε := one_mul ε

/-- For any real function `h` continuous on `[-L, L]`, `convKernelCLM L h hh` is a compact
operator on `L²([0, L]; ℂ)`. -/
theorem isCompactOperator_convKernelCLM {L : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-L) L)) :
    IsCompactOperator (convKernelCLM L h hh) := by
  by_cases hL : 0 < L
  · exact isCompactOperator_of_tendsto (tendsto_convApproxOp hL hh)
      (.of_forall (isCompactOperator_convApproxOp L h))
  · have hμ0 : (volume : Measure ℝ).restrict (Set.Icc 0 L) = 0 := by
      rw [Measure.restrict_eq_zero, Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero]
      linarith
    have hzero : convKernelCLM L h hh = 0 := by
      ext1 u
      rw [zero_apply, ← norm_eq_zero, Lp.norm_def]
      generalize (convKernelCLM L h hh u : ℝ → ℂ) = g
      rw [hμ0, eLpNorm_measure_zero, ENNReal.toReal_zero]
    rw [hzero]
    exact isCompactOperator_zero

end ApproxOp

end Papers.arxiv_2511_23257
