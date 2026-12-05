module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import PaperLib.Analysis.HeisenbergHeat.HeatKernelBounds
public import PaperLib.Analysis.HeisenbergHeat.HeatKernelEquation
public import PaperLib.Analysis.HeisenbergHeat.LpSemigroup
public import PaperLib.Analysis.HeisenbergHeat.SchwartzSemigroup
public import Papers.arxiv_2507_16411.HeatRegularity
public import Papers.arxiv_2507_16411.HorizontalIntegration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Free Heisenberg Heat Uniqueness, Sub-Laplacian Generator, and Semigroup Uniqueness

Formalizes cocompact decay and $C_0$ mapping of $\Delta_{\mathbf{H}} S_{\mathbf{H}}(t) v$,
uniqueness in $C([0, T], C_0(\mathbf{H}_n))$ for classical solutions of the free Heisenberg heat
equation $\partial_t u - \Delta_{\mathbf{H}} u = 0$, commutation of $\Delta_{\mathbf{H}}$ with
$S_{\mathbf{H}}(t)$ on $D(\Delta_{\mathbf{H}}) \cap C_0(\mathbf{H}_n)$, strong right- and
two-sided differentiability of $t \mapsto S_{\mathbf{H}}(t) v$, and Pazy/Hille–Yosida semigroup
uniqueness (`arXiv:2507.16411`, Section 2.2, Propositions 2.1–2.2).

## Main declarations

* `Papers.arxiv_2507_16411.subLaplacianZeroAtInfty`,
  `Papers.arxiv_2507_16411.subLaplacianZeroAtInfty_apply`.
* `Papers.arxiv_2507_16411.c0_uniqueness_of_heatEq`,
  `Papers.arxiv_2507_16411.subLaplacian_heisenbergHeatSemigroup_comm`,
  `Papers.arxiv_2507_16411.hasDerivWithinAt_heisenbergHeatSemigroupZeroAtInfty_zero`,
  `Papers.arxiv_2507_16411.hasDerivAt_heisenbergHeatSemigroupZeroAtInfty`,
  `Papers.arxiv_2507_16411.heisenbergHeatSemigroupZeroAtInfty_unique`.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Proposition 2.1 (`\label{Heat}`, lines 305–318): `c0_uniqueness_of_heatEq`.
* Proposition 2.2 (`\label{properties}`, lines 320–334): `subLaplacianZeroAtInfty`,
  `subLaplacian_heisenbergHeatSemigroup_comm`,
  `hasDerivWithinAt_heisenbergHeatSemigroupZeroAtInfty_zero`,
  `hasDerivAt_heisenbergHeatSemigroupZeroAtInfty`,
  `heisenbergHeatSemigroupZeroAtInfty_unique`.

## Formalization Notes

None (see `HeatSemigroup.lean` and `README.md#formalization-notes` for convolution order).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN

section HeatGenerator

private abbrev ProdSpace (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ

private instance instSigmaFiniteVolumeHG (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) := haarMeasure_eq_volume ▸ inferInstance

private instance instIsHaarMeasureVolumeHG (n : ℕ) :
    (volume : Measure (HeisenbergGroupN n)).IsHaarMeasure := haarMeasure_eq_volume ▸ inferInstance

private theorem continuous_heisenbergMk {n : ℕ} {fx fy : ℝ → EuclideanSpace ℝ (Fin n)}
    {fτ : ℝ → ℝ} (hfx : Continuous fx) (hfy : Continuous fy) (hfτ : Continuous fτ) :
    Continuous (fun a : ℝ ↦ (⟨fx a, fy a, fτ a⟩ : HeisenbergGroupN n)) :=
  homeomorphProd.isEmbedding.continuous_iff.mpr (hfx.prodMk (hfy.prodMk hfτ))

private theorem abs_zeroAtInfty_le_norm_hg {n : ℕ} (g : C₀(HeisenbergGroupN n, ℝ))
    (η : HeisenbergGroupN n) : |g η| ≤ ‖g‖ :=
  (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := g)).symm ▸
    by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm g.toBCF η

private theorem norm_zeroAtInfty_le_hg {n : ℕ} {v : C₀(HeisenbergGroupN n, ℝ)} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ η, |v η| ≤ M) : ‖v‖ ≤ M := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hM).mpr fun η ↦ by simpa [Real.norm_eq_abs] using h η

private theorem tendsto_cocompact_subLaplacian_heisenbergHeatSemigroup {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) (v : C₀(HeisenbergGroupN n, ℝ)) :
    Tendsto (subLaplacian (heisenbergHeatSemigroupZeroAtInfty n hn t v))
      (cocompact (HeisenbergGroupN n)) (𝓝 0) := by
  have hint_Δ := integrable_subLaplacian_heisenbergHeatKernel hn ht
  have heq_f : (heisenbergHeatSemigroupZeroAtInfty n hn t v : HeisenbergGroupN n → ℝ) =
      heisenbergHeatSemigroup n t v :=
    funext fun ζ ↦ heisenbergHeatSemigroupZeroAtInfty_apply n hn t v ζ
  have hrep : ∀ η : HeisenbergGroupN n,
      subLaplacian (heisenbergHeatSemigroupZeroAtInfty n hn t v) η =
        ∫ ζ : HeisenbergGroupN n, v (η * ζ⁻¹) * subLaplacian (heisenbergHeatKernel n t) ζ := by
    intro η; rw [heq_f, (contDiff_heisenbergHeatSemigroup_space hn ht v η).2,
      ← heisenbergConv_eq_right v (subLaplacian (heisenbergHeatKernel n t)) η, heisenbergConv_def]
  rw [Metric.tendsto_nhds]; intro ε hε
  let I_abs : ℝ := ∫ ζ : HeisenbergGroupN n, |subLaplacian (heisenbergHeatKernel n t) ζ|
  have hI_abs : 0 ≤ I_abs := integral_nonneg fun _ ↦ abs_nonneg _
  have htail_lim : Tendsto (fun m : ℕ ↦ ∫ ζ : HeisenbergGroupN n,
      {ζ | (m : ℝ) ≤ koranyiNorm ζ}.indicator
        (fun ζ ↦ |subLaplacian (heisenbergHeatKernel n t) ζ|) ζ) atTop (𝓝 0) := by
    have hpt_lim : ∀ ζ : HeisenbergGroupN n, Tendsto (fun m : ℕ ↦
        {ζ | (m : ℝ) ≤ koranyiNorm ζ}.indicator
          (fun ζ ↦ |subLaplacian (heisenbergHeatKernel n t) ζ|) ζ) atTop (𝓝 0) := fun ζ ↦ by
      obtain ⟨M, hM⟩ := exists_nat_gt (koranyiNorm ζ)
      exact tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ Set.indicator_of_notMem
        (not_le.mpr (hM.trans_le (Nat.cast_le.mpr hm))) _
    exact (tendsto_integral_of_dominated_convergence
      (fun ζ ↦ |subLaplacian (heisenbergHeatKernel n t) ζ|)
      (fun m ↦ (hint_Δ.abs.indicator (isClosed_le continuous_const
        continuous_koranyiNorm).measurableSet).aestronglyMeasurable) hint_Δ.abs
      (fun m ↦ Eventually.of_forall fun ζ ↦ by
        rw [Real.norm_eq_abs]
        by_cases h : ζ ∈ ({ζ | (m : ℝ) ≤ koranyiNorm ζ} : Set (HeisenbergGroupN n))
        · rw [Set.indicator_of_mem h, abs_of_nonneg (abs_nonneg _)]
        · simp [Set.indicator_of_notMem h])
      (Eventually.of_forall hpt_lim)).trans_eq (by simp)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / (2 * (‖v‖ + 1))) (by positivity)
  have htail_bd : ∫ ζ : HeisenbergGroupN n,
      {ζ | (M : ℝ) ≤ koranyiNorm ζ}.indicator
        (fun ζ ↦ |subLaplacian (heisenbergHeatKernel n t) ζ|) ζ < ε / (2 * (‖v‖ + 1)) := by
    have h0 := hM M le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)] at h0
  obtain ⟨K, hK_comp, hK⟩ := mem_cocompact.mp
    (Metric.tendsto_nhds.mp (zero_at_infty v) (ε / (2 * (I_abs + 1))) (by positivity))
  have hKR : ∃ R₁ : ℝ, 0 ≤ R₁ ∧ K ⊆ closedBall (1 : HeisenbergGroupN n) R₁ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, empty_subset _⟩
    · obtain ⟨x₀, _, hx₀⟩ := hK_comp.exists_isMaxOn hne continuous_koranyiNorm.continuousOn
      exact ⟨koranyiNorm x₀, koranyiNorm_nonneg x₀, fun x hx ↦ by
        simpa [mem_closedBall, dist_eq] using isMaxOn_iff.mp hx₀ x hx⟩
  obtain ⟨R₁, _, hKR₁⟩ := hKR
  have hv_far : ∀ ξ : HeisenbergGroupN n,
      R₁ < koranyiNorm ξ → |v ξ| < ε / (2 * (I_abs + 1)) := by
    intro ξ hξ
    have hnot : ξ ∉ K := fun h ↦ by
      have : koranyiNorm ξ ≤ R₁ := by simpa [mem_closedBall, dist_eq] using hKR₁ h
      linarith
    simpa [Real.dist_eq] using hK hnot
  refine mem_cocompact.mpr ⟨closedBall (1 : HeisenbergGroupN n) (R₁ + M),
    isCompact_closedBall_one (R₁ + M), fun η hη ↦ ?_⟩
  have hη_gt : R₁ + M < koranyiNorm η := by
    simpa [mem_closedBall, dist_eq, inv_one, one_mul, not_le] using hη
  change dist (subLaplacian (heisenbergHeatSemigroupZeroAtInfty n hn t v) η) 0 < ε
  rw [Real.dist_eq, sub_zero, hrep η]
  let S : Set (HeisenbergGroupN n) := {ζ | (M : ℝ) ≤ koranyiNorm ζ}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_koranyiNorm).measurableSet
  let bd : HeisenbergGroupN n → ℝ := fun ζ ↦
    (ε / (2 * (I_abs + 1))) * |subLaplacian (heisenbergHeatKernel n t) ζ| +
      ‖v‖ * S.indicator (fun ζ ↦ |subLaplacian (heisenbergHeatKernel n t) ζ|) ζ
  have hbd_int : Integrable bd :=
    (hint_Δ.abs.const_mul _).add ((hint_Δ.abs.indicator hS_meas).const_mul _)
  have hle : |∫ ζ, v (η * ζ⁻¹) * subLaplacian (heisenbergHeatKernel n t) ζ| ≤ ∫ ζ, bd ζ := by
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd_int
        (Eventually.of_forall fun ζ ↦ ?_))
    dsimp only; rw [Real.norm_eq_abs, abs_mul]; dsimp only [bd]
    by_cases hζ : ζ ∈ S
    · rw [Set.indicator_of_mem hζ]
      linarith [mul_le_mul_of_nonneg_right (abs_zeroAtInfty_le_norm_hg v (η * ζ⁻¹)) (abs_nonneg
          (subLaplacian (heisenbergHeatKernel n t) ζ)),
        mul_nonneg (by positivity : 0 ≤ ε / (2 * (I_abs + 1)))
          (abs_nonneg (subLaplacian (heisenbergHeatKernel n t) ζ))]
    · rw [Set.indicator_of_notMem hζ, mul_zero, add_zero]
      have hk_ζ : koranyiNorm ζ < M := not_le.mp hζ
      have hk_prod : R₁ < koranyiNorm (η * ζ⁻¹) := by
        have hk := koranyiNorm_mul_le (η * ζ⁻¹) ζ
        simp only [inv_mul_cancel_right] at hk; linarith
      exact mul_le_mul_of_nonneg_right (hv_far _ hk_prod).le (abs_nonneg _)
  have hbd_eval : ∫ ζ, bd ζ =
      (ε / (2 * (I_abs + 1))) * I_abs +
        ‖v‖ * ∫ ζ, S.indicator (fun ζ ↦ |subLaplacian (heisenbergHeatKernel n t) ζ|) ζ := by
    dsimp only [bd]
    rw [integral_add (hint_Δ.abs.const_mul _) ((hint_Δ.abs.indicator hS_meas).const_mul _),
      integral_const_mul, integral_const_mul]
  have hterm1 : (ε / (2 * (I_abs + 1))) * I_abs < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [hI_abs]
  have hterm2 : ‖v‖ * ∫ ζ, S.indicator (fun ζ ↦ |subLaplacian (heisenbergHeatKernel n t) ζ|) ζ <
      ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left htail_bd.le (norm_nonneg v)
    calc ‖v‖ * ∫ ζ, S.indicator (fun ζ ↦ |subLaplacian (heisenbergHeatKernel n t) ζ|) ζ
        ≤ ‖v‖ * (ε / (2 * (‖v‖ + 1))) := h1
      _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
  linarith

/-- Image of $S_{\mathbf{H}}(t) v$ under $\Delta_{\mathbf{H}}$ as an element of $C_0(\mathbf{H}_n)$
for $t > 0$ and $v \in C_0(\mathbf{H}_n)$. -/
noncomputable def subLaplacianZeroAtInfty {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (v : C₀(HeisenbergGroupN n, ℝ)) : C₀(HeisenbergGroupN n, ℝ) where
  toFun := subLaplacian (heisenbergHeatSemigroupZeroAtInfty n hn t v)
  continuous_toFun := by
    have heq : (heisenbergHeatSemigroupZeroAtInfty n hn t v : HeisenbergGroupN n → ℝ) =
        heisenbergHeatSemigroup n t v :=
      funext fun ζ ↦ heisenbergHeatSemigroupZeroAtInfty_apply n hn t v ζ
    have hc2 := (contDiff_heisenbergHeatSemigroup_space hn ht v 1).1
    rw [← heq] at hc2
    exact continuous_subLaplacian_of_contDiff hc2
  zero_at_infty' := tendsto_cocompact_subLaplacian_heisenbergHeatSemigroup hn ht v

/-- Pointwise evaluation of `subLaplacianZeroAtInfty`. -/
@[simp, grind =]
theorem subLaplacianZeroAtInfty_apply {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (v : C₀(HeisenbergGroupN n, ℝ)) (η : HeisenbergGroupN n) :
    subLaplacianZeroAtInfty hn ht v η =
      subLaplacian (heisenbergHeatSemigroupZeroAtInfty n hn t v) η := by
  unfold subLaplacianZeroAtInfty; rfl

private theorem continuousOn_uncurry_c0 {n : ℕ} {T : ℝ} {u : ℝ → C₀(HeisenbergGroupN n, ℝ)}
    (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × HeisenbergGroupN n ↦ u p.1 p.2) (Icc 0 T ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨⟨t₀, η₀⟩, ht₀, _⟩ ↦ ?_
  rw [Metric.continuousAt_iff]; intro ε hε
  have hu_at : ContinuousWithinAt u (Icc 0 T) t₀ := hu t₀ ht₀
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousWithinAt_iff.mp hu_at (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp
    (map_continuous (u t₀)).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨⟨t, η⟩, ht, _⟩ hdist ↦ ?_⟩
  have hdt : dist t t₀ < δ₁ := (le_max_left _ _ |>.trans_lt hdist).trans_le (min_le_left _ _)
  have hdη : dist η η₀ < δ₂ := (le_max_right _ _ |>.trans_lt hdist).trans_le (min_le_right _ _)
  have h1 : |u t η - u t₀ η| < ε / 2 := (abs_zeroAtInfty_le_norm_hg (u t - u t₀) η).trans_lt
    (by simpa [dist_eq_norm] using hδ₁_bd ht hdt)
  have h2 : |u t₀ η - u t₀ η₀| < ε / 2 := by simpa [Real.dist_eq] using hδ₂_bd hdη
  have htri : |u t η - u t₀ η₀| ≤ |u t η - u t₀ η| + |u t₀ η - u t₀ η₀| := by
    simpa [sub_add_sub_cancel] using abs_add_le (u t η - u t₀ η) (u t₀ η - u t₀ η₀)
  change dist (u t η) (u t₀ η₀) < ε; rw [Real.dist_eq]; linarith

private theorem vanish_uniform_of_continuousOn_c0 {n : ℕ} {T : ℝ}
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : ContinuousOn u (Icc 0 T)) :
    ∀ ε > 0, ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
      R < koranyiNorm η → |u t η| < ε := by
  intro ε hε
  have hc_unif := isCompact_Icc.uniformContinuousOn_of_continuous hu
  rw [Metric.uniformContinuousOn_iff] at hc_unif
  obtain ⟨δ, hδ, hδ_unif⟩ := hc_unif (ε / 2) (half_pos hε)
  have hcov : Icc 0 T ⊆ ⋃ t ∈ Icc 0 T, ball t δ := fun t ht ↦ mem_biUnion ht (mem_ball_self hδ)
  obtain ⟨F, hFI, hFin, hF⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun t _ ↦ isOpen_ball) hcov
  let Ffin : Finset ℝ := hFin.toFinset
  have hR_i : ∀ t : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ η : HeisenbergGroupN n,
      R < koranyiNorm η → |u t η| < ε / 2 := by
    intro t
    obtain ⟨K, hK_comp, hK⟩ := mem_cocompact.mp
      (Metric.tendsto_nhds.mp (zero_at_infty (u t)) (ε / 2) (half_pos hε))
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun η _ ↦ by simpa [Real.dist_eq] using hK (mem_empty_iff_false η |>.mp)⟩
    · obtain ⟨x₀, _, hx₀⟩ := hK_comp.exists_isMaxOn hne continuous_koranyiNorm.continuousOn
      refine ⟨max (koranyiNorm x₀) 0, le_max_right _ _, fun η hη ↦ ?_⟩
      have hnot : η ∉ K := fun h ↦ by
        have := isMaxOn_iff.mp hx₀ η h
        linarith [le_max_left (koranyiNorm x₀) 0]
      simpa [Real.dist_eq] using hK hnot
  choose R_of _ hR_bd using hR_i
  let M : ℝ := if hne : Ffin.Nonempty then Ffin.sup' hne R_of else 0
  refine ⟨M + 1, fun t ht η hη ↦ ?_⟩
  obtain ⟨s, hsF, hts⟩ := mem_iUnion₂.mp (hF ht)
  have hsF' : s ∈ Ffin := hFin.mem_toFinset.mpr hsF
  have hdist : dist t s < δ := by simpa [mem_ball] using hts
  have hnorm : ‖u t - u s‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ_unif t ht s (hFI hsF) hdist
  have hRs : R_of s < koranyiNorm η := by
    have h1 : R_of s ≤ M := by
      dsimp [M]; split_ifs with hne
      · exact Finset.le_sup' R_of hsF'
      · exact (hne ⟨s, hsF'⟩).elim
    linarith
  have h1 : |u t η - u s η| < ε / 2 := (abs_zeroAtInfty_le_norm_hg (u t - u s) η).trans_lt hnorm
  have h2 : |u s η| < ε / 2 := hR_bd s η hRs
  have htri : |u t η| ≤ |u t η - u s η| + |u s η| := by
    simpa [sub_add_cancel] using abs_add_le (u t η - u s η) (u s η)
  linarith

/-- Uniqueness in $C([0, T], C_0(\mathbf{H}_n))$ for classical solutions of the free Heisenberg
heat equation $\partial_t u - \Delta_{\mathbf{H}} u = 0$ (`FK22072025.tex`, Proposition 2.1). -/
theorem c0_uniqueness_of_heatEq {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T)
    {u : ℝ → C₀(HeisenbergGroupN n, ℝ)} (hu : ContinuousOn u (Icc 0 T))
    (hc2 : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
      ContDiffAt ℝ 2 (u t ∘ equivProd.symm) (equivProd η))
    (hdiff : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n, DifferentiableAt ℝ (fun s ↦ u s η) t)
    (heq : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
      deriv (fun s ↦ u s η) t - subLaplacian (u t) η = 0) :
    ∀ t ∈ Icc 0 T, u t = heisenbergHeatSemigroupZeroAtInfty n hn t (u 0) := by
  let S : ℝ → C₀(HeisenbergGroupN n, ℝ) := fun t ↦ heisenbergHeatSemigroupZeroAtInfty n hn t (u 0)
  have hS_cont : ContinuousOn S (Icc 0 T) :=
    (continuous_heisenbergHeatSemigroupZeroAtInfty n hn (u 0)).continuousOn
  have hS_c2 : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (S t ∘ equivProd.symm) := fun t ht ↦ by
    have heq' : (S t : HeisenbergGroupN n → ℝ) = heisenbergHeatSemigroup n t (u 0) :=
      funext fun ζ ↦ heisenbergHeatSemigroupZeroAtInfty_apply n hn t (u 0) ζ
    rw [heq']
    exact (contDiff_heisenbergHeatSemigroup_space hn ht.1 (u 0) 1).1
  have hd_cont : ContinuousOn (fun p : ℝ × HeisenbergGroupN n ↦ (u p.1 p.2 - S p.1 p.2))
      (Icc 0 T ×ˢ univ) :=
    (continuousOn_uncurry_c0 hu).sub (continuousOn_uncurry_c0 hS_cont)
  have hd_cont' : ContinuousOn (fun p : ℝ × HeisenbergGroupN n ↦ (S p.1 p.2 - u p.1 p.2))
      (Icc 0 T ×ˢ univ) :=
    (continuousOn_uncurry_c0 hS_cont).sub (continuousOn_uncurry_c0 hu)
  have hc2_d : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
      ContDiffAt ℝ 2 ((fun ζ ↦ u t ζ - S t ζ) ∘ equivProd.symm) (equivProd η) := fun t ht η ↦
    (hc2 t ht η).sub ((hS_c2 t ht).contDiffAt)
  have hc2_d' : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
      ContDiffAt ℝ 2 ((fun ζ ↦ S t ζ - u t ζ) ∘ equivProd.symm) (equivProd η) := fun t ht η ↦
    ((hS_c2 t ht).contDiffAt).sub (hc2 t ht η)
  have hd_diff : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
      DifferentiableAt ℝ (fun s ↦ u s η - S s η) t := fun t ht η ↦
    (hdiff t ht η).sub (hasDerivAt_heisenbergHeatSemigroup hn ht.1 (u 0) η).differentiableAt
  have hd_diff' : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
      DifferentiableAt ℝ (fun s ↦ S s η - u s η) t := fun t ht η ↦
    (hasDerivAt_heisenbergHeatSemigroup hn ht.1 (u 0) η).differentiableAt.sub (hdiff t ht η)
  have hd_eq : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
      deriv (fun s ↦ u s η - S s η) t = subLaplacian (fun ζ ↦ u t ζ - S t ζ) η := by
    intro t ht η
    have hsub := ((hdiff t ht η).hasDerivAt.sub
      (hasDerivAt_heisenbergHeatSemigroup hn ht.1 (u 0) η)).deriv
    change deriv (fun s ↦ u s η - S s η) t = _ at hsub
    rw [hsub, subLaplacian_sub_of_contDiffAt (hc2 t ht η) ((hS_c2 t ht).contDiffAt),
      sub_eq_zero.mp (heq t ht η)]
  have hd_eq' : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
      deriv (fun s ↦ S s η - u s η) t = subLaplacian (fun ζ ↦ S t ζ - u t ζ) η := by
    intro t ht η
    have hsub := ((hasDerivAt_heisenbergHeatSemigroup hn ht.1 (u 0) η).sub
      (hdiff t ht η).hasDerivAt).deriv
    change deriv (fun s ↦ S s η - u s η) t = _ at hsub
    rw [hsub, subLaplacian_sub_of_contDiffAt ((hS_c2 t ht).contDiffAt) (hc2 t ht η),
      sub_eq_zero.mp (heq t ht η)]
  have hvan_u := vanish_uniform_of_continuousOn_c0 hu
  have hvan_S := vanish_heisenbergHeatSemigroup_zeroAtInfty hn T (u 0)
  have hvan_d : ∀ ε > 0, ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
      R < koranyiNorm η → |u t η - S t η| < ε := fun ε hε ↦ by
    obtain ⟨R₁, hR₁⟩ := hvan_u (ε / 2) (half_pos hε)
    obtain ⟨R₂, hR₂⟩ := hvan_S (ε / 2) (half_pos hε)
    refine ⟨max R₁ R₂, fun t ht η hη ↦ ?_⟩
    have h1 := hR₁ t ht η ((le_max_left R₁ R₂).trans_lt hη)
    have h2 := hR₂ t ht.2 η ((le_max_right R₁ R₂).trans_lt hη)
    simpa [S] using (abs_sub (u t η) (S t η)).trans_lt (add_lt_add h1 h2)
  have hvan_d' : ∀ ε > 0, ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
      R < koranyiNorm η → |S t η - u t η| < ε := fun ε hε ↦ by
    obtain ⟨R, hR⟩ := hvan_d ε hε
    exact ⟨R, fun t ht η hη ↦ by simpa [abs_sub_comm] using hR t ht η hη⟩
  have hpos1 := parabolic_nonneg_of_heatEq hT hd_cont hc2_d hd_diff hd_eq
    (fun η ↦ by simp [S]) hvan_d
  have hpos2 := parabolic_nonneg_of_heatEq hT hd_cont' hc2_d' hd_diff' hd_eq'
    (fun η ↦ by simp [S]) hvan_d'
  intro t ht; ext η; exact le_antisymm (by linarith [hpos2 t ht η]) (by linarith [hpos1 t ht η])

private theorem contDiff_dilation_prodSpace {n : ℕ} (r : ℝ) :
    ContDiff ℝ ∞ (fun p : ProdSpace n ↦ equivProd (dilation r (equivProd.symm p))) := by
  have heq : (fun p : ProdSpace n ↦ equivProd (dilation r (equivProd.symm p))) =
      fun p ↦ (r • p.1, r • p.2.1, r ^ 2 * p.2.2) := by ext p <;> simp
  rw [heq]
  have hf1 : ContDiff ℝ ∞ (Prod.fst : ProdSpace n → EuclideanSpace ℝ (Fin n)) := contDiff_fst
  have hf2 : ContDiff ℝ ∞ (fun p : ProdSpace n ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hf3 : ContDiff ℝ ∞ (fun p : ProdSpace n ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  exact ((contDiff_const (c := r)).smul hf1).prodMk
    (((contDiff_const (c := r)).smul hf2).prodMk ((contDiff_const (c := r ^ 2)).mul hf3))

private theorem contDiff_mul_left_prodSpace {n : ℕ} (η : HeisenbergGroupN n) :
    ContDiff ℝ ∞ (fun p : ProdSpace n ↦ equivProd (η⁻¹ * equivProd.symm p)) := by
  have heq : (fun p : ProdSpace n ↦ equivProd (η⁻¹ * equivProd.symm p)) =
      fun p ↦ (-η.x + p.1, -η.y + p.2.1,
        -η.τ + p.2.2 + 2 * (inner ℝ (-η.x) p.2.1 - inner ℝ p.1 (-η.y))) := by
    ext p <;> simp [equivProd_apply, mul_x, mul_y, mul_τ, inv_x, inv_y, inv_τ]
  rw [heq]
  have hbil : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ inner ℝ q.1 q.2) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ)).contDiff
  have hix : ContDiff ℝ ∞ (fun p : ProdSpace n ↦ inner ℝ (-η.x) p.2.1) :=
    hbil.comp (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd))
  have hiy : ContDiff ℝ ∞ (fun p : ProdSpace n ↦ inner ℝ p.1 (-η.y)) :=
    hbil.comp (contDiff_fst.prodMk contDiff_const)
  exact (contDiff_const.add contDiff_fst).prodMk
    ((contDiff_const.add (contDiff_fst.comp contDiff_snd)).prodMk
      (((contDiff_const.add (contDiff_snd.comp contDiff_snd)).add
        (contDiff_const.mul (hix.sub hiy)))))

private noncomputable def unitCutoff (n : ℕ) (η : HeisenbergGroupN n) : ℝ :=
  Real.smoothTransition (2 - ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2))

private theorem contDiff_unitCutoff (n : ℕ) :
    ContDiff ℝ ∞ (unitCutoff n ∘ equivProd.symm) := by
  have heq : (unitCutoff n ∘ equivProd.symm : ProdSpace n → ℝ) =
      fun p ↦ Real.smoothTransition
        (2 - ((inner ℝ p.1 p.1 + inner ℝ p.2.1 p.2.1) ^ 2 + p.2.2 ^ 2)) := by
    ext p
    simp only [Function.comp_apply, unitCutoff, equivProd_symm_apply,
      ← real_inner_self_eq_norm_sq]
  rw [heq]
  have hbil : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ inner ℝ q.1 q.2) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ)).contDiff
  have hx2 : ContDiff ℝ ∞ (fun p : ProdSpace n ↦ inner ℝ p.1 p.1) :=
    hbil.comp (contDiff_fst.prodMk contDiff_fst)
  have hy2 : ContDiff ℝ ∞ (fun p : ProdSpace n ↦ inner ℝ p.2.1 p.2.1) :=
    hbil.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (((hx2.add hy2).pow 2).add ((contDiff_snd.comp contDiff_snd).pow 2)))

private theorem unitCutoff_vanish_gt {n : ℕ} {η : HeisenbergGroupN n} (hη : 2 < koranyiNorm η) :
    unitCutoff n η = 0 := by
  have hq : 2 ≤ (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2 := by
    rw [← koranyiNorm_pow_four η]
    exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hη.le 4)
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem unitCutoff_eq_one {n : ℕ} {η : HeisenbergGroupN n} (hη : koranyiNorm η ≤ 1) :
    unitCutoff n η = 1 := by
  have hq : (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ^ 2 + η.τ ^ 2 ≤ 1 := by
    rw [← koranyiNorm_pow_four η]
    exact (pow_le_pow_left₀ (koranyiNorm_nonneg η) hη 4).trans_eq (by norm_num)
  exact Real.smoothTransition.one_of_one_le (by linarith)

private theorem unitCutoff_leftFieldX_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : Fin n, ∀ u : HeisenbergGroupN n,
      |leftFieldX j (unitCutoff n) u| ≤ M := by
  have hφ_cd : ContDiff ℝ 1 (unitCutoff n ∘ equivProd.symm) :=
    (contDiff_unitCutoff n).of_le (by simp)
  have hball : ∀ j : Fin n, ∃ Bj : ℝ, ∀ u ∈ closedBall (1 : HeisenbergGroupN n) 2,
      |leftFieldX j (unitCutoff n) u| ≤ Bj := fun j ↦
    (isCompact_closedBall_one (n := n) 2).exists_bound_of_continuousOn
      (continuous_leftFieldX_of_contDiff j hφ_cd).continuousOn
  choose B hB using hball
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨max (Finset.univ.sup' Finset.univ_nonempty B) 0, le_max_right _ _, fun j u ↦ ?_⟩
  rcases le_or_gt (koranyiNorm u) 2 with hle | hgt
  · exact (hB j u (by simpa [mem_closedBall, dist_eq, inv_one, one_mul] using hle)).trans
      ((Finset.le_sup' B (Finset.mem_univ j)).trans (le_max_left _ _))
  · have h0 : leftFieldX j (unitCutoff n) u = 0 := by
      have hc : ContinuousAt (fun s : ℝ ↦ u * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) 0 :=
        (continuous_const.mul (continuous_heisenbergMk (by fun_prop)
          continuous_const continuous_const)).continuousAt
      have h0_eq : u * (⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ : HeisenbergGroupN n) =
          u := by
        have h1 : (⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ : HeisenbergGroupN n) = 1 := by
          ext <;> simp
        rw [h1, mul_one]
      have hlt : 2 < koranyiNorm
          (u * (⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ : HeisenbergGroupN n)) := by
        rw [h0_eq]; exact hgt
      have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), 2 < koranyiNorm
          (u * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) :=
        hc.tendsto ((isOpen_lt continuous_const continuous_koranyiNorm).mem_nhds hlt)
      have hev : (fun s : ℝ ↦ unitCutoff n (u * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 0] 0 :=
        hmem.mono fun s hs ↦ unitCutoff_vanish_gt hs
      rw [leftFieldX_def, hev.deriv_eq]; simp
    rw [h0, abs_zero]; exact le_max_right _ _

private theorem unitCutoff_leftFieldY_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : Fin n, ∀ u : HeisenbergGroupN n,
      |leftFieldY j (unitCutoff n) u| ≤ M := by
  have hφ_cd : ContDiff ℝ 1 (unitCutoff n ∘ equivProd.symm) :=
    (contDiff_unitCutoff n).of_le (by simp)
  have hball : ∀ j : Fin n, ∃ Bj : ℝ, ∀ u ∈ closedBall (1 : HeisenbergGroupN n) 2,
      |leftFieldY j (unitCutoff n) u| ≤ Bj := fun j ↦
    (isCompact_closedBall_one (n := n) 2).exists_bound_of_continuousOn
      (continuous_leftFieldY_of_contDiff j hφ_cd).continuousOn
  choose B hB using hball
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨max (Finset.univ.sup' Finset.univ_nonempty B) 0, le_max_right _ _, fun j u ↦ ?_⟩
  rcases le_or_gt (koranyiNorm u) 2 with hle | hgt
  · exact (hB j u (by simpa [mem_closedBall, dist_eq, inv_one, one_mul] using hle)).trans
      ((Finset.le_sup' B (Finset.mem_univ j)).trans (le_max_left _ _))
  · have h0 : leftFieldY j (unitCutoff n) u = 0 := by
      have hc : ContinuousAt (fun s : ℝ ↦ u * ⟨0, s • EuclideanSpace.single j 1, 0⟩) 0 :=
        (continuous_const.mul (continuous_heisenbergMk continuous_const (by fun_prop)
          continuous_const)).continuousAt
      have h0_eq : u * (⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ : HeisenbergGroupN n) =
          u := by
        have h1 : (⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ : HeisenbergGroupN n) = 1 := by
          ext <;> simp
        rw [h1, mul_one]
      have hlt : 2 < koranyiNorm
          (u * (⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ : HeisenbergGroupN n)) := by
        rw [h0_eq]; exact hgt
      have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), 2 < koranyiNorm
          (u * ⟨0, s • EuclideanSpace.single j 1, 0⟩) :=
        hc.tendsto ((isOpen_lt continuous_const continuous_koranyiNorm).mem_nhds hlt)
      have hev : (fun s : ℝ ↦ unitCutoff n (u * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 0] 0 :=
        hmem.mono fun s hs ↦ unitCutoff_vanish_gt hs
      rw [leftFieldY_def, hev.deriv_eq]; simp
    rw [h0, abs_zero]; exact le_max_right _ _

private theorem unitCutoff_subLaplacian_bound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : HeisenbergGroupN n, |subLaplacian (unitCutoff n) u| ≤ M := by
  have hφ_cd2 : ContDiff ℝ 2 (unitCutoff n ∘ equivProd.symm) :=
    (contDiff_unitCutoff n).of_le (by simp)
  obtain ⟨B, hB⟩ := (isCompact_closedBall_one (n := n) 2).exists_bound_of_continuousOn
    (continuous_subLaplacian_of_contDiff hφ_cd2).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u ↦ ?_⟩
  rcases le_or_gt (koranyiNorm u) 2 with hle | hgt
  · exact (hB u (by simpa [mem_closedBall, dist_eq, inv_one, one_mul] using hle)).trans
      (le_max_left _ _)
  · have h0 : subLaplacian (unitCutoff n) u = 0 := by
      let U : Set (ProdSpace n) := {q | 2 < koranyiNorm (equivProd.symm q)}
      have hU_open : IsOpen U :=
        isOpen_lt continuous_const (continuous_koranyiNorm.comp homeomorphProd.symm.continuous)
      have hU_mem : equivProd u ∈ U := by simpa [U] using hgt
      have hU_zero : ∀ q ∈ U, (unitCutoff n ∘ equivProd.symm) =ᶠ[𝓝 q] 0 := fun q hq ↦ by
        filter_upwards [hU_open.mem_nhds hq] with q' hq'
        exact unitCutoff_vanish_gt hq'
      have hfd1 : fderiv ℝ (unitCutoff n ∘ equivProd.symm) =ᶠ[𝓝 (equivProd u)] 0 := by
        filter_upwards [hU_open.mem_nhds hU_mem] with q hq
        rw [(hU_zero q hq).fderiv_eq]; simp
      have hfd2 : fderiv ℝ (fderiv ℝ (unitCutoff n ∘ equivProd.symm)) (equivProd u) = 0 := by
        rw [hfd1.fderiv_eq]; simp
      rw [subLaplacian_eq_fderiv hφ_cd2.contDiffAt, hfd2]; simp
    rw [h0, abs_zero]; exact le_max_right _ _

private noncomputable def cutoffSeq (n k : ℕ) (ξ : HeisenbergGroupN n) : ℝ :=
  unitCutoff n (dilation ((k + 1 : ℝ)⁻¹) ξ)

private theorem contDiff_cutoffSeq (n k : ℕ) :
    ContDiff ℝ 2 (cutoffSeq n k ∘ equivProd.symm) := by
  have hcomp_eq : cutoffSeq n k ∘ equivProd.symm =
      (unitCutoff n ∘ equivProd.symm) ∘
        fun p : ProdSpace n ↦ equivProd (dilation ((k + 1 : ℝ)⁻¹) (equivProd.symm p)) :=
    funext fun p ↦ congrArg (unitCutoff n) (equivProd.symm_apply_apply _).symm
  rw [hcomp_eq]
  exact ((contDiff_unitCutoff n).comp (contDiff_dilation_prodSpace ((k + 1 : ℝ)⁻¹))).of_le
    (by norm_num)

private theorem hasCompactSupport_cutoffSeq (n k : ℕ) : HasCompactSupport (cutoffSeq n k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall_one (n := n) (2 * (k + 1))) fun ξ hξ ↦ ?_
  rw [Function.mem_support] at hξ
  rw [mem_closedBall, dist_eq, inv_one, one_mul]
  by_contra hlt; push Not at hlt
  apply hξ
  refine unitCutoff_vanish_gt ?_
  rw [koranyiNorm_dilation, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹), inv_mul_eq_div,
    lt_div_iff₀ (by positivity)]
  exact hlt

private theorem abs_cutoffSeq_le_one (n k : ℕ) (ξ : HeisenbergGroupN n) :
    |cutoffSeq n k ξ| ≤ 1 := by
  rw [cutoffSeq, unitCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem tendsto_cutoffSeq_one (n : ℕ) (ξ : HeisenbergGroupN n) :
    Tendsto (fun k ↦ cutoffSeq n k ξ) atTop (𝓝 1) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (koranyiNorm ξ)
  refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ unitCutoff_eq_one ?_
  rw [koranyiNorm_dilation, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹), inv_mul_eq_div,
    div_le_one (by positivity)]
  exact hK.le.trans (by exact_mod_cast Nat.le_succ_of_le hk)

/-- Commutation $\Delta_{\mathbf{H}}(S_{\mathbf{H}}(t) w) = S_{\mathbf{H}}(t)
(\Delta_{\mathbf{H}} w)$ for $w \in C^2(\mathbf{H}_n) \cap C_0(\mathbf{H}_n)$ with
$\Delta_{\mathbf{H}} w \in C_0(\mathbf{H}_n)$ (`FK22072025.tex`, Proposition 2.2). -/
theorem subLaplacian_heisenbergHeatSemigroup_comm {n : ℕ} (hn : 1 ≤ n)
    {w Δw : C₀(HeisenbergGroupN n, ℝ)} (hw : ContDiff ℝ 2 (w ∘ equivProd.symm))
    (hΔw : ∀ η : HeisenbergGroupN n, Δw η = subLaplacian w η) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    subLaplacian (heisenbergHeatSemigroupZeroAtInfty n hn t w) η =
      heisenbergHeatSemigroupZeroAtInfty n hn t Δw η := by
  have heq_w : (heisenbergHeatSemigroupZeroAtInfty n hn t w : HeisenbergGroupN n → ℝ) =
      heisenbergHeatSemigroup n t w :=
    funext fun ζ ↦ heisenbergHeatSemigroupZeroAtInfty_apply n hn t w ζ
  rw [heq_w, (contDiff_heisenbergHeatSemigroup_space hn ht w η).2,
    heisenbergHeatSemigroupZeroAtInfty_apply, heisenbergHeatSemigroup_eq_heisenbergConv ht,
    heisenbergConv_eq_right]
  let h : HeisenbergGroupN n → ℝ := fun ξ ↦ heisenbergHeatKernel n t (ξ⁻¹ * η)
  have hh_eq_left : h = fun ξ ↦ heisenbergHeatKernel n t (η⁻¹ * ξ) := funext fun ξ ↦ by
    dsimp [h]
    rw [← HeisenbergGroupN.heisenbergHeatKernel_inv hn t (ξ⁻¹ * η), mul_inv_rev, inv_inv]
  have hh_cd : ContDiff ℝ 2 (h ∘ equivProd.symm) := by
    rw [hh_eq_left]
    exact ((contDiff_heisenbergHeatKernel_space hn ht).comp
      (contDiff_mul_left_prodSpace η)).of_le (by simp)
  have hh_X : ∀ j ξ, leftFieldX j h ξ = leftFieldX j (heisenbergHeatKernel n t) (η⁻¹ * ξ) :=
    fun j ξ ↦ by rw [hh_eq_left]; exact leftFieldX_comp_mul_left j (heisenbergHeatKernel n t) η⁻¹ ξ
  have hh_Y : ∀ j ξ, leftFieldY j h ξ = leftFieldY j (heisenbergHeatKernel n t) (η⁻¹ * ξ) :=
    fun j ξ ↦ by rw [hh_eq_left]; exact leftFieldY_comp_mul_left j (heisenbergHeatKernel n t) η⁻¹ ξ
  have hh_Δ : ∀ ξ, subLaplacian h ξ = subLaplacian (heisenbergHeatKernel n t) (ξ⁻¹ * η) :=
    fun ξ ↦ by
      rw [hh_eq_left, subLaplacian_comp_mul_left (heisenbergHeatKernel n t) η⁻¹ ξ,
        ← subLaplacian_heisenbergHeatKernel_inv hn ht (η⁻¹ * ξ), mul_inv_rev, inv_inv]
  have hint_h : Integrable h := by
    rw [hh_eq_left]; exact (integrable_heisenbergHeatKernel hn ht).comp_mul_left η⁻¹
  have hint_hX : ∀ j, Integrable (leftFieldX j h) := fun j ↦ by
    rw [show leftFieldX j h = fun ξ ↦ leftFieldX j (heisenbergHeatKernel n t) (η⁻¹ * ξ) from
      funext (hh_X j)]
    exact (integrable_leftFieldX_heisenbergHeatKernel hn j ht).comp_mul_left η⁻¹
  have hint_hY : ∀ j, Integrable (leftFieldY j h) := fun j ↦ by
    rw [show leftFieldY j h = fun ξ ↦ leftFieldY j (heisenbergHeatKernel n t) (η⁻¹ * ξ) from
      funext (hh_Y j)]
    exact (integrable_leftFieldY_heisenbergHeatKernel hn j ht).comp_mul_left η⁻¹
  have hint_hΔ : Integrable (subLaplacian h) := by
    rw [show subLaplacian h = fun ξ ↦ subLaplacian (heisenbergHeatKernel n t) (η⁻¹ * ξ) from
      funext fun ξ ↦ by rw [hh_eq_left]; exact subLaplacian_comp_mul_left _ η⁻¹ ξ]
    exact (integrable_subLaplacian_heisenbergHeatKernel hn ht).comp_mul_left η⁻¹
  obtain ⟨MX, hMX_nn, hMX_bd⟩ := unitCutoff_leftFieldX_bound hn
  obtain ⟨MY, hMY_nn, hMY_bd⟩ := unitCutoff_leftFieldY_bound hn
  obtain ⟨MΔ, hMΔ_nn, hMΔ_bd⟩ := unitCutoff_subLaplacian_bound n
  have hχ_X_bd : ∀ k j ξ, |leftFieldX j (cutoffSeq n k) ξ| ≤ (k + 1 : ℝ)⁻¹ * MX :=
    fun k j ξ ↦ by
      have hcomp := leftFieldX_comp_dilation (f := unitCutoff n) j ((k + 1 : ℝ)⁻¹) ξ
      change leftFieldX j (cutoffSeq n k) ξ =
        (k + 1 : ℝ)⁻¹ * leftFieldX j (unitCutoff n) (dilation ((k + 1 : ℝ)⁻¹) ξ) at hcomp
      rw [hcomp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hMX_bd j _) (by positivity)
  have hχ_Y_bd : ∀ k j ξ, |leftFieldY j (cutoffSeq n k) ξ| ≤ (k + 1 : ℝ)⁻¹ * MY :=
    fun k j ξ ↦ by
      have hcomp := leftFieldY_comp_dilation (f := unitCutoff n) j ((k + 1 : ℝ)⁻¹) ξ
      change leftFieldY j (cutoffSeq n k) ξ =
        (k + 1 : ℝ)⁻¹ * leftFieldY j (unitCutoff n) (dilation ((k + 1 : ℝ)⁻¹) ξ) at hcomp
      rw [hcomp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hMY_bd j _) (by positivity)
  have hχ_Δ_bd : ∀ k ξ, |subLaplacian (cutoffSeq n k) ξ| ≤ ((k + 1 : ℝ)⁻¹) ^ 2 * MΔ :=
    fun k ξ ↦ by
      have hcomp := subLaplacian_comp_dilation (f := unitCutoff n) ((k + 1 : ℝ)⁻¹) ξ
      change subLaplacian (cutoffSeq n k) ξ =
        ((k + 1 : ℝ)⁻¹) ^ 2 * subLaplacian (unitCutoff n) (dilation ((k + 1 : ℝ)⁻¹) ξ) at hcomp
      rw [hcomp, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hMΔ_bd _) (sq_nonneg _)
  have hw_cont : Continuous w :=
    (hw.continuous.comp homeomorphProd.continuous).congr fun ξ ↦ by simp
  have hΔw_cont : Continuous (subLaplacian w) := continuous_subLaplacian_of_contDiff hw
  have hh_cont : Continuous h := by
    rw [hh_eq_left]
    exact (continuous_heisenbergHeatKernel hn ht).comp (continuous_const.mul continuous_id)
  have hhX_cont : ∀ j, Continuous (leftFieldX j h) := fun j ↦ by
    rw [show leftFieldX j h = fun ξ ↦ leftFieldX j (heisenbergHeatKernel n t) (η⁻¹ * ξ) from
      funext (hh_X j)]
    exact (continuous_leftFieldX_heisenbergHeatKernel hn j ht).comp
      (continuous_const.mul continuous_id)
  have hhY_cont : ∀ j, Continuous (leftFieldY j h) := fun j ↦ by
    rw [show leftFieldY j h = fun ξ ↦ leftFieldY j (heisenbergHeatKernel n t) (η⁻¹ * ξ) from
      funext (hh_Y j)]
    exact (continuous_leftFieldY_heisenbergHeatKernel hn j ht).comp
      (continuous_const.mul continuous_id)
  have hχ_c : ∀ k, Continuous (cutoffSeq n k) := fun k ↦
    ((contDiff_cutoffSeq n k).continuous.comp homeomorphProd.continuous).congr fun ξ ↦ by simp
  have hχ_Xc : ∀ k j, Continuous (leftFieldX j (cutoffSeq n k)) := fun k j ↦
    continuous_leftFieldX_of_contDiff j ((contDiff_cutoffSeq n k).of_le one_le_two)
  have hχ_Yc : ∀ k j, Continuous (leftFieldY j (cutoffSeq n k)) := fun k j ↦
    continuous_leftFieldY_of_contDiff j ((contDiff_cutoffSeq n k).of_le one_le_two)
  have hχ_Δc : ∀ k, Continuous (subLaplacian (cutoffSeq n k)) := fun k ↦
    continuous_subLaplacian_of_contDiff (contDiff_cutoffSeq n k)
  have hinv_lim : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hL_lim : Tendsto (fun k : ℕ ↦
      ∫ ξ : HeisenbergGroupN n, subLaplacian h ξ * (w ξ * cutoffSeq n k ξ))
      atTop (𝓝 (∫ ξ : HeisenbergGroupN n, subLaplacian h ξ * w ξ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖w‖ * |subLaplacian h ξ|)
      (fun k ↦ ((continuous_subLaplacian_of_contDiff hh_cd).mul
        (hw_cont.mul (hχ_c k))).aestronglyMeasurable)
      (hint_hΔ.abs.const_mul ‖w‖)
      (fun k ↦ Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |subLaplacian h ξ| * (|w ξ| * |cutoffSeq n k ξ|)
            ≤ |subLaplacian h ξ| * (‖w‖ * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (abs_zeroAtInfty_le_norm_hg w ξ)
                (abs_cutoffSeq_le_one n k ξ) (abs_nonneg _) (norm_nonneg w)) (abs_nonneg _)
          _ = ‖w‖ * |subLaplacian h ξ| := by ring)
      (Eventually.of_forall fun ξ ↦ by
        simpa using (tendsto_const_nhds (x := subLaplacian h ξ)).mul
          ((tendsto_const_nhds (x := w ξ)).mul (tendsto_cutoffSeq_one n ξ)))
  have hR1_lim : Tendsto (fun k : ℕ ↦
      ∫ ξ : HeisenbergGroupN n, subLaplacian w ξ * (cutoffSeq n k ξ * h ξ))
      atTop (𝓝 (∫ ξ : HeisenbergGroupN n, subLaplacian w ξ * h ξ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖Δw‖ * |h ξ|)
      (fun k ↦ (hΔw_cont.mul ((hχ_c k).mul hh_cont)).aestronglyMeasurable)
      (hint_h.abs.const_mul ‖Δw‖)
      (fun k ↦ Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, ← hΔw ξ]
        calc |Δw ξ| * (|cutoffSeq n k ξ| * |h ξ|)
            ≤ ‖Δw‖ * (1 * |h ξ|) :=
              mul_le_mul (abs_zeroAtInfty_le_norm_hg Δw ξ)
                (mul_le_mul_of_nonneg_right (abs_cutoffSeq_le_one n k ξ) (abs_nonneg _))
                (by positivity) (norm_nonneg Δw)
          _ = ‖Δw‖ * |h ξ| := by ring)
      (Eventually.of_forall fun ξ ↦ by
        simpa using (tendsto_const_nhds (x := subLaplacian w ξ)).mul
          ((tendsto_cutoffSeq_one n ξ).mul (tendsto_const_nhds (x := h ξ))))
  have hcross_lim : ∀ j : Fin n, Tendsto (fun k : ℕ ↦ ∫ ξ : HeisenbergGroupN n,
      w ξ * (leftFieldX j h ξ * leftFieldX j (cutoffSeq n k) ξ +
        leftFieldY j h ξ * leftFieldY j (cutoffSeq n k) ξ)) atTop (𝓝 0) := fun j ↦ by
    refine (tendsto_integral_of_dominated_convergence
      (fun ξ ↦ ‖w‖ * (MX * |leftFieldX j h ξ| + MY * |leftFieldY j h ξ|))
      (fun k ↦ (hw_cont.mul (((hhX_cont j).mul (hχ_Xc k j)).add
        ((hhY_cont j).mul (hχ_Yc k j)))).aestronglyMeasurable)
      (((hint_hX j).abs.const_mul MX).add ((hint_hY j).abs.const_mul MY) |>.const_mul ‖w‖)
      (fun k ↦ Eventually.of_forall fun ξ ↦ by
        simp only [Pi.mul_apply, Pi.add_apply, Real.norm_eq_abs, abs_mul]
        have hsum : |leftFieldX j h ξ * leftFieldX j (cutoffSeq n k) ξ +
            leftFieldY j h ξ * leftFieldY j (cutoffSeq n k) ξ| ≤
            MX * |leftFieldX j h ξ| + MY * |leftFieldY j h ξ| := by
          have hk1 : (k + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
          have h1 := (hχ_X_bd k j ξ).trans (mul_le_of_le_one_left hMX_nn hk1)
          have h2 := (hχ_Y_bd k j ξ).trans (mul_le_of_le_one_left hMY_nn hk1)
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, mul_comm MX]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          · rw [abs_mul, mul_comm MY]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        exact mul_le_mul (abs_zeroAtInfty_le_norm_hg w ξ) hsum (abs_nonneg _) (norm_nonneg w))
      (Eventually.of_forall fun ξ ↦ by
        have hX0 : Tendsto (fun k ↦ leftFieldX j (cutoffSeq n k) ξ) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
            tendsto_const_nhds (by simpa using hinv_lim.mul_const MX)
            (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa [Real.norm_eq_abs] using hχ_X_bd k j ξ))
        have hY0 : Tendsto (fun k ↦ leftFieldY j (cutoffSeq n k) ξ) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
            tendsto_const_nhds (by simpa using hinv_lim.mul_const MY)
            (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa [Real.norm_eq_abs] using hχ_Y_bd k j ξ))
        simpa using (tendsto_const_nhds (x := w ξ)).mul
          (((tendsto_const_nhds (x := leftFieldX j h ξ)).mul hX0).add
            ((tendsto_const_nhds (x := leftFieldY j h ξ)).mul hY0)))).trans_eq (by simp)
  have hR3_lim : Tendsto (fun k : ℕ ↦ ∫ ξ : HeisenbergGroupN n,
      w ξ * (h ξ * subLaplacian (cutoffSeq n k) ξ)) atTop (𝓝 0) := by
    refine (tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖w‖ * MΔ * |h ξ|)
      (fun k ↦ (hw_cont.mul (hh_cont.mul (hχ_Δc k))).aestronglyMeasurable)
      (hint_h.abs.const_mul (‖w‖ * MΔ))
      (fun k ↦ Eventually.of_forall fun ξ ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        have hk2 : ((k + 1 : ℝ)⁻¹) ^ 2 ≤ 1 := by
          have hk1 : (k + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
          nlinarith [show (0 : ℝ) ≤ (k + 1 : ℝ)⁻¹ by positivity]
        have h1 : |subLaplacian (cutoffSeq n k) ξ| ≤ MΔ :=
          (hχ_Δ_bd k ξ).trans (mul_le_of_le_one_left hMΔ_nn hk2)
        calc |w ξ| * (|h ξ| * |subLaplacian (cutoffSeq n k) ξ|)
            ≤ ‖w‖ * (|h ξ| * MΔ) := mul_le_mul (abs_zeroAtInfty_le_norm_hg w ξ)
              (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (by positivity) (norm_nonneg w)
          _ = ‖w‖ * MΔ * |h ξ| := by ring)
      (Eventually.of_forall fun ξ ↦ by
        have hΔ0 : Tendsto (fun k ↦ subLaplacian (cutoffSeq n k) ξ) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
            tendsto_const_nhds (by simpa using (hinv_lim.pow 2).mul_const MΔ)
            (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa [Real.norm_eq_abs] using hχ_Δ_bd k ξ))
        simpa using (tendsto_const_nhds (x := w ξ)).mul
          ((tendsto_const_nhds (x := h ξ)).mul hΔ0))).trans_eq (by simp)
  have hRHS_lim : Tendsto (fun k : ℕ ↦
      (∫ ξ : HeisenbergGroupN n, subLaplacian w ξ * (cutoffSeq n k ξ * h ξ)) -
        2 * ∑ j : Fin n, (∫ ξ : HeisenbergGroupN n,
          w ξ * (leftFieldX j h ξ * leftFieldX j (cutoffSeq n k) ξ +
            leftFieldY j h ξ * leftFieldY j (cutoffSeq n k) ξ)) -
        (∫ ξ : HeisenbergGroupN n, w ξ * (h ξ * subLaplacian (cutoffSeq n k) ξ)))
      atTop (𝓝 (∫ ξ : HeisenbergGroupN n, subLaplacian w ξ * h ξ)) := by
    have hsum : Tendsto (fun k : ℕ ↦ ∑ j : Fin n, ∫ ξ : HeisenbergGroupN n,
        w ξ * (leftFieldX j h ξ * leftFieldX j (cutoffSeq n k) ξ +
          leftFieldY j h ξ * leftFieldY j (cutoffSeq n k) ξ)) atTop (𝓝 0) := by
      let g : Fin n → ℕ → ℝ := fun j k ↦ ∫ ξ : HeisenbergGroupN n,
        w ξ * (leftFieldX j h ξ * leftFieldX j (cutoffSeq n k) ξ +
          leftFieldY j h ξ * leftFieldY j (cutoffSeq n k) ξ)
      have hfin : ∀ S : Finset (Fin n), Tendsto (fun k ↦ ∑ j ∈ S, g j k) atTop (𝓝 0) := by
        intro S; refine Finset.induction_on S tendsto_const_nhds fun j s hj ih ↦ ?_
        simpa [Finset.sum_insert hj] using (hcross_lim j).add ih
      simpa [g] using hfin Finset.univ
    simpa using (hR1_lim.sub (tendsto_const_nhds.mul hsum)).sub hR3_lim
  have h_eq_k : ∀ k : ℕ,
      (∫ ξ : HeisenbergGroupN n, subLaplacian h ξ * (w ξ * cutoffSeq n k ξ)) =
        (∫ ξ : HeisenbergGroupN n, subLaplacian w ξ * (cutoffSeq n k ξ * h ξ)) -
          2 * ∑ j : Fin n, (∫ ξ : HeisenbergGroupN n,
            w ξ * (leftFieldX j h ξ * leftFieldX j (cutoffSeq n k) ξ +
              leftFieldY j h ξ * leftFieldY j (cutoffSeq n k) ξ)) -
          (∫ ξ : HeisenbergGroupN n, w ξ * (h ξ * subLaplacian (cutoffSeq n k) ξ)) := fun k ↦
    integral_subLaplacian_mul_cutoff_eq hh_cd hw (contDiff_cutoffSeq n k)
      (hasCompactSupport_cutoffSeq n k)
  have hlim_eq := tendsto_nhds_unique hL_lim (hRHS_lim.congr fun k ↦ (h_eq_k k).symm)
  calc ∫ ξ : HeisenbergGroupN n, w ξ * subLaplacian (heisenbergHeatKernel n t) (ξ⁻¹ * η)
      = ∫ ξ : HeisenbergGroupN n, subLaplacian h ξ * w ξ := by
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only; rw [hh_Δ ξ, mul_comm]
    _ = ∫ ξ : HeisenbergGroupN n, subLaplacian w ξ * h ξ := hlim_eq
    _ = ∫ ξ : HeisenbergGroupN n, Δw ξ * heisenbergHeatKernel n t (ξ⁻¹ * η) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only; rw [hΔw ξ]

/-- Strong right-hand derivative at $t = 0$ of $t \mapsto S_{\mathbf{H}}(t) w$ in
$C_0(\mathbf{H}_n)$ equals $\Delta_{\mathbf{H}} w$ for $w \in C^2(\mathbf{H}_n) \cap
C_0(\mathbf{H}_n)$ with $\Delta_{\mathbf{H}} w \in C_0(\mathbf{H}_n)$ (`FK22072025.tex`,
Proposition 2.2). -/
theorem hasDerivWithinAt_heisenbergHeatSemigroupZeroAtInfty_zero {n : ℕ} (hn : 1 ≤ n)
    {w Δw : C₀(HeisenbergGroupN n, ℝ)} (hw : ContDiff ℝ 2 (w ∘ equivProd.symm))
    (hΔw : ∀ η : HeisenbergGroupN n, Δw η = subLaplacian w η) :
    HasDerivWithinAt (fun t : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn t w) Δw (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici (0 : ℝ) \ {0} = Ioi 0 by ext; simp]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont : ContinuousAt (fun r : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn r Δw) 0 :=
    (continuous_heisenbergHeatSemigroupZeroAtInfty n hn Δw).continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {t} ht_mem ht_dist ↦ ?_⟩
  have ht_pos : 0 < t := ht_mem
  have ht_lt_δ : t < δ := by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_dist
  rw [dist_eq_norm, slope_def_module, sub_zero, heisenbergHeatSemigroupZeroAtInfty_zero hn w]
  have hnorm_le : ‖t⁻¹ • (heisenbergHeatSemigroupZeroAtInfty n hn t w - w) - Δw‖ ≤ ε / 2 := by
    refine norm_zeroAtInfty_le_hg (by positivity) fun η ↦ ?_
    let fη : ℝ → ℝ := fun s ↦ heisenbergHeatSemigroupZeroAtInfty n hn s w η
    let fη' : ℝ → ℝ := fun s ↦ heisenbergHeatSemigroupZeroAtInfty n hn s Δw η
    have hfη_cont : ContinuousOn fη (Icc 0 t) :=
      ((zeroAtInftyEvalCLM n η).continuous.comp
        (continuous_heisenbergHeatSemigroupZeroAtInfty n hn w)).continuousOn
    have hfη_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt fη (fη' s) s := fun s hs ↦ by
      have hd := hasDerivAt_heisenbergHeatSemigroup hn hs.1 w η
      rwa [subLaplacian_heisenbergHeatSemigroup_comm hn hw hΔw hs.1 η] at hd
    obtain ⟨s, hs, hs_eq⟩ := exists_hasDerivAt_eq_slope fη fη' ht_pos hfη_cont hfη_deriv
    have h0_eq : fη 0 = w η := by simp [fη]
    have hpt : (t⁻¹ • (heisenbergHeatSemigroupZeroAtInfty n hn t w - w) - Δw) η =
        fη' s - Δw η := by
      simp only [sub_apply, smul_apply, smul_eq_mul, inv_mul_eq_div]
      change (fη t - w η) / t - Δw η = fη' s - Δw η
      rw [sub_zero] at hs_eq
      rw [← h0_eq, hs_eq]
    rw [hpt]
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans ht_lt_δ
    have hns : ‖heisenbergHeatSemigroupZeroAtInfty n hn s Δw - Δw‖ < ε / 2 := by
      simpa [dist_eq_norm, heisenbergHeatSemigroupZeroAtInfty_zero] using hδ_ball hs_dist
    have hpt_le := (abs_zeroAtInfty_le_norm_hg
      (heisenbergHeatSemigroupZeroAtInfty n hn s Δw - Δw) η).trans hns.le
    simpa only [fη', sub_apply] using hpt_le
  exact hnorm_le.trans_lt (half_lt_self hε)

/-- Strong differentiability $\frac{d}{dt} S_{\mathbf{H}}(t) v = \Delta_{\mathbf{H}}
S_{\mathbf{H}}(t) v$ in $C_0(\mathbf{H}_n)$ for all $t > 0$ and $v \in C_0(\mathbf{H}_n)$
(`FK22072025.tex`, Proposition 2.2). -/
theorem hasDerivAt_heisenbergHeatSemigroupZeroAtInfty {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (v : C₀(HeisenbergGroupN n, ℝ)) :
    HasDerivAt (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn s v)
      (subLaplacianZeroAtInfty hn ht v) t := by
  have ht2 : 0 < t / 2 := half_pos ht
  let w : C₀(HeisenbergGroupN n, ℝ) := heisenbergHeatSemigroupZeroAtInfty n hn (t / 2) v
  let Δw : C₀(HeisenbergGroupN n, ℝ) := subLaplacianZeroAtInfty hn ht2 v
  have hw_cd : ContDiff ℝ 2 (w ∘ equivProd.symm) := by
    have heq : (w : HeisenbergGroupN n → ℝ) = heisenbergHeatSemigroup n (t / 2) v :=
      funext fun ζ ↦ heisenbergHeatSemigroupZeroAtInfty_apply n hn (t / 2) v ζ
    rw [heq]; exact (contDiff_heisenbergHeatSemigroup_space hn ht2 v 1).1
  have hΔw_eq : ∀ η, Δw η = subLaplacian w η := fun _ ↦ rfl
  have hsub_eq : subLaplacianZeroAtInfty hn ht v =
      heisenbergHeatSemigroupZeroAtInfty n hn (t / 2) Δw := by
    ext η; change subLaplacian (heisenbergHeatSemigroupZeroAtInfty n hn t v) η = _
    conv_lhs => rw [show t = t / 2 + t / 2 by ring,
      ← heisenbergHeatSemigroupZeroAtInfty_add hn ht2.le ht2.le]
    exact subLaplacian_heisenbergHeatSemigroup_comm hn hw_cd hΔw_eq ht2 η
  have hderiv_w : HasDerivAt (fun r : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn r w)
      (heisenbergHeatSemigroupZeroAtInfty n hn (t / 2) Δw) (t / 2) := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont : ContinuousAt (fun r : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn r Δw) (t / 2) :=
      (continuous_heisenbergHeatSemigroupZeroAtInfty n hn Δw).continuousAt
    obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    refine ⟨min δ₁ (t / 4), lt_min hδ₁ (by positivity), fun {r} hr_ne hr_dist ↦ ?_⟩
    have hr_pos : 0 < r := by
      have : |r - t / 2| < t / 4 := (Real.dist_eq r (t / 2) ▸ hr_dist).trans_le (min_le_right _ _)
      linarith [(abs_lt.mp this).1]
    have hlt_norm : ‖slope (fun r : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn r w) (t / 2) r -
        heisenbergHeatSemigroupZeroAtInfty n hn (t / 2) Δw‖ ≤ ε / 2 := by
      refine norm_zeroAtInfty_le_hg (by positivity) fun η ↦ ?_
      let fη : ℝ → ℝ := fun u ↦ heisenbergHeatSemigroupZeroAtInfty n hn u w η
      let fη' : ℝ → ℝ := fun u ↦ heisenbergHeatSemigroupZeroAtInfty n hn u Δw η
      rcases lt_or_gt_of_ne (hr_ne : r ≠ t / 2) with hr_lt | hr_gt
      · have hfη_cont : ContinuousOn fη (Icc r (t / 2)) :=
          ((zeroAtInftyEvalCLM n η).continuous.comp
            (continuous_heisenbergHeatSemigroupZeroAtInfty n hn w)).continuousOn
        have hfη_deriv : ∀ u ∈ Ioo r (t / 2), HasDerivAt fη (fη' u) u := fun u hu ↦ by
          have hd := hasDerivAt_heisenbergHeatSemigroup hn (hr_pos.trans hu.1) w η
          rwa [subLaplacian_heisenbergHeatSemigroup_comm hn hw_cd hΔw_eq
            (hr_pos.trans hu.1) η] at hd
        obtain ⟨u, hu, hu_eq⟩ := exists_hasDerivAt_eq_slope fη fη' hr_lt hfη_cont hfη_deriv
        have hslope_eq : (fη r - fη (t / 2)) / (r - t / 2) = fη' u := by
          rw [← neg_sub (fη (t / 2)) (fη r), ← neg_sub (t / 2) r, neg_div_neg_eq, ← hu_eq]
        have hpt : (slope (fun x : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn x w) (t / 2) r -
            heisenbergHeatSemigroupZeroAtInfty n hn (t / 2) Δw) η =
            fη' u - fη' (t / 2) := by
          simp only [sub_apply, slope_def_module, smul_apply, smul_eq_mul, inv_mul_eq_div]
          change (fη r - fη (t / 2)) / (r - t / 2) - fη' (t / 2) = fη' u - fη' (t / 2)
          rw [hslope_eq]
        rw [hpt]
        have hu_dist : dist u (t / 2) < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu.2)]
          have hr1 : |r - t / 2| < δ₁ :=
            (Real.dist_eq r (t / 2) ▸ hr_dist).trans_le (min_le_left _ _)
          linarith [hu.1, (abs_lt.mp hr1).1]
        have hns := hδ₁_ball hu_dist
        rw [dist_eq_norm] at hns
        exact (abs_zeroAtInfty_le_norm_hg
          (heisenbergHeatSemigroupZeroAtInfty n hn u Δw -
            heisenbergHeatSemigroupZeroAtInfty n hn (t / 2) Δw) η).trans hns.le
      · have hfη_cont : ContinuousOn fη (Icc (t / 2) r) :=
          ((zeroAtInftyEvalCLM n η).continuous.comp
            (continuous_heisenbergHeatSemigroupZeroAtInfty n hn w)).continuousOn
        have hfη_deriv : ∀ u ∈ Ioo (t / 2) r, HasDerivAt fη (fη' u) u := fun u hu ↦ by
          have hd := hasDerivAt_heisenbergHeatSemigroup hn (ht2.trans hu.1) w η
          rwa [subLaplacian_heisenbergHeatSemigroup_comm hn hw_cd hΔw_eq (ht2.trans hu.1) η] at hd
        obtain ⟨u, hu, hu_eq⟩ := exists_hasDerivAt_eq_slope fη fη' hr_gt hfη_cont hfη_deriv
        have hpt : (slope (fun x : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn x w) (t / 2) r -
            heisenbergHeatSemigroupZeroAtInfty n hn (t / 2) Δw) η =
            fη' u - fη' (t / 2) := by
          simp only [sub_apply, slope_def_module, smul_apply, smul_eq_mul, inv_mul_eq_div]
          change (fη r - fη (t / 2)) / (r - t / 2) - fη' (t / 2) = fη' u - fη' (t / 2)
          rw [hu_eq]
        rw [hpt]
        have hu_dist : dist u (t / 2) < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
          have hr1 : |r - t / 2| < δ₁ :=
            (Real.dist_eq r (t / 2) ▸ hr_dist).trans_le (min_le_left _ _)
          linarith [hu.2, (abs_lt.mp hr1).2]
        have hns := hδ₁_ball hu_dist
        rw [dist_eq_norm] at hns
        exact (abs_zeroAtInfty_le_norm_hg
          (heisenbergHeatSemigroupZeroAtInfty n hn u Δw -
            heisenbergHeatSemigroupZeroAtInfty n hn (t / 2) Δw) η).trans hns.le
    rw [dist_eq_norm]; exact hlt_norm.trans_lt (half_lt_self hε)
  have hderiv_w' : HasDerivAt (fun r : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn r w)
      (heisenbergHeatSemigroupZeroAtInfty n hn (t / 2) Δw) (t - t / 2) := by
    rwa [show t - t / 2 = t / 2 by ring]
  have hderiv_comp : HasDerivAt (fun s : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (s - t / 2) w)
      (subLaplacianZeroAtInfty hn ht v) t := by
    rw [hsub_eq]
    exact hderiv_w'.comp_sub_const t (t / 2)
  refine hderiv_comp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with s hs
  have hs_sub : 0 ≤ s - t / 2 := sub_nonneg.mpr hs.le
  rw [heisenbergHeatSemigroupZeroAtInfty_add hn hs_sub ht2.le, sub_add_cancel]

private theorem eq_const_of_hasDerivWithinAt_Ici_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (hf_cont : ContinuousOn f (Icc 0 t))
    (hf_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt f 0 (Ici s) s) : f t = f 0 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rfl
  · suffices h : ∀ ε > 0, ‖f t - f 0‖ ≤ ε * t by
      refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
      rw [dist_eq_norm]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      simpa using h (δ / t) (div_pos hδ ht_pos) |>.trans_eq (div_mul_cancel₀ δ ht_pos.ne')
    intro ε hε
    let S : Set ℝ := {s ∈ Icc 0 t | ‖f s - f 0‖ ≤ ε * s}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht_pos.le⟩, by simp⟩
    have hS_closed : IsClosed S := by
      have hsub : S = {s ∈ Icc 0 t | (fun r ↦ ‖f r - f 0‖ - ε * r) s ≤ 0} := by
        ext s; simp [S]
      rw [hsub]
      have hc : ContinuousOn (fun r ↦ ‖f r - f 0‖ - ε * r) (Icc 0 t) :=
        ((hf_cont.sub continuousOn_const).norm).sub (continuousOn_const.mul continuousOn_id)
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    let s₀ : ℝ := sSup S
    have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
    have hs₀_eq : s₀ = t := by
      by_contra hne
      have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 hne
      have hd := (hasDerivWithinAt_iff_tendsto_slope.mp (hf_deriv s₀ ⟨hs₀_mem.1.1, hs₀_lt⟩))
      rw [show Ici s₀ \ {s₀} = Ioi s₀ by ext; simp] at hd
      obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd ε hε
      let s₁ : ℝ := min t (s₀ + δ / 2)
      have hs₀s₁ : s₀ < s₁ := lt_min hs₀_lt (by linarith)
      have hs₁t : s₁ ≤ t := min_le_left _ _
      have hs₁_dist : dist s₁ s₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₀s₁)]
        linarith [min_le_right t (s₀ + δ / 2)]
      have hslope := hδ_bd hs₀s₁ hs₁_dist
      rw [dist_zero_right, slope_def_module, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (sub_pos.mpr hs₀s₁).le)] at hslope
      have hstep : ‖f s₁ - f s₀‖ ≤ ε * (s₁ - s₀) := by
        have h1 := mul_le_mul_of_nonneg_left hslope.le (sub_pos.mpr hs₀s₁).le
        rw [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hs₀s₁).ne', one_mul, mul_comm] at h1
        exact h1
      have hs₁S : s₁ ∈ S := ⟨⟨hs₀_mem.1.1.trans hs₀s₁.le, hs₁t⟩, by
        calc ‖f s₁ - f 0‖ = ‖(f s₁ - f s₀) + (f s₀ - f 0)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖f s₁ - f s₀‖ + ‖f s₀ - f 0‖ := norm_add_le _ _
          _ ≤ ε * (s₁ - s₀) + ε * s₀ := add_le_add hstep hs₀_mem.2
          _ = ε * s₁ := by ring⟩
      linarith [le_csSup hS_bdd hs₁S]
    simpa [hs₀_eq] using hs₀_mem.2

/-- **Uniqueness of the $C_0(\mathbf{H}_n)$ semigroup generated by $\Delta_{\mathbf{H}}$**
(`FK22072025.tex`, Proposition 2.2): any strongly continuous semigroup $(T(t))_{t \ge 0}$ of bounded
linear operators on $C_0(\mathbf{H}_n)$ whose right-hand infinitesimal generator extends
$\Delta_{\mathbf{H}}$ on $C^2(\mathbf{H}_n) \cap
\{v : \Delta_{\mathbf{H}} v \in C_0(\mathbf{H}_n)\}$
coincides with $S_{\mathbf{H}}(t)$ for all $t \ge 0$. -/
theorem heisenbergHeatSemigroupZeroAtInfty_unique {n : ℕ} (hn : 1 ≤ n)
    (T : ℝ → (C₀(HeisenbergGroupN n, ℝ) →L[ℝ] C₀(HeisenbergGroupN n, ℝ)))
    (hT0 : ∀ v, T 0 v = v)
    (hT_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ v, T s (T t v) = T (s + t) v)
    (hT_cont : ∀ v, ContinuousOn (fun t : ℝ ↦ T t v) (Ici 0))
    (hT_gen : ∀ (w Δw : C₀(HeisenbergGroupN n, ℝ)),
      ContDiff ℝ 2 (w ∘ equivProd.symm) → (∀ η : HeisenbergGroupN n, Δw η = subLaplacian w η) →
      HasDerivWithinAt (fun t : ℝ ↦ T t w) Δw (Ici 0) 0)
    {t : ℝ} (ht : 0 ≤ t) (v : C₀(HeisenbergGroupN n, ℝ)) :
    T t v = heisenbergHeatSemigroupZeroAtInfty n hn t v := by
  have hT_dom : ∀ {w Δw : C₀(HeisenbergGroupN n, ℝ)},
      ContDiff ℝ 2 (w ∘ equivProd.symm) → (∀ η, Δw η = subLaplacian w η) →
      T t w = heisenbergHeatSemigroupZeroAtInfty n hn t w := by
    intro w Δw hw hΔw
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [hT0, heisenbergHeatSemigroupZeroAtInfty_zero]
    · obtain ⟨M, hM⟩ := banach_steinhaus (ι := Icc (0 : ℝ) t)
        (g := fun r : Icc (0 : ℝ) t ↦ T r.1) fun z ↦ by
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
            ((hT_cont z).mono Icc_subset_Ici_self)
          exact ⟨C, fun r ↦ hC r.1 r.2⟩
      have hM_nn : 0 ≤ M := (norm_nonneg (T 0)).trans (hM ⟨0, ⟨le_rfl, ht_pos.le⟩⟩)
      let φ : ℝ → C₀(HeisenbergGroupN n, ℝ) :=
        fun s ↦ T (t - s) (heisenbergHeatSemigroupZeroAtInfty n hn s w)
      have hφ_cont : ContinuousOn φ (Icc 0 t) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_iff_continuousAt.mpr fun ⟨s₀, hs₀⟩ ↦ ?_
        rw [Metric.continuousAt_iff]; intro ε hε
        have hS_cont : ContinuousAt (fun s ↦ heisenbergHeatSemigroupZeroAtInfty n hn s w) s₀ :=
          (continuous_heisenbergHeatSemigroupZeroAtInfty n hn w).continuousAt
        have hT_c : ContinuousWithinAt (fun r ↦ T r (heisenbergHeatSemigroupZeroAtInfty n hn s₀ w))
            (Ici 0) (t - s₀) := hT_cont _ (t - s₀) (sub_nonneg.mpr hs₀.2)
        obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.continuousAt_iff.mp hS_cont (ε / (2 * (M + 1)))
          (div_pos hε (by positivity))
        obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousWithinAt_iff.mp hT_c (ε / 2) (half_pos hε)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨s, hs⟩ hdist ↦ ?_⟩
        have hds' : dist s s₀ < min δ₁ δ₂ := hdist
        have hds : dist s s₀ < δ₁ := hds'.trans_le (min_le_left _ _)
        have hdt : dist (t - s) (t - s₀) < δ₂ := by
          rw [Real.dist_eq, show (t - s) - (t - s₀) = -(s - s₀) by ring, abs_neg]
          exact (Real.dist_eq s s₀ ▸ hds').trans_le (min_le_right _ _)
        have hterm1 : ‖T (t - s) (heisenbergHeatSemigroupZeroAtInfty n hn s w -
            heisenbergHeatSemigroupZeroAtInfty n hn s₀ w)‖ < ε / 2 := by
          calc ‖T (t - s) (heisenbergHeatSemigroupZeroAtInfty n hn s w -
                  heisenbergHeatSemigroupZeroAtInfty n hn s₀ w)‖
              ≤ ‖T (t - s)‖ * ‖heisenbergHeatSemigroupZeroAtInfty n hn s w -
                  heisenbergHeatSemigroupZeroAtInfty n hn s₀ w‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M * ‖heisenbergHeatSemigroupZeroAtInfty n hn s w -
                  heisenbergHeatSemigroupZeroAtInfty n hn s₀ w‖ :=
                mul_le_mul_of_nonneg_right (hM ⟨t - s, sub_nonneg.mpr hs.2, by linarith [hs.1]⟩)
                  (norm_nonneg _)
            _ < (M + 1) * (ε / (2 * (M + 1))) := by
                have h1 := hδ₁_bd hds; rw [dist_eq_norm] at h1
                nlinarith [norm_nonneg (heisenbergHeatSemigroupZeroAtInfty n hn s w -
                  heisenbergHeatSemigroupZeroAtInfty n hn s₀ w)]
            _ = ε / 2 := by field_simp [(by positivity : M + 1 ≠ 0)]
        have hterm2 : ‖T (t - s) (heisenbergHeatSemigroupZeroAtInfty n hn s₀ w) -
            T (t - s₀) (heisenbergHeatSemigroupZeroAtInfty n hn s₀ w)‖ < ε / 2 := by
          simpa [dist_eq_norm] using hδ₂_bd (sub_nonneg.mpr hs.2) hdt
        have hadd : φ s - φ s₀ = T (t - s) (heisenbergHeatSemigroupZeroAtInfty n hn s w -
            heisenbergHeatSemigroupZeroAtInfty n hn s₀ w) +
            (T (t - s) (heisenbergHeatSemigroupZeroAtInfty n hn s₀ w) -
              T (t - s₀) (heisenbergHeatSemigroupZeroAtInfty n hn s₀ w)) := by
          dsimp only [φ]; rw [map_sub]; abel
        change dist (φ s) (φ s₀) < ε; rw [dist_eq_norm, hadd]
        exact (norm_add_le _ _).trans_lt ((add_lt_add hterm1 hterm2).trans_eq (add_halves ε))
      have hφ_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt φ 0 (Ici s) s := by
        intro s hs
        rw [hasDerivWithinAt_iff_tendsto_slope, show Ici s \ {s} = Ioi s by ext; simp,
          Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        let ws := heisenbergHeatSemigroupZeroAtInfty n hn s w
        let Δws := heisenbergHeatSemigroupZeroAtInfty n hn s Δw
        have hws_cd : ContDiff ℝ 2 (ws ∘ equivProd.symm) := by
          rcases hs.1.eq_or_lt with rfl | hs_pos
          · simpa [ws, heisenbergHeatSemigroupZeroAtInfty_zero] using hw
          · have heq' : (ws : HeisenbergGroupN n → ℝ) = heisenbergHeatSemigroup n s w :=
              funext fun ζ ↦ heisenbergHeatSemigroupZeroAtInfty_apply n hn s w ζ
            rw [heq']; exact (contDiff_heisenbergHeatSemigroup_space hn hs_pos w 1).1
        have hΔws_eq : ∀ η, Δws η = subLaplacian ws η := fun η ↦ by
          rcases hs.1.eq_or_lt with rfl | hs_pos
          · simpa [ws, Δws, heisenbergHeatSemigroupZeroAtInfty_zero] using hΔw η
          · exact (subLaplacian_heisenbergHeatSemigroup_comm hn hw hΔw hs_pos η).symm
        have hderiv_S : HasDerivWithinAt
            (fun r ↦ heisenbergHeatSemigroupZeroAtInfty n hn (s + r) w) Δws (Ici 0) 0 := by
          rcases hs.1.eq_or_lt with rfl | hs_pos
          · simpa [Δws, heisenbergHeatSemigroupZeroAtInfty_zero] using
              hasDerivWithinAt_heisenbergHeatSemigroupZeroAtInfty_zero hn hw hΔw
          · have hd : HasDerivWithinAt (fun x : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn x w)
                (subLaplacianZeroAtInfty hn hs_pos w) (Ici s) s :=
              (hasDerivAt_heisenbergHeatSemigroupZeroAtInfty hn hs_pos w).hasDerivWithinAt
            have hd' : HasDerivWithinAt (fun x : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn x w)
                (subLaplacianZeroAtInfty hn hs_pos w) (Ici s) (s + 0) := by
              rwa [add_zero]
            have hs_add : HasDerivWithinAt (fun r : ℝ ↦ s + r) 1 (Ici 0) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).hasDerivWithinAt
            have hs_maps : MapsTo (fun r : ℝ ↦ s + r) (Ici 0) (Ici s) := fun r hr ↦ by
              change s ≤ s + r; linarith [show (0 : ℝ) ≤ r from hr]
            have hcomp := hd'.scomp (0 : ℝ) hs_add hs_maps
            have hder_eq : subLaplacianZeroAtInfty hn hs_pos w = Δws := by
              ext η; exact subLaplacian_heisenbergHeatSemigroup_comm hn hw hΔw hs_pos η
            rw [← hder_eq]; rw [one_smul] at hcomp; exact hcomp
        have hderiv_T : HasDerivWithinAt (fun r ↦ T r ws) Δws (Ici 0) 0 :=
          hT_gen ws Δws hws_cd hΔws_eq
        have hdiff_sub : Tendsto (fun r : ℝ ↦
            r⁻¹ • ((heisenbergHeatSemigroupZeroAtInfty n hn (s + r) w - ws) - (T r ws - ws)))
            (𝓝[>] 0) (𝓝 0) := by
          have hS1 := hasDerivWithinAt_iff_tendsto_slope.mp hderiv_S
          have hT1 := hasDerivWithinAt_iff_tendsto_slope.mp hderiv_T
          rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext; simp] at hS1 hT1
          simpa [slope_def_module, smul_sub, ws, heisenbergHeatSemigroupZeroAtInfty_zero, hT0,
            sub_self] using hS1.sub hT1
        obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hdiff_sub
          (ε / (M + 1)) (div_pos hε (by positivity))
        refine ⟨min δ (t - s), lt_min hδ (sub_pos.mpr hs.2), fun {u} hu_gt hu_dist ↦ ?_⟩
        let r : ℝ := u - s
        have hr_pos : 0 < r := sub_pos.mpr hu_gt
        have hr_lt_δ : r < δ := by
          have h1 : |u - s| < δ := (Real.dist_eq u s ▸ hu_dist).trans_le (min_le_left _ _)
          rwa [abs_of_pos hr_pos] at h1
        have hur_le_t : u ≤ t := by
          have h1 : |u - s| < t - s := (Real.dist_eq u s ▸ hu_dist).trans_le (min_le_right _ _)
          linarith [(abs_lt.mp h1).2]
        have htsr_mem : t - u ∈ Icc 0 t := ⟨sub_nonneg.mpr hur_le_t, by linarith [hs.1, hr_pos]⟩
        have hφ_eq : slope φ s u =
            T (t - u) (r⁻¹ • ((heisenbergHeatSemigroupZeroAtInfty n hn (s + r) w - ws) -
              (T r ws - ws))) := by
          rw [slope_def_module, show u - s = r from rfl, ContinuousLinearMap.map_smul]
          congr 1
          dsimp only [φ, ws]
          have hsr : s + r = u := by dsimp [r]; ring
          have hts_add : (t - u) + r = t - s := by dsimp [r]; ring
          rw [hsr, ← hts_add, ← hT_add (sub_nonneg.mpr hur_le_t) hr_pos.le, ← map_sub]
          congr 1; abel
        rw [dist_zero_right, hφ_eq]
        have hbd_r := hδ_bd hr_pos (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_δ)
        rw [dist_zero_right] at hbd_r
        calc ‖T (t - u) (r⁻¹ • ((heisenbergHeatSemigroupZeroAtInfty n hn (s + r) w - ws) -
                (T r ws - ws)))‖
            ≤ ‖T (t - u)‖ * ‖r⁻¹ • _‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * ‖r⁻¹ • _‖ := mul_le_mul_of_nonneg_right (hM ⟨t - u, htsr_mem⟩) (norm_nonneg _)
          _ < (M + 1) * (ε / (M + 1)) := by
              nlinarith [norm_nonneg
                (r⁻¹ • ((heisenbergHeatSemigroupZeroAtInfty n hn (s + r) w - ws) - (T r ws - ws)))]
          _ = ε := by field_simp [(by positivity : M + 1 ≠ 0)]
      have hconst := eq_const_of_hasDerivWithinAt_Ici_zero ht_pos.le hφ_cont hφ_deriv
      simpa [φ, sub_self, sub_zero, hT0, heisenbergHeatSemigroupZeroAtInfty_zero] using hconst.symm
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [hT0, heisenbergHeatSemigroupZeroAtInfty_zero]
  · have hδ_eq : ∀ δ : ℝ, 0 < δ →
        T t (heisenbergHeatSemigroupZeroAtInfty n hn δ v) =
          heisenbergHeatSemigroupZeroAtInfty n hn (t + δ) v := fun δ hδ ↦ by
      have hw_cd : ContDiff ℝ 2 ((heisenbergHeatSemigroupZeroAtInfty n hn δ v :
          HeisenbergGroupN n → ℝ) ∘ equivProd.symm) := by
        have heq' : (heisenbergHeatSemigroupZeroAtInfty n hn δ v : HeisenbergGroupN n → ℝ) =
            heisenbergHeatSemigroup n δ v :=
          funext fun ζ ↦ heisenbergHeatSemigroupZeroAtInfty_apply n hn δ v ζ
        rw [heq']; exact (contDiff_heisenbergHeatSemigroup_space hn hδ v 1).1
      have hsub_eq := hT_dom hw_cd (w := heisenbergHeatSemigroupZeroAtInfty n hn δ v)
        (Δw := subLaplacianZeroAtInfty hn hδ v) (fun _ ↦ rfl)
      rwa [heisenbergHeatSemigroupZeroAtInfty_add hn ht_pos.le hδ.le] at hsub_eq
    have hL : Tendsto (fun δ : ℝ ↦ T t (heisenbergHeatSemigroupZeroAtInfty n hn δ v))
        (𝓝[>] 0) (𝓝 (T t v)) :=
      ((T t).continuous.continuousAt.tendsto.comp
        ((continuous_heisenbergHeatSemigroupZeroAtInfty n hn v).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)).trans (by simp)
    have hR : Tendsto (fun δ : ℝ ↦ heisenbergHeatSemigroupZeroAtInfty n hn (t + δ) v)
        (𝓝[>] 0) (𝓝 (heisenbergHeatSemigroupZeroAtInfty n hn t v)) :=
      ((continuous_heisenbergHeatSemigroupZeroAtInfty n hn v).continuousAt.tendsto.comp
        ((continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds)).trans
        (by simp)
    exact tendsto_nhds_unique hL
      (hR.congr' (eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ (hδ_eq δ hδ).symm))

end HeatGenerator

end Papers.arxiv_2507_16411
