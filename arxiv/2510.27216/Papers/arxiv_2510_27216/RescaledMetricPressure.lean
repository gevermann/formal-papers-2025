module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Zhao, Xiao Wen, "Topological and
   Metric Pressure for Singular Flows", arXiv:2510.27216, https://arxiv.org/abs/2510.27216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2510_27216.RescaledDefs
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import PaperLib.Dynamics.Ergodic.FlowErgodicTime
import PaperLib.Dynamics.Flow.CompactManifoldFlow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2510_27216.BoundedVariation
import Papers.arxiv_2510_27216.FixedPointFreeBV
import Papers.arxiv_2510_27216.KatokLower
import Papers.arxiv_2510_27216.KatokUpper

/-!
# Rescaled Metric Pressure Equivalence and Katok Formula (Section 3, Lemma 4.4, Theorems 1.1–1.2)

This module formalizes Section 3 and completes Section 4 of Meijie Zhao and Xiao Wen,
*Topological and Metric Pressure for Singular Flows* (`arXiv:2510.27216`), establishing:

1. **Lemma 3.1** (`lemma_3_1_ball_inclusion`): mutual time-shrunk inclusions between Type-2 and
   Type-3 rescaled Bowen balls $B_2^*$ and $B_3^*$.
2. **Lemma 3.2** (`lemma_3_2_metric_pressure_2_eq_3`): equality of upper and lower rescaled metric
   pressures defined via $B_2^*$ and $B_3^*$.
3. **Lemma 3.3** (`lemma_3_3_rescaled_covering`): exponential $3^{\lfloor t / \tau \rfloor}$
   covering of a $B_2^*$ ball by $B_1^*$ balls centered at regular points in the $B_2^*$ ball.
4. **Lemma 3.4** (`lemma_3_4_metric_pressure_1_eq_2`): equality of upper and lower rescaled metric
   pressures defined via $B_1^*$ and $B_2^*$.
5. **Theorem 1.1** (`theorem_1_1_rescaled_metric_pressure_eq`,
   `theorem_1_1_rescaled_metric_pressure_tendsto`): coincidence of all three rescaled metric
   pressures $N_1^\mu, N_2^\mu, N_3^\mu$ for both $\limsup$ and $\liminf$, including explicit
   $\varepsilon \to 0^+$ limit convergence.
6. **Full Lemma 4.4** (`lemma_4_4_rescaled_upper_bound`): upper Katok pressure bound for all three
   ball families $i = 1, 2, 3$.
7. **Theorem 1.2** (`theorem_1_2_katok_formula`, `theorem_1_2_katok_tendsto`,
   `theorem_1_2_rescaledMetricPressure_eq`): Katok's formula for rescaled metric pressure of
   ergodic invariant measures with $\mu(\mathrm{Sing}(X)) = 0$ and $\log \|X\| \in L^1(\mu)$ for
   all three ball families $i = 1, 2, 3$, together with $P_\mu^*(X, f) = h_\mu(\phi_1) + \int f
   \,\mathrm{d}\mu$.

## Main declarations

- `Papers.arxiv_2510_27216.limsup_mul_comp_atTop`,
  `Papers.arxiv_2510_27216.liminf_mul_comp_atTop`,
  `Papers.arxiv_2510_27216.iSup_Ioi_eq_iSup_Ioc_of_antitone`,
  `Papers.arxiv_2510_27216.ereal_le_of_forall_Ioo_linear`
- `Papers.arxiv_2510_27216.lemma_3_1_ball_inclusion`
- `Papers.arxiv_2510_27216.lemma_3_2_metric_pressure_2_eq_3`
- `Papers.arxiv_2510_27216.lemma_3_3_rescaled_covering`
- `Papers.arxiv_2510_27216.lemma_3_4_metric_pressure_1_eq_2`
- `Papers.arxiv_2510_27216.theorem_1_1_rescaled_metric_pressure_eq`,
  `Papers.arxiv_2510_27216.theorem_1_1_rescaled_metric_pressure_tendsto`
- `Papers.arxiv_2510_27216.lemma_4_4_rescaled_upper_bound`
- `Papers.arxiv_2510_27216.infinite_of_measure_singSet_eq_zero`,
  `Papers.arxiv_2510_27216.theorem_1_2_katok_formula`,
  `Papers.arxiv_2510_27216.theorem_1_2_katok_tendsto`,
  `Papers.arxiv_2510_27216.theorem_1_2_rescaledMetricPressure_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27216`):
- Section 1 (lines 164–187): Theorem 1.1 (`mainthm1`), Theorem 1.2 (`mainthm2`), and definition
  of $P_\mu^*(X, f)$.
- Section 3 (lines 551–798): Lemma 3.1 (`lemma3.1`), Lemma 3.2 (`lemma3.2`), Lemma 3.3
  (`lemma3.3`), Lemma 3.4 (`lemma3.4`), and proof of Theorem 1.1.
- Section 4 (lines 902–925, 1261–1271): Full Lemma 4.4 (`lemma4.4`) and completion of the proof
  of Theorem 1.2.

## Formalization Notes

None in Section 3 or Theorems 1.1–1.2. In Lemma 3.3 (`main.tex` line 657), the integer sequence
codomain is printed as $\mathbb{Z}^+$ while step increments lie in $\{-1, 0, 1\}$ with $S(0) = 0$;
the formalization uses integer-valued sequences `Fin (n + 1) → ℤ`, matching the proof and the
exact $3^n$ cardinality bound.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2510_27216

/-! ### `EReal` Filter, Scaling, and Antitone Supremum Utilities -/

section ERealAndFilterHelpers

/-- Scaling by a positive real `c > 0` fixes the filter `atTop` on `ℝ`. -/
private lemma map_mul_atTop_eq {c : ℝ} (hc : 0 < c) :
    Filter.map (fun t : ℝ ↦ c * t) atTop = atTop := by
  refine le_antisymm ?_ fun s hs ↦ ?_
  · rw [Filter.map_le_iff_le_comap]
    exact (tendsto_id.const_mul_atTop hc).le_comap
  · rw [Filter.mem_map] at hs
    rw [Filter.mem_atTop_sets] at hs ⊢
    rcases hs with ⟨b, hb⟩
    refine ⟨c * b, fun y hy ↦ ?_⟩
    have hmem := hb (y / c) ((le_div_iff₀ hc).2 (by linarith))
    rwa [Set.mem_preimage, mul_div_cancel₀ y hc.ne'] at hmem

/-- Scaling the argument of a function on `ℝ` by `c > 0` preserves `limsup` at `atTop`. -/
theorem limsup_mul_comp_atTop {u : ℝ → EReal} {c : ℝ} (hc : 0 < c) :
    limsup (fun t : ℝ ↦ u (c * t)) atTop = limsup u atTop := by
  conv_rhs => rw [← map_mul_atTop_eq hc]
  rw [Filter.limsup_eq, Filter.limsup_eq]
  simp only [Filter.eventually_map]

/-- Scaling the argument of a function on `ℝ` by `c > 0` preserves `liminf` at `atTop`. -/
theorem liminf_mul_comp_atTop {u : ℝ → EReal} {c : ℝ} (hc : 0 < c) :
    liminf (fun t : ℝ ↦ u (c * t)) atTop = liminf u atTop := by
  conv_rhs => rw [← map_mul_atTop_eq hc]
  rw [Filter.liminf_eq, Filter.liminf_eq]
  simp only [Filter.eventually_map]

/-- For a function `g : ℝ → EReal` antitone on `(0, ∞)` and any `ε₀ > 0`, the supremum over
`(0, ∞)` coincides with the supremum over `(0, ε₀]`. -/
theorem iSup_Ioi_eq_iSup_Ioc_of_antitone {g : ℝ → EReal} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hanti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → g b ≤ g a) :
    (⨆ ε ∈ Ioi (0 : ℝ), g ε) = (⨆ ε ∈ Ioc (0 : ℝ) ε₀, g ε) := by
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) (iSup₂_le fun ε hε ↦ le_biSup g hε.1)
  rcases le_total ε ε₀ with hle | hge
  · exact le_biSup g (show ε ∈ Ioc (0 : ℝ) ε₀ from ⟨hε, hle⟩)
  · exact (hanti hε₀ hge).trans (le_biSup g (show ε₀ ∈ Ioc (0 : ℝ) ε₀ from ⟨hε₀, le_rfl⟩))

/-- If `(-λ * C) + (1 - λ) * A ≤ B` in `EReal` for every `λ ∈ (0, 1)` (with `C ≥ 0`), then
`A ≤ B`. -/
theorem ereal_le_of_forall_Ioo_linear {C : ℝ} (hC : 0 ≤ C) {A B : EReal}
    (h : ∀ lam ∈ Ioo (0 : ℝ) 1,
      ((-lam * C : ℝ) : EReal) + ((1 - lam : ℝ) : EReal) * A ≤ B) :
    A ≤ B := by
  induction A using EReal.rec with
  | bot => exact bot_le
  | top =>
    have h1 := h (1 / 2) ⟨by norm_num, by norm_num⟩
    have hpos : (0 : EReal) < ((1 - (1 / 2 : ℝ) : ℝ) : EReal) := by
      exact_mod_cast (show (0 : ℝ) < 1 - 1 / 2 by norm_num)
    rwa [EReal.mul_top_of_pos hpos, EReal.coe_add_top] at h1
  | coe a =>
    induction B using EReal.rec with
    | bot =>
      have h1 := h (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [← EReal.coe_mul, ← EReal.coe_add] at h1
      exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
    | top => exact le_top
    | coe b =>
      refine EReal.coe_le_coe_iff.2 ?_
      by_contra hlt
      push Not at hlt
      have hden : 0 < C + |a| + 1 := by positivity
      set lam : ℝ := min (1 / 2) ((a - b) / (2 * (C + |a| + 1)))
      have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos (sub_pos.2 hlt) (by positivity))
      have h1 := h lam ⟨hlam_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
      rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      have hprod : lam * (C + |a| + 1) ≤ (a - b) / 2 := by
        have hmul := mul_le_mul_of_nonneg_right (min_le_right _ _ : lam ≤ _) hden.le
        have hcancel : (a - b) / (2 * (C + |a| + 1)) * (C + |a| + 1) = (a - b) / 2 := by
          field_simp [hden.ne']
        linarith
      have hle_abs : lam * (C + a) ≤ lam * (C + |a| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self a]) hlam_pos.le
      linarith

/-- Positive scalar multiplication plus a real constant distributes over `iSup` in `EReal`. -/
private lemma ereal_add_mul_le_of_forall_iSup {ι : Type*} {p : ι → Prop} {f : ι → EReal}
    {c : ℝ} (hc : 0 < c) {d : ℝ} {B : EReal}
    (h : ∀ i, p i → (d : EReal) + (c : EReal) * f i ≤ B) :
    (d : EReal) + (c : EReal) * (⨆ i, ⨆ (_ : p i), f i) ≤ B := by
  have hinv_pos : 0 < c⁻¹ := inv_pos.2 hc
  have hmul_mono : ∀ {u v : EReal} {k : ℝ}, 0 < k → u ≤ v → (k : EReal) * u ≤ (k : EReal) * v := by
    intro u v k hk huv
    have hk' : (0 : EReal) < (k : EReal) := by exact_mod_cast hk
    induction u using EReal.rec with
    | bot => rw [EReal.mul_bot_of_pos hk']; exact bot_le
    | top => rw [top_le_iff.1 huv]
    | coe a =>
      induction v using EReal.rec with
      | bot => exact absurd huv (not_le_of_gt (EReal.bot_lt_coe a))
      | top => rw [EReal.mul_top_of_pos hk']; exact le_top
      | coe b =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 huv) hk.le
  have hmul_cancel : ∀ {k : ℝ} (hk : 0 < k) (z : EReal),
      ((k⁻¹ : ℝ) : EReal) * ((k : EReal) * z) = z := by
    intro k hk z
    have hk1 : (0 : EReal) < (k : EReal) := by exact_mod_cast hk
    have hk2 : (0 : EReal) < ((k⁻¹ : ℝ) : EReal) := by exact_mod_cast inv_pos.2 hk
    induction z using EReal.rec with
    | bot => rw [EReal.mul_bot_of_pos hk1, EReal.mul_bot_of_pos hk2]
    | top => rw [EReal.mul_top_of_pos hk1, EReal.mul_top_of_pos hk2]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have hadd_cancel : ∀ (x : ℝ) (z : EReal), (x : EReal) + z + ((-x : ℝ) : EReal) = z := by
    intro x z
    induction z using EReal.rec with
    | bot => simp
    | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  have hsup : (⨆ i, ⨆ (_ : p i), f i) ≤ ((c⁻¹ : ℝ) : EReal) * (B + ((-d : ℝ) : EReal)) := by
    refine iSup₂_le fun i hi ↦ ?_
    have h1 := add_le_add (h i hi) (le_refl ((-d : ℝ) : EReal))
    rw [hadd_cancel] at h1
    simpa only [hmul_cancel hc] using hmul_mono hinv_pos h1
  have hmul : (c : EReal) * (⨆ i, ⨆ (_ : p i), f i) ≤ B + ((-d : ℝ) : EReal) := by
    have h1 := hmul_mono hc hsup
    have hc_eq : (c : EReal) = ((c⁻¹⁻¹ : ℝ) : EReal) := by rw [inv_inv]
    rw [hc_eq] at h1
    rw [hmul_cancel hinv_pos] at h1
    rwa [← hc_eq] at h1
  have hadd := add_le_add (le_refl (d : EReal)) hmul
  have hB : (d : EReal) + (B + ((-d : ℝ) : EReal)) = B := by
    rw [← add_assoc, add_comm (d : EReal) B, add_assoc]
    simpa only [add_comm B (d : EReal), ← add_assoc] using hadd_cancel d B
  rwa [hB] at hadd

end ERealAndFilterHelpers

/-! ### Section 3: Rescaled Metric Pressure (Lemmas 3.1–3.4 and Theorem 1.1) -/

section RescaledMetricPressure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
/-- Nonemptiness of the covering family for any ball family containing `B_1^*`. -/
private lemma rescaledCoverFamily_nonempty_of_ball1_subset [MeasurableSpace M] [BorelSpace M]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {B : M → ℝ → ℝ → Set M} {μ : Measure M} [IsProbabilityMeasure μ]
    (hμsing : μ (singSet X) = 0) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hsub : ∀ x, rescaledBall1 X (vectorFieldFlow I X hX) x t ε ⊆ B x t ε) :
    (rescaledCoverFamily X B μ δ t ε).Nonempty := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨F, hF⟩ := rescaledCoverFamily_ball1_nonempty hX hμsing hδ t hε
  rw [mem_rescaledCoverFamily_iff] at hF
  exact ⟨F, mem_rescaledCoverFamily_iff.2
    ⟨hF.1, hF.2.trans_le (measure_mono (iUnion₂_mono fun x _ ↦ hsub x))⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- Antitonicity of `upperPressureAt` and `lowerPressureAt` in `ε > 0` for any ball family `B`
that is monotone in `ε` and has nonempty covering families. -/
private lemma pressureAt_anti_eps_of_mono [MeasurableSpace M]
    {X : (x : M) → TangentSpace I x} (ϕ : Flow ℝ M) (B : M → ℝ → ℝ → Set M)
    {μ : Measure M} {δ : ℝ} (f : C(M, ℝ))
    (hne : ∀ t : ℝ, ∀ ε > 0, (rescaledCoverFamily X B μ δ t ε).Nonempty)
    (hmono : ∀ x t, ∀ ⦃a b : ℝ⦄, a ≤ b → B x t a ⊆ B x t b) :
    ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b →
      upperPressureAt (fun t ε ↦ rescaledMetricSumInf X ϕ B μ δ t ε f) b ≤
        upperPressureAt (fun t ε ↦ rescaledMetricSumInf X ϕ B μ δ t ε f) a ∧
      lowerPressureAt (fun t ε ↦ rescaledMetricSumInf X ϕ B μ δ t ε f) b ≤
        lowerPressureAt (fun t ε ↦ rescaledMetricSumInf X ϕ B μ δ t ε f) a := by
  intro a b ha hab
  have hev : ∀ᶠ t : ℝ in atTop,
      (((1 / t) * Real.log (rescaledMetricSumInf X ϕ B μ δ t b f) : ℝ) : EReal) ≤
        (((1 / t) * Real.log (rescaledMetricSumInf X ϕ B μ δ t a f) : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < rescaledMetricSumInf X ϕ B μ δ t b f :=
      (Real.exp_pos _).trans_le
        (exp_neg_norm_le_rescaledMetricSumInf ht.le (hne t b (ha.trans_le hab)) f)
    have hanti := rescaledMetricSumInf_le_of_ball_subset (ϕ := ϕ) f (hne t a ha)
      fun x _ ↦ hmono x t hab
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log hpos hanti) (by positivity)
  rw [upperPressureAt_def, upperPressureAt_def, lowerPressureAt_def, lowerPressureAt_def]
  exact ⟨Filter.limsup_le_limsup hev, Filter.liminf_le_liminf hev⟩

/-! ### Lemma 3.1: Mutual Inclusions Between `B_2^*` and `B_3^*` -/

/-- **Lemma 3.1** (`main.tex` lines 556–564): For any `lam > 0` and `b > 0`, there exists `ε₀ > 0`
such that for any `x ∈ M \ Sing(X)`, `ε ∈ (0, ε₀]`, and `t > b`:
`B_3^*(x, t, ε, X) ⊆ B_2^*(x, (1 - lam) t, ε, X)` and
`B_2^*(x, t, ε, X) ⊆ B_3^*(x, (1 - lam) t, ε, X)`. -/
theorem lemma_3_1_ball_inclusion
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {lam b : ℝ} (hlam : 0 < lam) (hb : 0 < b) :
    ∃ ε₀ > 0, ∀ x ∈ (singSet X)ᶜ, ∀ ε ∈ Ioc 0 ε₀, ∀ t > b,
      rescaledBall3 X (vectorFieldFlow I X hX) x t ε ⊆
        rescaledBall2 X (vectorFieldFlow I X hX) x ((1 - lam) * t) ε ∧
      rescaledBall2 X (vectorFieldFlow I X hX) x t ε ⊆
        rescaledBall3 X (vectorFieldFlow I X hX) x ((1 - lam) * t) ε := by
  set ϕ := vectorFieldFlow I X hX
  obtain ⟨ε₀, hε₀_pos, hctrl⟩ := lemma_2_3_control_of_reparametrization X hX hlam hb
  refine ⟨ε₀, hε₀_pos, fun x hx ε hε t ht ↦ ?_⟩
  have hbt : b ≤ t := ht.le
  have ht0 : 0 ≤ t := hb.le.trans hbt
  constructor
  · intro y hy
    obtain ⟨α, hα, hαd⟩ := mem_rescaledBall3_iff.1 hy
    have hαd_ε₀ : ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ (α s) y) ≤ ε₀ * ‖X (ϕ s x)‖ := fun s hs ↦
      (hαd s hs).le.trans (mul_le_mul_of_nonneg_right hε.2 (norm_nonneg _))
    have hαt_bound : |α t - t| ≤ lam * t :=
      (hctrl x hx y t hbt α hα (Or.inl hαd_ε₀)).1 t ⟨hbt, le_rfl⟩
    have hle_αt : (1 - lam) * t ≤ α t := by linarith [(abs_le.1 hαt_bound).1]
    obtain ⟨β, hβ, hβ_mem, -⟩ := hα.exists_inv ht0
    have hsub : Icc 0 ((1 - lam) * t) ⊆ Icc 0 (α t) := Icc_subset_Icc_right hle_αt
    rw [mem_rescaledBall2_iff]
    refine ⟨β, hβ.mono hsub, fun u hu ↦ ?_⟩
    obtain ⟨hβu_mem, hαβu⟩ := hβ_mem u (hsub hu)
    have h := hαd (β u) hβu_mem
    rwa [hαβu] at h
  · intro y hy
    obtain ⟨α, hα, hαd⟩ := mem_rescaledBall2_iff.1 hy
    have hαd_ε₀ : ∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) ≤ ε₀ * ‖X (ϕ (α s) x)‖ := fun s hs ↦
      (hαd s hs).le.trans (mul_le_mul_of_nonneg_right hε.2 (norm_nonneg _))
    have hαt_bound : |α t - t| ≤ lam * t :=
      (hctrl x hx y t hbt α hα (Or.inr hαd_ε₀)).1 t ⟨hbt, le_rfl⟩
    have hle_αt : (1 - lam) * t ≤ α t := by linarith [(abs_le.1 hαt_bound).1]
    obtain ⟨β, hβ, hβ_mem, -⟩ := hα.exists_inv ht0
    have hsub : Icc 0 ((1 - lam) * t) ⊆ Icc 0 (α t) := Icc_subset_Icc_right hle_αt
    rw [mem_rescaledBall3_iff]
    refine ⟨β, hβ.mono hsub, fun u hu ↦ ?_⟩
    obtain ⟨hβu_mem, hαβu⟩ := hβ_mem u (hsub hu)
    have h := hαd (β u) hβu_mem
    rwa [hαβu] at h

/-! ### Lemma 3.2: Equality of Metric Pressures for `B_2^*` and `B_3^*` -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- One-sided comparison of `upperPressureLim` and `lowerPressureLim` between two ball families
satisfying a `lemma_3_1`-type time-shrinking inclusion. -/
private lemma pressureLim_le_of_shrunk_ball_inclusion [MeasurableSpace M]
    {X : (x : M) → TangentSpace I x} (ϕ : Flow ℝ M)
    {B₁ B₂ : M → ℝ → ℝ → Set M} {μ : Measure M} {δ : ℝ} (f : C(M, ℝ))
    (hne₁ : ∀ t : ℝ, ∀ ε > 0, (rescaledCoverFamily X B₁ μ δ t ε).Nonempty)
    (hne₂ : ∀ t : ℝ, ∀ ε > 0, (rescaledCoverFamily X B₂ μ δ t ε).Nonempty)
    (hanti₂ : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b →
      upperPressureAt (fun t ε ↦ rescaledMetricSumInf X ϕ B₂ μ δ t ε f) b ≤
        upperPressureAt (fun t ε ↦ rescaledMetricSumInf X ϕ B₂ μ δ t ε f) a ∧
      lowerPressureAt (fun t ε ↦ rescaledMetricSumInf X ϕ B₂ μ δ t ε f) b ≤
        lowerPressureAt (fun t ε ↦ rescaledMetricSumInf X ϕ B₂ μ δ t ε f) a)
    (hinc : ∀ lam ∈ Ioo (0 : ℝ) 1, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t > (1 : ℝ),
      ∀ x ∈ (singSet X)ᶜ, B₁ x t ε ⊆ B₂ x ((1 - lam) * t) ε) :
    upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ B₂ μ δ t ε f) ≤
      upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ B₁ μ δ t ε f) ∧
    lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ B₂ μ δ t ε f) ≤
      lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ B₁ μ δ t ε f) := by
  have hstep : ∀ lam ∈ Ioo (0 : ℝ) 1,
      ((-lam * ‖f‖ : ℝ) : EReal) +
        ((1 - lam : ℝ) : EReal) *
          upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ B₂ μ δ t ε f) ≤
        upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ B₁ μ δ t ε f) ∧
      ((-lam * ‖f‖ : ℝ) : EReal) +
        ((1 - lam : ℝ) : EReal) *
          lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ B₂ μ δ t ε f) ≤
        lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ B₁ μ δ t ε f) := by
    intro lam hlam
    have hc_pos : 0 < 1 - lam := sub_pos.2 hlam.2
    obtain ⟨ε₀, hε₀_pos, hsub⟩ := hinc lam hlam
    have hpointwise : ∀ ε ∈ Ioc 0 ε₀,
        ((-lam * ‖f‖ : ℝ) : EReal) +
          ((1 - lam : ℝ) : EReal) *
            upperPressureAt (fun t ε' ↦ rescaledMetricSumInf X ϕ B₂ μ δ t ε' f) ε ≤
          upperPressureAt (fun t ε' ↦ rescaledMetricSumInf X ϕ B₁ μ δ t ε' f) ε ∧
        ((-lam * ‖f‖ : ℝ) : EReal) +
          ((1 - lam : ℝ) : EReal) *
            lowerPressureAt (fun t ε' ↦ rescaledMetricSumInf X ϕ B₂ μ δ t ε' f) ε ≤
          lowerPressureAt (fun t ε' ↦ rescaledMetricSumInf X ϕ B₁ μ δ t ε' f) ε := by
      intro ε hε
      have hN_ge : ∀ t > (1 : ℝ),
          Real.exp (-lam * ‖f‖ * t) *
              rescaledMetricSumInf X ϕ B₂ μ δ ((1 - lam) * t) ε f ≤
            rescaledMetricSumInf X ϕ B₁ μ δ t ε f := by
        intro t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [rescaledMetricSumInf_def (B := B₁)]
        refine le_csInf ((hne₁ t ε hε.1).image _) ?_
        rintro _ ⟨F, hF, rfl⟩
        have hF₂ : F ∈ rescaledCoverFamily X B₂ μ δ ((1 - lam) * t) ε := by
          rw [mem_rescaledCoverFamily_iff] at hF ⊢
          refine ⟨hF.1, hF.2.trans_le (measure_mono (iUnion₂_mono fun x hx ↦
            hsub ε hε t ht x (hF.1 hx)))⟩
        have hinf_le : rescaledMetricSumInf X ϕ B₂ μ δ ((1 - lam) * t) ε f ≤
            ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..((1 - lam) * t), f (ϕ s x)) := by
          rw [rescaledMetricSumInf_def]
          refine csInf_le ⟨0, ?_⟩ ⟨F, hF₂, rfl⟩
          rintro _ ⟨H, _, rfl⟩
          exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
        have hsum_le : Real.exp (-lam * ‖f‖ * t) *
            ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..((1 - lam) * t), f (ϕ s x)) ≤
            ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have hdiff := abs_integral_comp_flow_sub_le ϕ f x ((1 - lam) * t) t
          have habs : |t - (1 - lam) * t| = lam * t := by
            rw [show t - (1 - lam) * t = lam * t by ring, abs_of_pos (mul_pos hlam.1 ht0)]
          rw [habs] at hdiff
          linarith [(abs_le.1 hdiff).1]
        exact (mul_le_mul_of_nonneg_left hinf_le (Real.exp_pos _).le).trans hsum_le
      have hlog_ev : ∀ᶠ t : ℝ in atTop,
          ((-lam * ‖f‖ : ℝ) : EReal) +
            ((1 - lam : ℝ) : EReal) *
              (((1 / ((1 - lam) * t)) *
                Real.log (rescaledMetricSumInf X ϕ B₂ μ δ ((1 - lam) * t) ε f) : ℝ) : EReal) ≤
            (((1 / t) * Real.log (rescaledMetricSumInf X ϕ B₁ μ δ t ε f) : ℝ) : EReal) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hpos₂ : 0 < rescaledMetricSumInf X ϕ B₂ μ δ ((1 - lam) * t) ε f :=
          (Real.exp_pos _).trans_le
            (exp_neg_norm_le_rescaledMetricSumInf (mul_nonneg hc_pos.le ht0.le)
              (hne₂ ((1 - lam) * t) ε hε.1) f)
        have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hpos₂) (hN_ge t ht)
        rw [Real.log_mul (Real.exp_pos _).ne' hpos₂.ne', Real.log_exp] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 ht0.le)
        have halg : (1 / t) * (-lam * ‖f‖ * t +
              Real.log (rescaledMetricSumInf X ϕ B₂ μ δ ((1 - lam) * t) ε f)) =
            -lam * ‖f‖ + (1 - lam) * ((1 / ((1 - lam) * t)) *
              Real.log (rescaledMetricSumInf X ϕ B₂ μ δ ((1 - lam) * t) ε f)) := by
          field_simp [ht0.ne', hc_pos.ne']
        rw [halg] at h2
        rw [← EReal.coe_mul, ← EReal.coe_add]
        exact EReal.coe_le_coe_iff.2 h2
      have hadd : (fun t : ℝ ↦
            ((-lam * ‖f‖ : ℝ) : EReal) +
              ((1 - lam : ℝ) : EReal) *
                (((1 / ((1 - lam) * t)) *
                  Real.log (rescaledMetricSumInf X ϕ B₂ μ δ ((1 - lam) * t) ε f) : ℝ) : EReal)) =
          (fun t : ℝ ↦
            ((1 - lam : ℝ) : EReal) *
              (((1 / ((1 - lam) * t)) *
                Real.log (rescaledMetricSumInf X ϕ B₂ μ δ ((1 - lam) * t) ε f) : ℝ) : EReal) +
              ((-lam * ‖f‖ : ℝ) : EReal)) := funext fun _ ↦ add_comm _ _
      constructor
      · have hle := Filter.limsup_le_limsup hlog_ev
        rw [hadd, ereal_limsup_add_const, ereal_limsup_pos_mul _ hc_pos,
          limsup_mul_comp_atTop (u := fun s ↦
            (((1 / s) * Real.log (rescaledMetricSumInf X ϕ B₂ μ δ s ε f) : ℝ) : EReal)) hc_pos,
          add_comm] at hle
        rw [upperPressureAt_def, upperPressureAt_def]
        exact hle
      · have hle := Filter.liminf_le_liminf hlog_ev
        rw [hadd, ereal_liminf_add_const, ereal_liminf_pos_mul _ hc_pos,
          liminf_mul_comp_atTop (u := fun s ↦
            (((1 / s) * Real.log (rescaledMetricSumInf X ϕ B₂ μ δ s ε f) : ℝ) : EReal)) hc_pos,
          add_comm] at hle
        rw [lowerPressureAt_def, lowerPressureAt_def]
        exact hle
    constructor
    · rw [upperPressureLim_def,
        iSup_Ioi_eq_iSup_Ioc_of_antitone hε₀_pos (fun a b ha hab ↦ (hanti₂ ha hab).1)]
      refine ereal_add_mul_le_of_forall_iSup hc_pos fun ε hε ↦ (hpointwise ε hε).1.trans ?_
      rw [upperPressureLim_def]
      exact le_biSup (fun ε' ↦
        upperPressureAt (fun t ε'' ↦ rescaledMetricSumInf X ϕ B₁ μ δ t ε'' f) ε')
        (show ε ∈ Ioi (0 : ℝ) from hε.1)
    · rw [lowerPressureLim_def,
        iSup_Ioi_eq_iSup_Ioc_of_antitone hε₀_pos (fun a b ha hab ↦ (hanti₂ ha hab).2)]
      refine ereal_add_mul_le_of_forall_iSup hc_pos fun ε hε ↦ (hpointwise ε hε).2.trans ?_
      rw [lowerPressureLim_def]
      exact le_biSup (fun ε' ↦
        lowerPressureAt (fun t ε'' ↦ rescaledMetricSumInf X ϕ B₁ μ δ t ε'' f) ε')
        (show ε ∈ Ioi (0 : ℝ) from hε.1)
  exact ⟨ereal_le_of_forall_Ioo_linear (norm_nonneg f) fun lam hlam ↦ (hstep lam hlam).1,
    ereal_le_of_forall_Ioo_linear (norm_nonneg f) fun lam hlam ↦ (hstep lam hlam).2⟩

/-- **Lemma 3.2** (`main.tex` lines 568–627): For a `C¹` vector field `X` on a compact boundaryless
smooth Riemannian manifold `M`, a Borel probability measure `μ` with `μ (singSet X) = 0`,
`δ ∈ (0, 1)`, and `f : C(M, ℝ)`, the upper and lower rescaled metric pressures for `B_2^*` and
`B_3^*` coincide. -/
theorem lemma_3_2_metric_pressure_2_eq_3 [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμsing : μ (singSet X) = 0)
    (f : C(M, ℝ)) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    upperPressureLim (fun t ε ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
        (rescaledBall2 X (vectorFieldFlow I X hX)) μ δ t ε f) =
      upperPressureLim (fun t ε ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
        (rescaledBall3 X (vectorFieldFlow I X hX)) μ δ t ε f) ∧
    lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
        (rescaledBall2 X (vectorFieldFlow I X hX)) μ δ t ε f) =
      lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
        (rescaledBall3 X (vectorFieldFlow I X hX)) μ δ t ε f) := by
  set ϕ := vectorFieldFlow I X hX
  have hne2 : ∀ t : ℝ, ∀ ε > 0, (rescaledCoverFamily X (rescaledBall2 X ϕ) μ δ t ε).Nonempty :=
    fun t _ hε ↦ rescaledCoverFamily_nonempty_of_ball1_subset hX hμsing hδ.1 t hε
      (fun x ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t _)
  have hne3 : ∀ t : ℝ, ∀ ε > 0, (rescaledCoverFamily X (rescaledBall3 X ϕ) μ δ t ε).Nonempty :=
    fun t _ hε ↦ rescaledCoverFamily_nonempty_of_ball1_subset hX hμsing hδ.1 t hε
      (fun x ↦ rescaledBall1_subset_rescaledBall3 X ϕ x t _)
  have hanti2 := pressureAt_anti_eps_of_mono ϕ (rescaledBall2 X ϕ) f hne2
    fun x t _ _ h ↦ rescaledBall2_mono_eps X ϕ x t h
  have hanti3 := pressureAt_anti_eps_of_mono ϕ (rescaledBall3 X ϕ) f hne3
    fun x t _ _ h ↦ rescaledBall3_mono_eps X ϕ x t h
  have h23 := pressureLim_le_of_shrunk_ball_inclusion ϕ f hne2 hne3 hanti3 fun lam hlam ↦ by
    obtain ⟨ε₀, hε₀, hinc⟩ := lemma_3_1_ball_inclusion X hX hlam.1 one_pos
    exact ⟨ε₀, hε₀, fun ε hε t ht x hx ↦ (hinc x hx ε hε t ht).2⟩
  have h32 := pressureLim_le_of_shrunk_ball_inclusion ϕ f hne3 hne2 hanti2 fun lam hlam ↦ by
    obtain ⟨ε₀, hε₀, hinc⟩ := lemma_3_1_ball_inclusion X hX hlam.1 one_pos
    exact ⟨ε₀, hε₀, fun ε hε t ht x hx ↦ (hinc x hx ε hε t ht).1⟩
  exact ⟨le_antisymm h32.1 h23.1, le_antisymm h32.2 h23.2⟩

/-! ### Lemma 3.3: Covering `B_2^*` Balls by `3^{\lfloor t / \tau \rfloor}` `B_1^*` Balls -/

/-- **Lemma 3.3** (`main.tex` lines 635–699): Let `c > 0` be any uniform proportional
speed-comparison radius (from `Dynamics.exists_vectorField_norm_ratio_radius`). For any
`a ∈ (0, c)` and `τ > 0`, there exists `ε₀ > 0` such that for every `ε ∈ (0, ε₀]`, `t > τ`, and
`x ∈ M \ Sing(X)`, there exists a finite subset `F ⊆ B_2^*(x, t, ε, X) ∩ (M \ Sing(X))` with
`F.card ≤ 3 ^ ⌊t / τ⌋₊` and `B_2^*(x, t, ε, X) ⊆ ⋃ y ∈ F, B_1^*(y, t, 16 * a, X)`. -/
theorem lemma_3_3_rescaled_covering
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {c : ℝ}
    (hc : ∀ p q : M, X p ≠ 0 → dist p q < c * ‖X p‖ →
      ‖X p‖ / 2 ≤ ‖X q‖ ∧ ‖X q‖ ≤ 2 * ‖X p‖)
    {a τ : ℝ} (ha : a ∈ Ioo (0 : ℝ) c) (hτ : 0 < τ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t > τ, ∀ x ∈ (singSet X)ᶜ, ∃ F : Finset M,
      (∀ y ∈ F, y ∈ rescaledBall2 X (vectorFieldFlow I X hX) x t ε ∧ y ∈ (singSet X)ᶜ) ∧
      F.card ≤ 3 ^ Nat.floor (t / τ) ∧
      rescaledBall2 X (vectorFieldFlow I X hX) x t ε ⊆
        ⋃ y ∈ F, rescaledBall1 X (vectorFieldFlow I X hX) y t (16 * a) := by
  classical
  set ϕ := vectorFieldFlow I X hX
  obtain ⟨L, hL, -, hspeed⟩ := Dynamics.exists_flow_lipschitz_and_speed_bound X hX
  have hspeed_ϕ : ∀ u : ℝ, ∀ p : M, ‖X (ϕ u p)‖ ≤ Real.exp (L * |u|) * ‖X p‖ := fun u p ↦ by
    rw [show ϕ = vectorFieldFlow I X hX from rfl, vectorFieldFlow_def]
    exact (hspeed u p).2
  obtain ⟨r_a, hra_pos, -, hshort_dist⟩ := exists_short_orbit_rescaled_dist X hX ha.1
  set θ : ℝ := min (2 * r_a) (Real.log 2 / L)
  have hθ_pos : 0 < θ := lt_min (by positivity) (div_pos (Real.log_pos one_lt_two) hL)
  have hθ4_pos : 0 < θ / 4 := by positivity
  have hshort_a : ∀ z ∈ (singSet X)ᶜ, ∀ u : ℝ, |u| ≤ θ → dist (ϕ u z) z < a * ‖X z‖ := by
    intro z hz u hu
    have h1 : |u| ≤ 2 * r_a := hu.trans (min_le_left _ _)
    simpa only [Flow.map_zero_apply] using hshort_dist z hz u
      ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩ 0 ⟨by linarith, by linarith⟩
  have hspeed_θ : ∀ z : M, ∀ u : ℝ, |u| ≤ θ → ‖X (ϕ u z)‖ ≤ 2 * ‖X z‖ := by
    intro z u hu
    have hLu : L * |u| ≤ Real.log 2 := by
      calc L * |u| ≤ L * (Real.log 2 / L) :=
            mul_le_mul_of_nonneg_left (hu.trans (min_le_right _ _)) hL.le
        _ = Real.log 2 := mul_div_cancel₀ _ hL.ne'
    calc ‖X (ϕ u z)‖ ≤ Real.exp (L * |u|) * ‖X z‖ := hspeed_ϕ u z
      _ ≤ Real.exp (Real.log 2) * ‖X z‖ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hLu) (norm_nonneg _)
      _ = 2 * ‖X z‖ := by rw [Real.exp_log two_pos]
  set lam : ℝ := θ / (16 * τ)
  obtain ⟨ε₁, hε₁_pos, hctrl⟩ :=
    lemma_2_3_control_of_reparametrization_left X hX (div_pos hθ_pos (by positivity) : 0 < lam) hτ
  set ε₀ : ℝ := min ε₁ a
  refine ⟨ε₀, lt_min hε₁_pos ha.1, fun ε hε t ht x hx ↦ ?_⟩
  have hε_le1 : ε ≤ ε₁ := hε.2.trans (min_le_left _ _)
  have hε_lea : ε ≤ a := hε.2.trans (min_le_right _ _)
  have ht0 : 0 ≤ t := hτ.le.trans ht.le
  set n : ℕ := Nat.floor (t / τ)
  have hn_le : (n : ℝ) * τ ≤ t := (le_div_iff₀ hτ).1 (Nat.floor_le (div_nonneg ht0 hτ.le))
  have ht_sub_n : t - (n : ℝ) * τ < τ := by
    have h' := (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one (t / τ))
    linarith
  have hreg_of_mem : ∀ y ∈ rescaledBall2 X ϕ x t ε, y ∈ (singSet X)ᶜ := by
    intro y hy
    obtain ⟨α, hα, hαd⟩ := mem_rescaledBall2_iff.1 hy
    have hd0 := hαd 0 ⟨le_rfl, ht0⟩
    rw [(isRep_iff.1 hα).2.2, Flow.map_zero_apply, Flow.map_zero_apply] at hd0
    have hXpos : 0 < ‖X x‖ := norm_pos_iff.2 (mem_compl_singSet_iff.1 hx)
    have hlow := (hc x y (mem_compl_singSet_iff.1 hx)
      (hd0.trans (mul_lt_mul_of_pos_right (hε_lea.trans_lt ha.2) hXpos))).1
    exact mem_compl_singSet_iff.2 (norm_pos_iff.1 (by linarith))
  have hshift_ctrl : ∀ {w : M} {γ : ℝ → ℝ}, IsRep (Icc 0 t) γ →
      (∀ s ∈ Icc 0 t, dist (ϕ (γ s) x) (ϕ s w) < ε * ‖X (ϕ (γ s) x)‖) →
      ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc 0 t → s₂ ∈ Icc s₁ t → s₂ - s₁ ≤ τ →
        |γ s₂ - γ s₁ - (s₂ - s₁)| ≤ θ / 8 := by
    intro w γ hγ hγd s₁ s₂ hs₁ hs₂ hdiff
    have hlamτ : lam * τ = θ / 16 := by simp only [lam]; field_simp [hτ.ne']
    by_cases htail : τ ≤ t - s₁
    · have hres := hctrl (ϕ (γ s₁) x) (vectorFieldFlow_mem_compl_singSet hX hx (γ s₁))
        (ϕ s₁ w) (t - s₁) htail _ (hγ.shift hs₁) fun u hu ↦ by
          rw [← ϕ.map_add, sub_add_cancel, ← ϕ.map_add]
          exact (hγd (u + s₁) ⟨by linarith [hu.1, hs₁.1], by linarith [hu.2]⟩).le.trans
            (mul_le_mul_of_nonneg_right hε_le1 (norm_nonneg _))
      have hsub := hres.2 (s₂ - s₁) ⟨sub_nonneg.2 hs₂.1, hdiff⟩
      rw [sub_add_cancel, hlamτ] at hsub
      linarith
    · push Not at htail
      have h_a : t - τ ∈ Icc 0 t := ⟨by linarith [ht], by linarith⟩
      have hres := hctrl (ϕ (γ (t - τ)) x) (vectorFieldFlow_mem_compl_singSet hX hx (γ (t - τ)))
        (ϕ (t - τ) w) (t - (t - τ)) (by linarith) _ (hγ.shift h_a) fun u hu ↦ by
          rw [← ϕ.map_add, sub_add_cancel, ← ϕ.map_add]
          exact (hγd (u + (t - τ)) ⟨by linarith [hu.1, h_a.1], by linarith [hu.2]⟩).le.trans
            (mul_le_mul_of_nonneg_right hε_le1 (norm_nonneg _))
      have hb1 := hres.2 (s₁ - (t - τ)) ⟨by linarith, by linarith [hs₁.2]⟩
      have hb2 := hres.2 (s₂ - (t - τ)) ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
      rw [sub_add_cancel, hlamτ] at hb1 hb2
      have hsplit : γ s₂ - γ s₁ - (s₂ - s₁) =
          (γ s₂ - γ (t - τ) - (s₂ - (t - τ))) - (γ s₁ - γ (t - τ) - (s₁ - (t - τ))) := by ring
      have htri : |γ s₂ - γ s₁ - (s₂ - s₁)| ≤
          |γ s₂ - γ (t - τ) - (s₂ - (t - τ))| + |γ s₁ - γ (t - τ) - (s₁ - (t - τ))| := by
        rw [hsplit]; exact abs_sub _ _
      linarith
  obtain ⟨Tseq, hTcard, hTmem⟩ := card_stepOneSeq_le n
  let codeOf : (ℝ → ℝ) → (Fin (n + 1) → ℤ) := fun α i ↦
    ⌊(α ((i : ℕ) * τ) - (i : ℕ) * τ) / (θ / 4)⌋
  let Good : Finset (Fin (n + 1) → ℤ) :=
    Tseq.filter fun S ↦ ∃ y ∈ rescaledBall2 X ϕ x t ε,
      ∃ α : ℝ → ℝ, IsRep (Icc 0 t) α ∧
        (∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < ε * ‖X (ϕ (α s) x)‖) ∧ codeOf α = S
  have hchoose : ∀ S : Fin (n + 1) → ℤ, S ∈ Good →
      ∃ y : M, y ∈ rescaledBall2 X ϕ x t ε ∧
        ∃ α : ℝ → ℝ, IsRep (Icc 0 t) α ∧
          (∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < ε * ‖X (ϕ (α s) x)‖) ∧ codeOf α = S :=
    fun S hS ↦ (Finset.mem_filter.1 hS).2
  let pickY : (S : Fin (n + 1) → ℤ) → S ∈ Good → M := fun S hS ↦ (hchoose S hS).choose
  let F : Finset M := Good.attach.image (fun p ↦ pickY p.1 p.2)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.1 hy with ⟨⟨S, hS⟩, -, rfl⟩
    have hyB : pickY S hS ∈ rescaledBall2 X ϕ x t ε := (hchoose S hS).choose_spec.1
    exact ⟨hyB, hreg_of_mem _ hyB⟩
  · exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans
      ((Finset.card_filter_le _ _).trans hTcard)
  · intro z hz
    rcases mem_rescaledBall2_iff.1 hz with ⟨β, hβ, hβd⟩
    have hS_mem : codeOf β ∈ Tseq := by
      refine hTmem (codeOf β) (by simp [codeOf, (isRep_iff.1 hβ).2.2]) fun i ↦ ?_
      have hi1 : (((i : ℕ) + 1 : ℕ) : ℝ) * τ ≤ t := by
        have h1 : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt
        nlinarith
      have hi0_le : ((i : ℕ) : ℝ) * τ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) * τ := by push_cast; nlinarith
      have hstep := hshift_ctrl hβ hβd ⟨mul_nonneg (Nat.cast_nonneg _) hτ.le, hi0_le.trans hi1⟩
        ⟨hi0_le, hi1⟩ (by push_cast; linarith)
      rw [show (((i : ℕ) + 1 : ℕ) : ℝ) * τ - ((i : ℕ) : ℝ) * τ = τ by push_cast; ring] at hstep
      set r1 : ℝ := (β ((i : ℕ) * τ) - (i : ℕ) * τ) / (θ / 4)
      set r2 : ℝ :=
        (β ((((i : ℕ) + 1 : ℕ) : ℝ) * τ) - (((i : ℕ) + 1 : ℕ) : ℝ) * τ) / (θ / 4)
      have hdiff : |r2 - r1| < 1 := by
        have hr12 : r2 - r1 =
            (β ((((i : ℕ) + 1 : ℕ) : ℝ) * τ) - β ((i : ℕ) * τ) - τ) / (θ / 4) := by
          simp only [r1, r2, Nat.cast_add, Nat.cast_one]; ring
        rw [hr12, abs_div, abs_of_pos hθ4_pos]
        exact (div_lt_one hθ4_pos).2 (by linarith)
      have habs := abs_lt.1 hdiff
      have h1' : ⌊r2⌋ - ⌊r1⌋ < 2 := by
        exact_mod_cast (by linarith [Int.floor_le r2, Int.lt_floor_add_one r1] :
          (⌊r2⌋ : ℝ) - (⌊r1⌋ : ℝ) < 2)
      have h2' : -2 < ⌊r2⌋ - ⌊r1⌋ := by
        exact_mod_cast (by linarith [Int.floor_le r1, Int.lt_floor_add_one r2] :
          (-2 : ℝ) < (⌊r2⌋ : ℝ) - (⌊r1⌋ : ℝ))
      change ⌊r2⌋ - ⌊r1⌋ ∈ ({-1, 0, 1} : Set ℤ)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    have hS_good : codeOf β ∈ Good := Finset.mem_filter.2 ⟨hS_mem, ⟨z, hz, β, hβ, hβd, rfl⟩⟩
    set y : M := pickY (codeOf β) hS_good
    have hyF : y ∈ F :=
      Finset.mem_image.2 ⟨⟨codeOf β, hS_good⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨_, α, hα, hαd, hαcode⟩ := (hchoose (codeOf β) hS_good).choose_spec
    refine mem_biUnion hyF ?_
    rw [mem_rescaledBall1_iff]
    intro s hs
    set k : ℕ := min (Nat.floor (s / τ)) n
    have hks_le : (k : ℝ) * τ ≤ s := by
      have h1 : (k : ℝ) ≤ (Nat.floor (s / τ) : ℝ) := by exact_mod_cast min_le_left _ _
      have h2 : (Nat.floor (s / τ) : ℝ) * τ ≤ s :=
        (le_div_iff₀ hτ).1 (Nat.floor_le (div_nonneg hs.1 hτ.le))
      nlinarith
    have hs_sub_k : s - (k : ℝ) * τ ≤ τ := by
      by_cases hkn : Nat.floor (s / τ) ≤ n
      · rw [show k = Nat.floor (s / τ) from min_eq_left hkn]
        linarith [(div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one (s / τ))]
      · rw [show k = n from min_eq_right (le_of_not_ge hkn)]
        linarith [hs.2, ht_sub_n]
    let ki : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hαβ_k : |α ((k : ℝ) * τ) - β ((k : ℝ) * τ)| < θ / 4 := by
      set u1 : ℝ := (α ((k : ℝ) * τ) - (k : ℝ) * τ) / (θ / 4)
      set u2 : ℝ := (β ((k : ℝ) * τ) - (k : ℝ) * τ) / (θ / 4)
      have hfl : ⌊u1⌋ = ⌊u2⌋ := congrFun hαcode ki
      have hdiff : |u1 - u2| < 1 := by
        rw [abs_lt]
        have := Int.floor_le u1; have := Int.lt_floor_add_one u1
        have := Int.floor_le u2; have := Int.lt_floor_add_one u2
        rw [hfl] at *
        constructor <;> linarith
      rw [show u1 - u2 = (α ((k : ℝ) * τ) - β ((k : ℝ) * τ)) / (θ / 4) by simp only [u1, u2]; ring,
        abs_div, abs_of_pos hθ4_pos] at hdiff
      exact (div_lt_one hθ4_pos).1 hdiff
    have hka : (k : ℝ) * τ ∈ Icc 0 t := ⟨mul_nonneg (Nat.cast_nonneg k) hτ.le, hks_le.trans hs.2⟩
    have hα_rem := hshift_ctrl hα hαd hka ⟨hks_le, hs.2⟩ hs_sub_k
    have hβ_rem := hshift_ctrl hβ hβd hka ⟨hks_le, hs.2⟩ hs_sub_k
    have hαβ_s : |α s - β s| ≤ θ := by
      have hsplit : α s - β s =
          (α ((k : ℝ) * τ) - β ((k : ℝ) * τ)) +
          (α s - α ((k : ℝ) * τ) - (s - (k : ℝ) * τ)) -
          (β s - β ((k : ℝ) * τ) - (s - (k : ℝ) * τ)) := by ring
      have htri : |α s - β s| ≤
          |α ((k : ℝ) * τ) - β ((k : ℝ) * τ)| +
          |α s - α ((k : ℝ) * τ) - (s - (k : ℝ) * τ)| +
          |β s - β ((k : ℝ) * τ) - (s - (k : ℝ) * τ)| := by
        rw [hsplit]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hxα_reg : ϕ (α s) x ∈ (singSet X)ᶜ := vectorFieldFlow_mem_compl_singSet hX hx (α s)
    have hXα_pos : 0 < ‖X (ϕ (α s) x)‖ := norm_pos_iff.2 (mem_compl_singSet_iff.1 hxα_reg)
    have hd1 : dist (ϕ s y) (ϕ (α s) x) < a * ‖X (ϕ (α s) x)‖ := by
      rw [dist_comm]
      exact (hαd s hs).trans_le (mul_le_mul_of_nonneg_right hε_lea (norm_nonneg _))
    have hβ_eq : ϕ (β s) x = ϕ (β s - α s) (ϕ (α s) x) := by rw [← ϕ.map_add, sub_add_cancel]
    have hd2 : dist (ϕ (α s) x) (ϕ (β s) x) < a * ‖X (ϕ (α s) x)‖ := by
      rw [hβ_eq, dist_comm]
      exact hshort_a (ϕ (α s) x) hxα_reg (β s - α s) (by rwa [abs_sub_comm])
    have hXβ_le : ‖X (ϕ (β s) x)‖ ≤ 2 * ‖X (ϕ (α s) x)‖ := by
      rw [hβ_eq]; exact hspeed_θ (ϕ (α s) x) (β s - α s) (by rwa [abs_sub_comm])
    have hd3 : dist (ϕ (β s) x) (ϕ s z) < 2 * a * ‖X (ϕ (α s) x)‖ := by
      calc dist (ϕ (β s) x) (ϕ s z)
          < ε * ‖X (ϕ (β s) x)‖ := hβd s hs
        _ ≤ a * ‖X (ϕ (β s) x)‖ := mul_le_mul_of_nonneg_right hε_lea (norm_nonneg _)
        _ ≤ a * (2 * ‖X (ϕ (α s) x)‖) := mul_le_mul_of_nonneg_left hXβ_le ha.1.le
        _ = 2 * a * ‖X (ϕ (α s) x)‖ := by ring
    have hXα_le_y : ‖X (ϕ (α s) x)‖ ≤ 2 * ‖X (ϕ s y)‖ := by
      have hltc : dist (ϕ (α s) x) (ϕ s y) < c * ‖X (ϕ (α s) x)‖ := by
        rw [dist_comm]; exact hd1.trans (mul_lt_mul_of_pos_right ha.2 hXα_pos)
      linarith [(hc (ϕ (α s) x) (ϕ s y) (mem_compl_singSet_iff.1 hxα_reg) hltc).1]
    have htri : dist (ϕ s y) (ϕ s z) ≤
        dist (ϕ s y) (ϕ (α s) x) +
          (dist (ϕ (α s) x) (ϕ (β s) x) + dist (ϕ (β s) x) (ϕ s z)) :=
      (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
    have hXy_pos : 0 < ‖X (ϕ s y)‖ := by linarith
    nlinarith [ha.1]

/-! ### Lemma 3.4: Equality of Metric Pressures for `B_1^*` and `B_2^*` -/

/-- **Lemma 3.4** (`main.tex` lines 701–794): For a `C¹` vector field `X` on a compact boundaryless
smooth Riemannian manifold `M`, a Borel probability measure `μ` with `μ (singSet X) = 0`,
`δ ∈ (0, 1)`, and `f : C(M, ℝ)`, the upper and lower rescaled metric pressures for `B_1^*` and
`B_2^*` coincide. -/
theorem lemma_3_4_metric_pressure_1_eq_2 [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμsing : μ (singSet X) = 0)
    (f : C(M, ℝ)) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    upperPressureLim (fun t ε ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
        (rescaledBall1 X (vectorFieldFlow I X hX)) μ δ t ε f) =
      upperPressureLim (fun t ε ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
        (rescaledBall2 X (vectorFieldFlow I X hX)) μ δ t ε f) ∧
    lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
        (rescaledBall1 X (vectorFieldFlow I X hX)) μ δ t ε f) =
      lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
        (rescaledBall2 X (vectorFieldFlow I X hX)) μ δ t ε f) := by
  classical
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set ϕ := vectorFieldFlow I X hX
  have hne2 : ∀ t : ℝ, ∀ ε > 0, (rescaledCoverFamily X (rescaledBall2 X ϕ) μ δ t ε).Nonempty :=
    fun t _ hε ↦ rescaledCoverFamily_nonempty_of_ball1_subset hX hμsing hδ.1 t hε
      (fun x ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t _)
  have hge_ev : ∀ ε > 0, ∀ᶠ t : ℝ in atTop,
      (((1 / t) * Real.log (rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) : ℝ) :
        EReal) ≤
      (((1 / t) * Real.log (rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) : ℝ) :
        EReal) := by
    intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos2 : 0 < rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f :=
      (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledMetricSumInf ht.le (hne2 t ε hε) f)
    have hle := rescaledMetricSumInf_le_of_ball_subset (ϕ := ϕ) f
      (rescaledCoverFamily_ball1_nonempty hX hμsing hδ.1 t hε)
      fun x _ ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t ε
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log hpos2 hle) (by positivity)
  have hge_up :
      upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) ≤
        upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) := by
    rw [upperPressureLim_def, upperPressureLim_def]
    refine iSup₂_mono fun ε hε ↦ ?_
    rw [upperPressureAt_def, upperPressureAt_def]
    exact Filter.limsup_le_limsup (hge_ev ε hε)
  have hge_lo :
      lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) ≤
        lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) := by
    rw [lowerPressureLim_def, lowerPressureLim_def]
    refine iSup₂_mono fun ε hε ↦ ?_
    rw [lowerPressureAt_def, lowerPressureAt_def]
    exact Filter.liminf_le_liminf (hge_ev ε hε)
  obtain ⟨c, hc_pos, hc⟩ := Dynamics.exists_vectorField_norm_ratio_radius X hX
  have hanti1 := pressureAt_anti_eps_of_mono ϕ (rescaledBall1 X ϕ) f
    (fun t ε hε ↦ rescaledCoverFamily_ball1_nonempty hX hμsing hδ.1 t hε)
    fun x t _ _ h ↦ rescaledBall1_mono_eps X ϕ x t h
  have hstep_bound : ∀ σ > 0, ∀ τ > 0,
      upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) ≤
        upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) +
          ((Real.log 3 / τ + σ : ℝ) : EReal) ∧
      lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) ≤
        lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) +
          ((Real.log 3 / τ + σ : ℝ) : EReal) := by
    intro σ hσ τ hτ
    obtain ⟨εbv, hεbv_pos, Tbv, _, hbv⟩ := prop_2_1_uniform_bound_ball2 X hX f hσ
    have h_for_r : ∀ r ∈ Ioc (0 : ℝ) (8 * c),
        upperPressureAt (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) r ≤
          upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) +
            ((Real.log 3 / τ + σ : ℝ) : EReal) ∧
        lowerPressureAt (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) r ≤
          lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) +
            ((Real.log 3 / τ + σ : ℝ) : EReal) := by
      intro r hr
      set a : ℝ := r / 16 with ha_def
      have h16a : 16 * a = r := by rw [ha_def]; ring
      have ha_mem : a ∈ Ioo (0 : ℝ) c :=
        ⟨by rw [ha_def]; linarith [hr.1], by rw [ha_def]; linarith [hr.2]⟩
      obtain ⟨εc, hεc_pos, hcov⟩ := lemma_3_3_rescaled_covering X hX hc ha_mem hτ
      set ε : ℝ := min εc εbv
      have hε_pos : 0 < ε := lt_min hεc_pos hεbv_pos
      have hN_ineq : ∀ t > max Tbv τ,
          rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t r f ≤
            (3 : ℝ) ^ (t / τ) * Real.exp (σ * t) *
              rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f := by
        intro t ht
        have htT : Tbv < t := (le_max_left _ _).trans_lt ht
        have htτ : τ < t := (le_max_right _ _).trans_lt ht
        have ht0 : 0 < t := hτ.trans htτ
        have hcoeff_pos : 0 < (3 : ℝ) ^ (t / τ) * Real.exp (σ * t) :=
          mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)
        rw [← div_le_iff₀' hcoeff_pos, rescaledMetricSumInf_def (B := rescaledBall2 X ϕ)]
        refine le_csInf ((hne2 t ε hε_pos).image _) ?_
        rintro _ ⟨F, hF, rfl⟩
        rw [div_le_iff₀' hcoeff_pos]
        rw [mem_rescaledCoverFamily_iff] at hF
        have hFx : ∀ x : M, ∃ Fx : Finset M, x ∈ (singSet X)ᶜ →
            (∀ y ∈ Fx, y ∈ rescaledBall2 X ϕ x t ε ∧ y ∈ (singSet X)ᶜ) ∧
            Fx.card ≤ 3 ^ Nat.floor (t / τ) ∧
            rescaledBall2 X ϕ x t ε ⊆ ⋃ y ∈ Fx, rescaledBall1 X ϕ y t r := fun x ↦ by
          by_cases hx : x ∈ (singSet X)ᶜ
          · obtain ⟨Fx, hFx_mem, hFx_card, hFx_cov⟩ :=
              hcov ε ⟨hε_pos, min_le_left _ _⟩ t htτ x hx
            rw [h16a] at hFx_cov
            exact ⟨Fx, fun _ ↦ ⟨hFx_mem, hFx_card, hFx_cov⟩⟩
          · exact ⟨∅, fun h ↦ False.elim (hx h)⟩
        choose Fx hFx_spec using hFx
        let G : Finset M := F.biUnion Fx
        have hG_mem : G ∈ rescaledCoverFamily X (rescaledBall1 X ϕ) μ δ t r := by
          rw [mem_rescaledCoverFamily_iff]
          refine ⟨fun y hy ↦ ?_, hF.2.trans_le (measure_mono fun w hw ↦ ?_)⟩
          · rcases Finset.mem_biUnion.1 hy with ⟨x, hxF, hyFx⟩
            exact ((hFx_spec x (hF.1 hxF)).1 y hyFx).2
          · rcases mem_iUnion₂.1 hw with ⟨x, hxF, hwx⟩
            rcases mem_iUnion₂.1 ((hFx_spec x (hF.1 hxF)).2.2 hwx) with ⟨y, hyFx, hwy⟩
            exact mem_biUnion (Finset.mem_biUnion.2 ⟨x, hxF, hyFx⟩) hwy
        have hcs : rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t r f ≤
            ∑ y ∈ G, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y)) := by
          rw [rescaledMetricSumInf_def]
          refine csInf_le ⟨0, ?_⟩ ⟨G, hG_mem, rfl⟩
          rintro _ ⟨H, _, rfl⟩
          exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
        have h3_le : ((3 ^ Nat.floor (t / τ) : ℕ) : ℝ) ≤ (3 : ℝ) ^ (t / τ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (Nat.floor_le (div_nonneg ht0.le hτ.le))
        refine hcs.trans ?_
        calc ∑ y ∈ G, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y))
            ≤ ∑ x ∈ F, ∑ y ∈ Fx x, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y)) :=
              sum_biUnion_le_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
          _ ≤ ∑ x ∈ F, ∑ _y ∈ Fx x,
                Real.exp (σ * t) * Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
              refine Finset.sum_le_sum fun x hxF ↦ Finset.sum_le_sum fun y hyFx ↦ ?_
              have hxreg : x ∈ (singSet X)ᶜ := hF.1 hxF
              have hdiff := hbv ε ⟨hε_pos, min_le_right _ _⟩ t htT x hxreg
                y ((hFx_spec x hxreg).1 y hyFx).1 x (self_mem_rescaledBall2 hX hxreg t hε_pos)
              have hdiff' : |∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s x))| < σ * t :=
                (div_lt_iff₀ ht0).1 hdiff
              rw [intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f y 0 t)
                (intervalIntegrable_comp_flow ϕ f x 0 t)] at hdiff'
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 (by linarith [(abs_lt.1 hdiff').2])
          _ = ∑ x ∈ F, ((Fx x).card : ℝ) *
                (Real.exp (σ * t) * Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) :=
              Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ F, (3 : ℝ) ^ (t / τ) *
                (Real.exp (σ * t) * Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) :=
              Finset.sum_le_sum fun x hxF ↦ mul_le_mul_of_nonneg_right
                ((Nat.cast_le.2 (hFx_spec x (hF.1 hxF)).2.1).trans h3_le) (by positivity)
          _ = (3 : ℝ) ^ (t / τ) * Real.exp (σ * t) *
                ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlog_ev : ∀ᶠ t : ℝ in atTop,
          (((1 / t) * Real.log (rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t r f) : ℝ) :
              EReal) ≤
            (((1 / t) * Real.log (rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) : ℝ) :
              EReal) + ((Real.log 3 / τ + σ : ℝ) : EReal) := by
        filter_upwards [eventually_gt_atTop (max Tbv τ)] with t ht
        have ht0 : 0 < t := hτ.trans ((le_max_right _ _).trans_lt ht)
        have hpos1 : 0 < rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t r f :=
          (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledMetricSumInf ht0.le
            (rescaledCoverFamily_ball1_nonempty hX hμsing hδ.1 t hr.1) f)
        have hpos2 : 0 < rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f :=
          (Real.exp_pos _).trans_le (exp_neg_norm_le_rescaledMetricSumInf ht0.le
            (hne2 t ε hε_pos) f)
        have h1 := Real.log_le_log hpos1 (hN_ineq t ht)
        rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)).ne'
              hpos2.ne',
            Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.exp_pos _).ne',
            Real.log_rpow (by norm_num : (0 : ℝ) < 3), Real.log_exp] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 ht0.le)
        have halg : (1 / t) * ((t / τ) * Real.log 3 + σ * t +
              Real.log (rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f)) =
            (1 / t) * Real.log (rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) +
              (Real.log 3 / τ + σ) := by field_simp [ht0.ne', hτ.ne']; ring
        rw [halg] at h2
        rw [← EReal.coe_add]
        exact EReal.coe_le_coe_iff.2 h2
      let N2 : ℝ → ℝ → ℝ := fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε' f
      constructor
      · have hle := Filter.limsup_le_limsup hlog_ev
        rw [ereal_limsup_add_const] at hle
        rw [upperPressureAt_def, upperPressureLim_def]
        refine hle.trans (add_le_add ?_ le_rfl)
        rw [← upperPressureAt_def N2 ε]
        exact le_biSup (fun ε' ↦ upperPressureAt N2 ε') (show ε ∈ Ioi (0 : ℝ) from hε_pos)
      · have hle := Filter.liminf_le_liminf hlog_ev
        rw [ereal_liminf_add_const] at hle
        rw [lowerPressureAt_def, lowerPressureLim_def]
        refine hle.trans (add_le_add ?_ le_rfl)
        rw [← lowerPressureAt_def N2 ε]
        exact le_biSup (fun ε' ↦ lowerPressureAt N2 ε') (show ε ∈ Ioi (0 : ℝ) from hε_pos)
    have h8c : 0 < 8 * c := by positivity
    constructor
    · rw [upperPressureLim_def,
        iSup_Ioi_eq_iSup_Ioc_of_antitone h8c (fun a b ha hab ↦ (hanti1 ha hab).1)]
      exact iSup₂_le fun r hr ↦ (h_for_r r hr).1
    · rw [lowerPressureLim_def,
        iSup_Ioi_eq_iSup_Ioc_of_antitone h8c (fun a b ha hab ↦ (hanti1 ha hab).2)]
      exact iSup₂_le fun r hr ↦ (h_for_r r hr).2
  have hle_of_step : ∀ {A B : EReal},
      (∀ σ > 0, ∀ τ > 0, A ≤ B + ((Real.log 3 / τ + σ : ℝ) : EReal)) → A ≤ B := by
    intro A B h
    refine ereal_le_of_forall_pos_add fun e he ↦ ?_
    set τ : ℝ := max 1 (2 * Real.log 3 / e)
    have hτ : 0 < τ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hsum : Real.log 3 / τ + e / 2 ≤ e := by
      have h1 : Real.log 3 / τ ≤ e / 2 := by
        rw [div_le_iff₀ hτ]
        have h3 : 2 * Real.log 3 ≤ τ * e := (div_le_iff₀ he).1 (le_max_right _ _)
        linarith
      linarith
    exact (h (e / 2) (half_pos he) τ hτ).trans (by gcongr)
  exact ⟨le_antisymm (hle_of_step fun σ hσ τ hτ ↦ (hstep_bound σ hσ τ hτ).1) hge_up,
    le_antisymm (hle_of_step fun σ hσ τ hτ ↦ (hstep_bound σ hσ τ hτ).2) hge_lo⟩

/-! ### Theorem 1.1: Coincidence of All Three Rescaled Metric Pressures -/

/-- **Theorem 1.1** (`main.tex` lines 164–172): For a `C¹` vector field `X` on a compact
boundaryless smooth Riemannian manifold `M`, a Borel probability measure `μ` with
`μ (singSet X) = 0`, `δ ∈ (0, 1)`, and `f : C(M, ℝ)`, the upper and lower rescaled metric pressures
defined via `B_1^*`, `B_2^*`, and `B_3^*` all coincide. -/
theorem theorem_1_1_rescaled_metric_pressure_eq [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμsing : μ (singSet X) = 0)
    (f : C(M, ℝ)) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    let ϕ := vectorFieldFlow I X hX
    upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) =
      upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) ∧
    upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) =
      upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall3 X ϕ) μ δ t ε f) ∧
    lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) =
      lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) ∧
    lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) =
      lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall3 X ϕ) μ δ t ε f) := by
  obtain ⟨h12_up, h12_lo⟩ := lemma_3_4_metric_pressure_1_eq_2 X hX μ hμsing f hδ
  obtain ⟨h23_up, h23_lo⟩ := lemma_3_2_metric_pressure_2_eq_3 X hX μ hμsing f hδ
  exact ⟨h12_up, h23_up, h12_lo, h23_lo⟩

/-- **Theorem 1.1** (explicit `ε → 0⁺` limit form): as `ε → 0⁺`, `upperPressureAt` for `B_1^*`,
`B_2^*`, `B_3^*` all converge to the same limit `upperPressureLim` (for `B_1^*`), and
`lowerPressureAt` for `B_1^*`, `B_2^*`, `B_3^*` all converge to the same limit `lowerPressureLim`
(for `B_1^*`). -/
theorem theorem_1_1_rescaled_metric_pressure_tendsto [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμsing : μ (singSet X) = 0)
    (f : C(M, ℝ)) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    let ϕ := vectorFieldFlow I X hX
    let U := upperPressureLim (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε' f)
    let L := lowerPressureLim (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε' f)
    (Tendsto (fun ε ↦ upperPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε' f) ε) (𝓝[>] 0) (𝓝 U) ∧
     Tendsto (fun ε ↦ upperPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε' f) ε) (𝓝[>] 0) (𝓝 U) ∧
     Tendsto (fun ε ↦ upperPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall3 X ϕ) μ δ t ε' f) ε) (𝓝[>] 0) (𝓝 U)) ∧
    (Tendsto (fun ε ↦ lowerPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε' f) ε) (𝓝[>] 0) (𝓝 L) ∧
     Tendsto (fun ε ↦ lowerPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε' f) ε) (𝓝[>] 0) (𝓝 L) ∧
     Tendsto (fun ε ↦ lowerPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall3 X ϕ) μ δ t ε' f) ε)
       (𝓝[>] 0) (𝓝 L)) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set ϕ := vectorFieldFlow I X hX
  obtain ⟨h12_up, h23_up, h12_lo, h23_lo⟩ :=
    theorem_1_1_rescaled_metric_pressure_eq X hX μ hμsing f hδ
  have hanti1 := pressureAt_anti_eps_of_mono ϕ (rescaledBall1 X ϕ) f
    (fun t ε hε ↦ rescaledCoverFamily_ball1_nonempty hX hμsing hδ.1 t hε)
    fun x t _ _ h ↦ rescaledBall1_mono_eps X ϕ x t h
  have hanti2 := pressureAt_anti_eps_of_mono ϕ (rescaledBall2 X ϕ) f
    (fun t ε hε ↦ rescaledCoverFamily_nonempty_of_ball1_subset hX hμsing hδ.1 t hε
      (fun x ↦ rescaledBall1_subset_rescaledBall2 X ϕ x t ε))
    fun x t _ _ h ↦ rescaledBall2_mono_eps X ϕ x t h
  have hanti3 := pressureAt_anti_eps_of_mono ϕ (rescaledBall3 X ϕ) f
    (fun t ε hε ↦ rescaledCoverFamily_nonempty_of_ball1_subset hX hμsing hδ.1 t hε
      (fun x ↦ rescaledBall1_subset_rescaledBall3 X ϕ x t ε))
    fun x t _ _ h ↦ rescaledBall3_mono_eps X ϕ x t h
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [upperPressureLim_def]
    exact tendsto_nhdsWithin_Ioi_zero_of_antitoneOn fun a b ha hab ↦ (hanti1 ha hab).1
  · rw [h12_up, upperPressureLim_def]
    exact tendsto_nhdsWithin_Ioi_zero_of_antitoneOn fun a b ha hab ↦ (hanti2 ha hab).1
  · rw [h12_up, h23_up, upperPressureLim_def]
    exact tendsto_nhdsWithin_Ioi_zero_of_antitoneOn fun a b ha hab ↦ (hanti3 ha hab).1
  · rw [lowerPressureLim_def]
    exact tendsto_nhdsWithin_Ioi_zero_of_antitoneOn fun a b ha hab ↦ (hanti1 ha hab).2
  · rw [h12_lo, lowerPressureLim_def]
    exact tendsto_nhdsWithin_Ioi_zero_of_antitoneOn fun a b ha hab ↦ (hanti2 ha hab).2
  · rw [h12_lo, h23_lo, lowerPressureLim_def]
    exact tendsto_nhdsWithin_Ioi_zero_of_antitoneOn fun a b ha hab ↦ (hanti3 ha hab).2

/-! ### Section 4 Completion: Full Lemma 4.4 and Theorem 1.2 (Katok's Formula) -/

/-- **Full Lemma 4.4** (`main.tex` lines 902–909): For a `C¹` vector field `X` on a compact
boundaryless smooth Riemannian manifold `M`, a `ϕ`-ergodic invariant Borel probability measure `μ`
with `μ (singSet X) = 0` and `log ‖X ·‖ ∈ L¹(μ)`, any `f : C(M, ℝ)`, and `δ ∈ (0, 1)`, the upper
rescaled metric pressure satisfies `≤ h_μ(ϕ_1) + ∫ f dμ` for all three ball families `i = 1, 2, 3`.
-/
theorem lemma_4_4_rescaled_upper_bound [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ vectorFieldFlow I X hX t) μ)
    (hμsing : μ (singSet X) = 0)
    (hlog : Integrable (fun x ↦ Real.log ‖X x‖) μ)
    (f : C(M, ℝ)) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    let ϕ := vectorFieldFlow I X hX
    let P := (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal)
    upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) ≤ P ∧
    upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) ≤ P ∧
    upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall3 X ϕ) μ δ t ε f) ≤ P := by
  have h1 := lemma_4_4_ball1_upper_bound hX hErg hμsing hlog f hδ
  obtain ⟨h12_up, h23_up, -, -⟩ := theorem_1_1_rescaled_metric_pressure_eq X hX μ hμsing f hδ
  exact ⟨h1, h12_up ▸ h1, (h12_up.trans h23_up) ▸ h1⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- If a probability measure `μ` satisfies `μ (singSet X) = 0`, then `M` contains a regular point
with a non-constant continuous orbit, and hence `M` is infinite. -/
theorem infinite_of_measure_singSet_eq_zero [MeasurableSpace M]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ] (hμsing : μ (singSet X) = 0) :
    Infinite M := by
  have hex_reg : ∃ x₀ : M, x₀ ∉ singSet X := by
    by_contra h
    push Not at h
    have huniv : singSet X = Set.univ := Set.eq_univ_of_forall h
    have h1 : (1 : ℝ≥0∞) = 0 := by
      calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
        _ = μ (singSet X) := by rw [huniv]
        _ = 0 := hμsing
    exact one_ne_zero h1
  obtain ⟨x₀, hx₀⟩ := hex_reg
  set ϕ := vectorFieldFlow I X hX
  have hnotall : ¬ ∀ t : ℝ, ϕ t x₀ = x₀ := fun hall ↦
    hx₀ ((mem_singSet_iff_forall_vectorFieldFlow_eq hX x₀).2 hall)
  push Not at hnotall
  obtain ⟨t₀, ht₀⟩ := hnotall
  let g : ℝ → ℝ := fun t ↦ dist x₀ (ϕ t x₀)
  have hg_cont : Continuous g :=
    continuous_const.dist (ϕ.continuous continuous_id continuous_const)
  have hsub : Icc (0 : ℝ) (g t₀) ⊆ Set.range (dist x₀) := by
    have hivt : Icc (g 0) (g t₀) ⊆ Set.range g := intermediate_value_univ 0 t₀ hg_cont
    rw [show g 0 = 0 by simp [g]] at hivt
    exact hivt.trans fun r ⟨t, ht⟩ ↦ ⟨ϕ t x₀, ht⟩
  have hinf : (Set.range (dist x₀)).Infinite :=
    (Set.Icc_infinite (dist_pos.2 ht₀.symm)).mono hsub
  exact not_finite_iff_infinite.1 fun hfin ↦ hinf (Set.finite_range _)

/-- **Theorem 1.2** (`main.tex` lines 176–182): Katok's formula for rescaled metric pressure.
If `μ` is a `ϕ`-ergodic invariant Borel probability measure with `μ (singSet X) = 0` and
`log ‖X ·‖ ∈ L¹(μ)`, then for every `f : C(M, ℝ)` and `δ ∈ (0, 1)`, both `upperPressureLim` and
`lowerPressureLim` for all three ball families `B_1^*`, `B_2^*`, `B_3^*` equal
`h_μ(ϕ_1) + ∫ f dμ`. -/
theorem theorem_1_2_katok_formula [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ vectorFieldFlow I X hX t) μ)
    (hμsing : μ (singSet X) = 0)
    (hlog : Integrable (fun x ↦ Real.log ‖X x‖) μ)
    (f : C(M, ℝ)) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    let ϕ := vectorFieldFlow I X hX
    let P := (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal)
    (upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) = P ∧
     lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) = P) ∧
    (upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) = P ∧
     lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε f) = P) ∧
    (upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall3 X ϕ) μ δ t ε f) = P ∧
     lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall3 X ϕ) μ δ t ε f) = P) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : Infinite M := infinite_of_measure_singSet_eq_zero X hX μ hμsing
  set ϕ := vectorFieldFlow I X hX
  set If : ℝ := ∫ x, f x ∂μ
  set L : EReal :=
    lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f)
  have hlo1 : (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + (If : EReal) ≤ L := by
    obtain ⟨τ, hτ, hErgτ⟩ := exists_pos_ergodic_flow_time μ ϕ hErg
    let R : EReal := L + ((-If : ℝ) : EReal)
    have hR_add : R + (If : EReal) = L := by
      dsimp only [R]
      induction L using EReal.rec with
      | bot => simp
      | top => simp
      | coe a => rw [← EReal.coe_add, ← EReal.coe_add, neg_add_cancel_right]
    have hks_le_R : (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal ≤ R := by
      have hpart_le : ∀ (ξ : Finpartition (Set.univ : Set M)),
          (∀ C ∈ ξ.parts, MeasurableSet C) → (∀ C ∈ ξ.parts, μ (frontier C) = 0) →
          3 ≤ ξ.parts.card →
          ((1 / τ * dynamicalPartitionEntropy (ϕ τ) μ ξ : ℝ) : EReal) ≤ R := by
        intro ξ hξm hξbd hξcard
        have hlem := lemma_4_6_rescaled_lower_bound_lim hX hErg.1 hτ hErgτ hμsing
          ξ hξm hξbd hξcard hδ f
        have hadd := add_le_add hlem (le_refl ((-If : ℝ) : EReal))
        rwa [← EReal.coe_add, add_neg_cancel_right] at hadd
      have hR_nonneg : (0 : EReal) ≤ R := by
        classical
        let e : ℕ ↪ M := Infinite.natEmbedding M
        let pts : Fin 3 → M := fun i ↦ e i.val
        set d : ℝ := min (dist (e 0) (e 1)) (min (dist (e 0) (e 2)) (dist (e 1) (e 2)))
        have hd_pos : 0 < d := lt_min (dist_pos.2 fun h ↦ absurd (e.injective h) (by decide))
          (lt_min (dist_pos.2 fun h ↦ absurd (e.injective h) (by decide))
            (dist_pos.2 fun h ↦ absurd (e.injective h) (by decide)))
        have hr : ∀ i : Fin 3, ∃ r ∈ Ioo (0 : ℝ) (d / 3),
            μ (frontier (Metric.thickening r ({pts i} : Set M))) = 0 :=
          fun i ↦ exists_null_frontier_thickening μ {pts i} (by linarith)
        choose r hr_mem hr_null using hr
        let B : Fin 3 → Set M := fun i ↦ Metric.ball (pts i) (r i)
        have hB_front : ∀ i : Fin 3, μ (frontier (B i)) = 0 := fun i ↦ by
          have hth : B i = Metric.thickening (r i) {pts i} := (Metric.thickening_singleton _ _).symm
          exact hth ▸ hr_null i
        have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦ by
          apply Metric.ball_disjoint_ball
          have hle : d ≤ dist (pts i) (pts j) := by
            fin_cases i <;> fin_cases j <;>
              first | exact absurd rfl hij | exact min_le_left _ _
                    | exact (min_le_right _ _).trans (min_le_left _ _)
                    | exact (min_le_right _ _).trans (min_le_right _ _)
                    | exact (min_le_left _ _).trans_eq (dist_comm _ _)
                    | exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (dist_comm _ _)
                    | exact ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (dist_comm _ _)
          linarith [(hr_mem i).2, (hr_mem j).2]
        let P : Option (Fin 3) → Set M | some i => B i | none => (⋃ i : Fin 3, B i)ᶜ
        have hP_disj : Pairwise fun o₁ o₂ ↦ Disjoint (P o₁) (P o₂) := fun o₁ o₂ h ↦ by
          cases o₁ <;> cases o₂
          · exact absurd rfl h
          · exact Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ hx₁ (Set.mem_iUnion.2 ⟨_, hx₂⟩)
          · exact Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ hx₂ (Set.mem_iUnion.2 ⟨_, hx₁⟩)
          · exact hB_disj fun hij ↦ h (congrArg some hij)
        let ξ : Finpartition (Set.univ : Set M) := Finpartition.ofErase (Finset.univ.image P)
          (Finset.supIndep_iff_pairwiseDisjoint.2 fun s hs t ht hst ↦ by
            obtain ⟨o₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
            obtain ⟨o₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
            exact hP_disj fun h ↦ hst (by rw [h])) (by
            rw [Finset.sup_id_set_eq_sUnion]; ext x
            simp only [Set.mem_univ, iff_true, Set.mem_sUnion, Finset.mem_coe, Finset.mem_image,
              Finset.mem_univ, true_and, exists_exists_eq_and]
            by_cases hx : ∃ i : Fin 3, x ∈ B i
            · exact let ⟨i, hi⟩ := hx; ⟨some i, hi⟩
            · exact ⟨none, by simpa [P] using hx⟩)
        have hξm : ∀ C ∈ ξ.parts, MeasurableSet C := fun C hC ↦ by
          obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hC).2
          cases o with
          | some i => exact Metric.isOpen_ball.measurableSet
          | none => exact (MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet).compl
        have hξbd : ∀ C ∈ ξ.parts, μ (frontier C) = 0 := fun C hC ↦ by
          obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hC).2
          cases o with
          | some i => exact hB_front i
          | none =>
            dsimp only [P]
            rw [frontier_compl,
              show (⋃ i : Fin 3, B i) = ⋃ i ∈ (Finset.univ : Finset (Fin 3)), B i by ext; simp]
            exact measure_mono_null (Finset.univ.frontier_biUnion_subset B)
              ((measure_biUnion_null_iff (Set.to_countable _)).2 fun i _ ↦ hB_front i)
        have hξcard : 3 ≤ ξ.parts.card := by
          have hB_ne : ∀ i : Fin 3, (B i).Nonempty := fun i ↦
            ⟨pts i, Metric.mem_ball_self (hr_mem i).1⟩
          have hinj : Function.Injective B := fun i j hij ↦ by
            by_contra hne
            have hd : Disjoint (B i) (B j) := hB_disj hne
            rw [hij] at hd
            exact (hB_ne j).ne_empty (Set.bot_eq_empty ▸ disjoint_self.1 hd)
          calc 3 = ((Finset.univ : Finset (Fin 3)).image B).card := by
                rw [Finset.card_image_of_injective _ hinj]; simp
            _ ≤ ξ.parts.card := Finset.card_le_card (Finset.image_subset_iff.2 fun i _ ↦ by
                rw [Finpartition.ofErase_parts, Finset.mem_erase, Finset.mem_image]
                exact ⟨(hB_ne i).ne_empty, some i, Finset.mem_univ _, rfl⟩)
        exact (EReal.coe_le_coe_iff.2 (mul_nonneg (one_div_nonneg.2 hτ.le)
          (dynamicalPartitionEntropy_nonneg (ϕ τ) ξ))).trans (hpart_le ξ hξm hξbd hξcard)
      induction hR_eq : R using EReal.rec with
      | bot =>
        rw [hR_eq] at hR_nonneg; exact absurd hR_nonneg (not_le_of_gt (EReal.bot_lt_coe 0))
      | top => exact le_top
      | coe r =>
        have hr_nn : 0 ≤ r := by rw [hR_eq] at hR_nonneg; exact EReal.coe_le_coe_iff.1 hR_nonneg
        have hks_tau : kolmogorovSinaiEntropy (ϕ τ) μ ≤ ENNReal.ofReal (τ * r) := by
          rw [kolmogorovSinaiEntropy_eq_iSup_zero_frontier_three_le (ϕ τ) μ (hErg.1 τ)]
          refine iSup₂_le fun ξ hξ ↦ ?_
          have hpart := hpart_le ξ hξ.1 hξ.2.1 hξ.2.2
          rw [hR_eq] at hpart
          have h1 : 1 / τ * dynamicalPartitionEntropy (ϕ τ) μ ξ ≤ r :=
            EReal.coe_le_coe_iff.1 hpart
          have hdyn : dynamicalPartitionEntropy (ϕ τ) μ ξ ≤ τ * r := by
            have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
            have hcancel : τ * (1 / τ * dynamicalPartitionEntropy (ϕ τ) μ ξ) =
                dynamicalPartitionEntropy (ϕ τ) μ ξ := by field_simp [hτ.ne']
            linarith
          exact ENNReal.ofReal_le_ofReal hdyn
        have habr : kolmogorovSinaiEntropy (ϕ τ) μ =
            ENNReal.ofReal τ * kolmogorovSinaiEntropy (ϕ 1) μ := by
          simpa only [abs_of_pos hτ] using kolmogorovSinaiEntropy_flow_apply ϕ μ hErg.1 τ
        have hks1 : kolmogorovSinaiEntropy (ϕ 1) μ ≤ ENNReal.ofReal r := by
          calc kolmogorovSinaiEntropy (ϕ 1) μ
              = (ENNReal.ofReal (1 / τ) * ENNReal.ofReal τ) * kolmogorovSinaiEntropy (ϕ 1) μ := by
                rw [← ENNReal.ofReal_mul (one_div_pos.2 hτ).le, one_div_mul_cancel hτ.ne',
                  ENNReal.ofReal_one, one_mul]
            _ = ENNReal.ofReal (1 / τ) * kolmogorovSinaiEntropy (ϕ τ) μ := by rw [mul_assoc, ← habr]
            _ ≤ ENNReal.ofReal (1 / τ) * ENNReal.ofReal (τ * r) := mul_le_mul_right hks_tau _
            _ = ENNReal.ofReal r := by
                rw [← ENNReal.ofReal_mul (one_div_pos.2 hτ).le]; congr 1; field_simp [hτ.ne']
        exact (EReal.coe_ennreal_strictMono.monotone hks1).trans_eq
          (by rw [EReal.coe_ennreal_ofReal, max_eq_left hr_nn])
    calc (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + (If : EReal)
        ≤ R + (If : EReal) := by gcongr
      _ = L := hR_add
  have hup1 := lemma_4_4_ball1_upper_bound hX hErg hμsing hlog f hδ
  have hle1 := lowerPressureLim_le_upperPressureLim
    (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f)
  have heq1_up :
      upperPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) =
        (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + (If : EReal) :=
    le_antisymm hup1 (hlo1.trans hle1)
  have heq1_lo :
      lowerPressureLim (fun t ε ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε f) =
        (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + (If : EReal) :=
    le_antisymm (hle1.trans hup1) hlo1
  obtain ⟨h12_up, h23_up, h12_lo, h23_lo⟩ :=
    theorem_1_1_rescaled_metric_pressure_eq X hX μ hμsing f hδ
  exact ⟨⟨heq1_up, heq1_lo⟩,
    ⟨h12_up.symm.trans heq1_up, h12_lo.symm.trans heq1_lo⟩,
    ⟨(h12_up.trans h23_up).symm.trans heq1_up, (h12_lo.trans h23_lo).symm.trans heq1_lo⟩⟩

/-- **Theorem 1.2** (explicit `ε → 0⁺` limit form): as `ε → 0⁺`, both `upperPressureAt` and
`lowerPressureAt` for `B_1^*`, `B_2^*`, and `B_3^*` converge to `h_μ(ϕ_1) + ∫ f dμ`. -/
theorem theorem_1_2_katok_tendsto [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ vectorFieldFlow I X hX t) μ)
    (hμsing : μ (singSet X) = 0)
    (hlog : Integrable (fun x ↦ Real.log ‖X x‖) μ)
    (f : C(M, ℝ)) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    let ϕ := vectorFieldFlow I X hX
    let P := (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal)
    (Tendsto (fun ε ↦ upperPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε' f) ε) (𝓝[>] 0) (𝓝 P) ∧
     Tendsto (fun ε ↦ lowerPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ t ε' f) ε) (𝓝[>] 0) (𝓝 P)) ∧
    (Tendsto (fun ε ↦ upperPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε' f) ε) (𝓝[>] 0) (𝓝 P) ∧
     Tendsto (fun ε ↦ lowerPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall2 X ϕ) μ δ t ε' f) ε) (𝓝[>] 0) (𝓝 P)) ∧
    (Tendsto (fun ε ↦ upperPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall3 X ϕ) μ δ t ε' f) ε) (𝓝[>] 0) (𝓝 P) ∧
     Tendsto (fun ε ↦ lowerPressureAt
        (fun t ε' ↦ rescaledMetricSumInf X ϕ (rescaledBall3 X ϕ) μ δ t ε' f) ε)
       (𝓝[>] 0) (𝓝 P)) := by
  obtain ⟨⟨h1u, h1l⟩, -, -⟩ := theorem_1_2_katok_formula X hX μ hErg hμsing hlog f hδ
  obtain ⟨⟨ht1u, ht2u, ht3u⟩, ⟨ht1l, ht2l, ht3l⟩⟩ :=
    theorem_1_1_rescaled_metric_pressure_tendsto X hX μ hμsing f hδ
  rw [h1u] at ht1u ht2u ht3u
  rw [h1l] at ht1l ht2l ht3l
  exact ⟨⟨ht1u, ht1l⟩, ⟨ht2u, ht2l⟩, ⟨ht3u, ht3l⟩⟩

/-- **Theorem 1.2 (rescaled metric pressure equality, `main.tex` lines 184–186)**: For a `C¹` vector
field `X` on a compact boundaryless smooth Riemannian manifold `M`, a `ϕ`-ergodic invariant Borel
probability measure `μ` with `μ (singSet X) = 0` and `log ‖X ·‖ ∈ L¹(μ)`, and any `f : C(M, ℝ)`:
`P_μ^*(X, f) = h_μ(ϕ_1) + ∫ f dμ`. -/
theorem theorem_1_2_rescaledMetricPressure_eq [MeasurableSpace M] [BorelSpace M]
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ vectorFieldFlow I X hX t) μ)
    (hμsing : μ (singSet X) = 0)
    (hlog : Integrable (fun x ↦ Real.log ‖X x‖) μ)
    (f : C(M, ℝ)) :
    rescaledMetricPressure X (vectorFieldFlow I X hX) μ f =
      (kolmogorovSinaiEntropy (vectorFieldFlow I X hX 1) μ).toEReal +
        ((∫ x, f x ∂μ : ℝ) : EReal) := by
  rw [rescaledMetricPressure_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun δ hδ ↦ ?_
    exact (theorem_1_2_katok_formula X hX μ hErg hμsing hlog f hδ).1.1.le
  · have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have heq := (theorem_1_2_katok_formula X hX μ hErg hμsing hlog f hhalf).1.1
    exact heq.ge.trans (le_biSup (fun δ ↦ upperPressureLim
      (fun t ε ↦ rescaledMetricSumInf X (vectorFieldFlow I X hX)
        (rescaledBall1 X (vectorFieldFlow I X hX)) μ δ t ε f)) hhalf)

end RescaledMetricPressure

end Papers.arxiv_2510_27216
