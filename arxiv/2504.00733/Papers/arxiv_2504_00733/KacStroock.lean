module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00733.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.CompactOpen

/-!
# Moment Bounds for Kac–Stroock Kernels and Rectangular Increments

Formalization of Section 3.2 of `arXiv:2504.00733`:

1. **Local-to-global rectangular increment moments (Lemma 3.1)**: extending $L^m(P)$ rectangular
   increment bounds from small dyadic rectangles $0 < s < t < 2s$ to all $0 \leq s \leq t \leq T$
   (`rectIncrement_moment_le_of_local_process` and `rectIncrement_moment_le_of_local`).
2. **Density extension of kernel moment bounds (Lemma 3.2)**: extending uniform $L^m(P)$ moment
   estimates for stochastic integral approximations from simple functions to sequences in
   $L^{2q}([0, T])$ (`integral_kernel_moment_le_of_simpleFunc`).
3. **Multiparameter Poisson alternating-parity expectation bound**: bounding
   $|\mathbb{E}[(-1)^{\sum_{j=1}^m N(u^j)}]|$ on $(s, t]^m$ in terms of coordinate spacings
   (`multiparameterPoisson_alternating_parity_le`).
4. **Kac–Stroock kernel moment bounds (Propositions 3.2 & 3.3)**: verifying the uniform $L^m(P)$
   moment condition in $L^{2q}([0, T])$ for $d \geq 1, q > 1$
   (`kacStroockKernel_integral_moment_le`) and in $L^2([0, T])$ for $d = 1, q = 1$
   (`kacStroockKernel_integral_moment_le_one_dim`).

## Main declarations

* `Papers.arxiv_2504_00733.clampToBox`, `Papers.arxiv_2504_00733.extendBoxPath`,
  `Papers.arxiv_2504_00733.localToGlobalMomentConst`,
  `Papers.arxiv_2504_00733.rectIncrement_moment_le_of_local_process`,
  `Papers.arxiv_2504_00733.rectIncrement_moment_le_of_local`.
* `Papers.arxiv_2504_00733.integral_kernel_moment_le_of_dense`,
  `Papers.arxiv_2504_00733.integral_kernel_moment_le_of_simpleFunc`.
* `Papers.arxiv_2504_00733.multiparameterPoisson_alternating_parity_le`.
* `Papers.arxiv_2504_00733.kacStroockKernel_integral_moment_le`,
  `Papers.arxiv_2504_00733.kacStroockKernel_integral_moment_le_one_dim`.

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Lemma 3.1 (, lines 441–447):
    `rectIncrement_moment_le_of_local_process`, `rectIncrement_moment_le_of_local`.
  * Lemma 3.2 (, lines 449–490):
    `integral_kernel_moment_le_of_simpleFunc`.
  * Proposition 3.2 (lines 494–587): `multiparameterPoisson_alternating_parity_le`,
    `kacStroockKernel_integral_moment_le`.
  * Proposition 3.3 (lines 593–636): `kacStroockKernel_integral_moment_le_one_dim`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00733

/-! ### 1. Local-to-Global Rectangular Increment Moments (Lemma 3.1) -/

section LocalToGlobal

variable {d : ℕ}

/-- Coordinate-wise clamping of a point $x \in \mathbb{R}^d$ into $[0, T]$ for $0 \leq T$. -/
def clampToBox {T : Fin d → ℝ} (hT : 0 ≤ T) (x : Fin d → ℝ) : paramBox T :=
  ⟨fun i ↦ max 0 (min (T i) (x i)), mem_paramBox_iff.mpr fun i ↦
    ⟨le_max_left _ _, max_le (hT i) (min_le_left _ _)⟩⟩

/-- Continuous extension of $f \in C([0, T], \mathbb{R})$ to $\mathbb{R}^d$ via coordinate
clamping. -/
def extendBoxPath {T : Fin d → ℝ} (hT : 0 ≤ T) (f : C(paramBox T, ℝ)) (x : Fin d → ℝ) : ℝ :=
  f (clampToBox hT x)

/-- `extendBoxPath` agrees with `f` on `paramBox T`. -/
theorem extendBoxPath_eq_of_mem {T : Fin d → ℝ} (hT : 0 ≤ T) (f : C(paramBox T, ℝ))
    {x : Fin d → ℝ} (hx : x ∈ paramBox T) :
    extendBoxPath hT f x = f ⟨x, hx⟩ := by
  simp only [extendBoxPath, clampToBox]
  congr 1
  ext i
  obtain ⟨h0, h1⟩ := mem_paramBox_iff.mp hx i
  simp [min_eq_right h1, max_eq_right h0]

/-- `extendBoxPath hT f` is continuous on $\mathbb{R}^d$. -/
theorem continuous_extendBoxPath {T : Fin d → ℝ} (hT : 0 ≤ T) (f : C(paramBox T, ℝ)) :
    Continuous (extendBoxPath hT f) := by
  refine f.continuous.comp (Continuous.subtype_mk ?_ _)
  exact continuous_pi fun i ↦ continuous_const.max (continuous_const.min (continuous_apply i))

/-- Evaluation of `extendBoxPath hT (Z ω)` at any $x \in \mathbb{R}^d$ is Borel-measurable when
$Z : \Omega \to C([0, T], \mathbb{R})$ is Borel-measurable. -/
theorem measurable_extendBoxPath {Ω : Type*} [MeasurableSpace Ω] {T : Fin d → ℝ}
    (hT : 0 ≤ T) {Z : Ω → C(paramBox T, ℝ)}
    (hZ : @Measurable Ω C(paramBox T, ℝ) _ (borel _) Z) (x : Fin d → ℝ) :
    Measurable (fun ω ↦ extendBoxPath hT (Z ω) x) := by
  have heval : Continuous (fun f : C(paramBox T, ℝ) ↦ f (clampToBox hT x)) :=
    (continuous_apply (clampToBox hT x)).comp continuous_coeFun
  exact heval.borel_measurable.comp hZ

/-- Telescoping of `rectIncrement` along a single coordinate `i₀`. -/
theorem rectIncrement_update_add (X : (Fin d → ℝ) → ℝ) (s t : Fin d → ℝ)
    (i₀ : Fin d) (u v w : ℝ) :
    rectIncrement X (Function.update s i₀ u) (Function.update t i₀ w) =
      rectIncrement X (Function.update s i₀ u) (Function.update t i₀ v) +
        rectIncrement X (Function.update s i₀ v) (Function.update t i₀ w) := by
  rw [rectIncrement_def, rectIncrement_def, rectIncrement_def, ← Finset.sum_add_distrib]
  have hsplit (f : Finset (Fin d) → ℝ) :
      ∑ J : Finset (Fin d), f J =
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin d) ↦ i₀ ∉ J),
          (f J + f (insert i₀ J)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun J : Finset (Fin d) ↦ i₀ ∉ J) f, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (s := Finset.univ.filter (fun J : Finset (Fin d) ↦ ¬i₀ ∉ J))
      (t := Finset.univ.filter (fun J : Finset (Fin d) ↦ i₀ ∉ J))
      (fun J _ ↦ J.erase i₀) (fun J _ ↦ ?_) (fun J₁ hJ₁ J₂ hJ₂ h_eq ↦ ?_)
      (fun J hJ ↦ ?_) (fun J hJ ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i₀ J⟩
    · have h1 : i₀ ∈ J₁ := not_not.mp (Finset.mem_filter.mp hJ₁).2
      have h2 : i₀ ∈ J₂ := not_not.mp (Finset.mem_filter.mp hJ₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, h_eq]
    · have h1 : i₀ ∉ J := (Finset.mem_filter.mp hJ).2
      exact ⟨insert i₀ J, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_not.mpr (Finset.mem_insert_self i₀ J)⟩, Finset.erase_insert h1⟩
    · have h1 : i₀ ∈ J := not_not.mp (Finset.mem_filter.mp hJ).2
      rw [Finset.insert_erase h1]
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJ' : i₀ ∉ J := (Finset.mem_filter.mp hJ).2
  have hc1 : rectCorner (Function.update s i₀ u) (Function.update t i₀ w) J =
      rectCorner (Function.update s i₀ v) (Function.update t i₀ w) J := by
    ext j; by_cases hj : j = i₀ <;> simp [hj, hJ']
  have hc2 : rectCorner (Function.update s i₀ u) (Function.update t i₀ w) (insert i₀ J) =
      rectCorner (Function.update s i₀ u) (Function.update t i₀ v) (insert i₀ J) := by
    ext j; by_cases hj : j = i₀ <;> simp [hj]
  have hc3 : rectCorner (Function.update s i₀ u) (Function.update t i₀ v) J =
      rectCorner (Function.update s i₀ v) (Function.update t i₀ w) (insert i₀ J) := by
    ext j; by_cases hj : j = i₀ <;> simp [hj, hJ']
  rw [hc1, hc2, hc3, Finset.card_insert_of_notMem hJ', pow_succ]
  ring

/-- Universal multiplier $\tilde{C}(d, m, \delta) =
\prod_{i=1}^d \left(\frac{2^{\delta_i}}{1 - 2^{-\delta_i}}\right)^m$ in Lemma 3.1. -/
def localToGlobalMomentConst (m : ℕ) (δ : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, ((2 : ℝ) ^ δ i / (1 - (2 : ℝ) ^ (-δ i))) ^ m

/-- Positivity of `localToGlobalMomentConst` when $0 < \delta_i < 1$. -/
theorem localToGlobalMomentConst_pos (m : ℕ) {δ : Fin d → ℝ}
    (hδ : ∀ i : Fin d, 0 < δ i ∧ δ i < 1) :
    0 < localToGlobalMomentConst m δ := by
  refine Finset.prod_pos fun i _ ↦ pow_pos (div_pos (by positivity) ?_) m
  have hlt : (2 : ℝ) ^ (-δ i) < (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr (hδ i).1)
  rw [Real.rpow_zero] at hlt
  linarith

private lemma measurable_rectIncrement_of_meas {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → (Fin d → ℝ) → ℝ} (hX : ∀ t : Fin d → ℝ, Measurable (fun ω ↦ X ω t))
    (s t : Fin d → ℝ) :
    Measurable (fun ω ↦ rectIncrement (X ω) s t) := by
  simp only [rectIncrement_def]
  exact Finset.measurable_sum _ fun J _ ↦ (hX _).const_mul _

private lemma continuous_rectIncrement_of_cont {X : (Fin d → ℝ) → ℝ}
    (hX : Continuous X) (s : Fin d → ℝ) :
    Continuous (fun t ↦ rectIncrement X s t) := by
  simp only [rectIncrement_def]
  have hsum : ∀ s' : Finset (Finset (Fin d)),
      Continuous (fun t : Fin d → ℝ ↦
        ∑ J ∈ s', (-1 : ℝ) ^ J.card * X (rectCorner s t J)) := by
    intro s'
    refine Finset.induction_on s' (by simp only [Finset.sum_empty]; exact continuous_const)
      fun a s' ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    refine (continuous_const.mul (hX.comp (continuous_pi fun i ↦ ?_))).add ih
    by_cases hi : i ∈ a
    · have hfn : (fun t : Fin d → ℝ ↦ rectCorner s t a i) = fun _ ↦ s i := by
        ext t; simp [hi]
      rw [hfn]; exact continuous_const
    · have hfn : (fun t : Fin d → ℝ ↦ rectCorner s t a i) = fun t ↦ t i := by
        ext t; simp [hi]
      rw [hfn]; exact continuous_apply i
  exact hsum Finset.univ

private lemma continuous_rectIncrement_left_of_cont {X : (Fin d → ℝ) → ℝ}
    (hX : Continuous X) (t : Fin d → ℝ) :
    Continuous (fun s ↦ rectIncrement X s t) := by
  simp only [rectIncrement_def]
  have hsum : ∀ s' : Finset (Finset (Fin d)),
      Continuous (fun s : Fin d → ℝ ↦
        ∑ J ∈ s', (-1 : ℝ) ^ J.card * X (rectCorner s t J)) := by
    intro s'
    refine Finset.induction_on s' (by simp only [Finset.sum_empty]; exact continuous_const)
      fun a s' ha ih ↦ ?_
    simp only [Finset.sum_insert ha]
    refine (continuous_const.mul (hX.comp (continuous_pi fun i ↦ ?_))).add ih
    by_cases hi : i ∈ a
    · have hfn : (fun s : Fin d → ℝ ↦ rectCorner s t a i) = fun s ↦ s i := by
        ext s; simp [hi]
      rw [hfn]; exact continuous_apply i
    · have hfn : (fun s : Fin d → ℝ ↦ rectCorner s t a i) = fun _ ↦ t i := by
        ext s; simp [hi]
      rw [hfn]; exact continuous_const
  exact hsum Finset.univ

private lemma lintegral_ofReal_pow_le_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {f : Ω → ℝ} (hint : Integrable (fun ω ↦ |f ω| ^ m) P)
    {B : ℝ} (hle : ∫ ω, |f ω| ^ m ∂P ≤ B) :
    (∫⁻ ω, ENNReal.ofReal (|f ω| ^ m) ∂P) ≤ ENNReal.ofReal B := by
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ |f ω| ^ m := Filter.Eventually.of_forall fun _ ↦ by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  exact ENNReal.ofReal_le_ofReal hle

private lemma integrable_and_integral_le_of_lintegral_ofReal_pow_le
    {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hle : (∫⁻ ω, ENNReal.ofReal (|f ω| ^ m) ∂P) ≤ ENNReal.ofReal B) :
    Integrable (fun ω ↦ |f ω| ^ m) P ∧ ∫ ω, |f ω| ^ m ∂P ≤ B := by
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ |f ω| ^ m := Filter.Eventually.of_forall fun _ ↦ by positivity
  have hmeas : AEStronglyMeasurable (fun ω ↦ |f ω| ^ m) P :=
    (hf.norm.pow_const m).aestronglyMeasurable
  have hfin : (∫⁻ ω, ENNReal.ofReal (|f ω| ^ m) ∂P) < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · have habs : ∀ ω : Ω, |(|f ω| ^ m)| = |f ω| ^ m := fun ω ↦ abs_of_nonneg (by positivity)
    change (∫⁻ ω, ‖|f ω| ^ m‖ₑ ∂P) < ⊤
    simp_rw [Real.eNorm_eq_ofReal_abs, habs]
    exact hfin
  · rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
    exact ENNReal.toReal_le_of_le_ofReal hB hle

private lemma lintegral_ofReal_pow_eq_eLpNorm_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) {m : ℕ} (hm : 1 ≤ m) :
    (∫⁻ ω, ENNReal.ofReal (|f ω| ^ m) ∂P) = eLpNorm f m P ^ m := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmtop : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmtop hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    ENNReal.rpow_one]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _), ENNReal.rpow_natCast]

private lemma rectIncrement_lintegral_le_closed_double {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Fin d → ℝ} {X : Ω → (Fin d → ℝ) → ℝ}
    (hX_cont : ∀ ω : Ω, Continuous (X ω))
    (hX_meas : ∀ t : Fin d → ℝ, Measurable (fun ω ↦ X ω t))
    {m : ℕ} (hm : 1 ≤ m) {δ : Fin d → ℝ} (hδ : ∀ i : Fin d, 0 < δ i ∧ δ i < 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hloc : ∀ s t : Fin d → ℝ,
      (∀ i : Fin d, 0 < s i ∧ s i < t i ∧ t i < 2 * s i) → t ≤ T →
      (∫⁻ ω, ENNReal.ofReal (|rectIncrement (X ω) s t| ^ m) ∂P) ≤
        ENNReal.ofReal (C * ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i)))
    {s t : Fin d → ℝ}
    (hst : ∀ i : Fin d, 0 < s i ∧ s i ≤ t i ∧ t i ≤ 2 * s i) (htT : t ≤ T) :
    (∫⁻ ω, ENNReal.ofReal (|rectIncrement (X ω) s t| ^ m) ∂P) ≤
      ENNReal.ofReal (C * ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i)) := by
  by_cases heq : ∃ i : Fin d, s i = t i
  · obtain ⟨i₀, hi₀⟩ := heq
    have hzero : ∀ ω : Ω, rectIncrement (X ω) s t = 0 := fun ω ↦
      rectIncrement_eq_zero_of_coord_eq (X ω) hi₀
    have hm0 : m ≠ 0 := by omega
    simp [hzero, hm0]
  · push Not at heq
    have hstrict : ∀ i : Fin d, s i < t i := fun i ↦ lt_of_le_of_ne (hst i).2.1 (heq i)
    let tk : ℕ → Fin d → ℝ := fun k i ↦ s i + ((k : ℝ) + 1) / ((k : ℝ) + 2) * (t i - s i)
    have htk_lt : ∀ k : ℕ, ∀ i : Fin d, 0 < s i ∧ s i < tk k i ∧ tk k i < 2 * s i := by
      intro k i
      have hfrac_pos : (0 : ℝ) < ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
      have hfrac_lt : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hdiff_pos : 0 < t i - s i := sub_pos.mpr (hstrict i)
      refine ⟨(hst i).1, ?_, ?_⟩
      · dsimp only [tk]; nlinarith
      · dsimp only [tk]; have := (hst i).2.2; nlinarith
    have htk_le_T : ∀ k : ℕ, tk k ≤ T := by
      intro k i
      have hfrac_le : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hdiff_nonneg : 0 ≤ t i - s i := sub_nonneg.mpr (hst i).2.1
      dsimp only [tk]; have := htT i; nlinarith
    have htk_tendsto : Tendsto tk atTop (𝓝 t) := by
      rw [tendsto_pi_nhds]
      intro i
      have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        have hshift : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have h0 : Tendsto ((fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ (· + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          refine h0.congr fun k ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hshift
        rw [sub_zero] at h1
        refine h1.congr fun k ↦ ?_
        have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
      have hmul : Tendsto (fun k : ℕ ↦ s i + ((k : ℝ) + 1) / ((k : ℝ) + 2) * (t i - s i))
          atTop (𝓝 (s i + 1 * (t i - s i))) :=
        Tendsto.add tendsto_const_nhds (Tendsto.mul hlim tendsto_const_nhds)
      have heq_t : s i + 1 * (t i - s i) = t i := by ring
      rwa [heq_t] at hmul
    have hlim_pt : ∀ ω : Ω,
        Tendsto (fun k : ℕ ↦ ENNReal.ofReal (|rectIncrement (X ω) s (tk k)| ^ m))
          atTop (𝓝 (ENNReal.ofReal (|rectIncrement (X ω) s t| ^ m))) := fun ω ↦
      ENNReal.tendsto_ofReal
        (((continuous_rectIncrement_of_cont (hX_cont ω) s).continuousAt.tendsto.comp
          htk_tendsto).abs.pow m)
    have hmeas_k : ∀ k : ℕ,
        Measurable (fun ω ↦ ENNReal.ofReal (|rectIncrement (X ω) s (tk k)| ^ m)) := fun k ↦
      ENNReal.measurable_ofReal.comp
        ((measurable_rectIncrement_of_meas hX_meas s (tk k)).norm.pow_const m)
    have hfatou := lintegral_liminf_le (μ := P) (u := atTop) hmeas_k
    have heq_lim :
        (fun ω ↦ liminf (fun k ↦ ENNReal.ofReal (|rectIncrement (X ω) s (tk k)| ^ m)) atTop) =
        fun ω ↦ ENNReal.ofReal (|rectIncrement (X ω) s t| ^ m) := by
      ext ω; exact (hlim_pt ω).liminf_eq
    rw [heq_lim] at hfatou
    have hbound_k : ∀ k : ℕ,
        (∫⁻ ω, ENNReal.ofReal (|rectIncrement (X ω) s (tk k)| ^ m) ∂P) ≤
          ENNReal.ofReal (C * ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i)) := by
      intro k
      refine (hloc s (tk k) (htk_lt k) (htk_le_T k)).trans ?_
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC)
      refine Finset.prod_le_prod₀
        (fun i _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (htk_lt k i).2.1.le) _) fun i _ ↦ ?_
      have hfrac_le : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hdiff_nonneg : 0 ≤ t i - s i := sub_nonneg.mpr (hst i).2.1
      have hsub_le : tk k i - s i ≤ t i - s i := by dsimp only [tk]; nlinarith
      exact Real.rpow_le_rpow (sub_nonneg.mpr (htk_lt k i).2.1.le) hsub_le
        (mul_nonneg (Nat.cast_nonneg m) (hδ i).1.le)
    exact hfatou.trans (liminf_le_of_le
      ⟨(0 : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ bot_le⟩
      fun _ hb ↦ by
        obtain ⟨k, hk⟩ := hb.exists
        exact hk.trans (hbound_k k))

private lemma geom_rpow_sum_le {δ : ℝ} (hδ0 : 0 < δ) {N : ℕ} :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-δ)) ^ j ≤ 1 / (1 - (2 : ℝ) ^ (-δ)) := by
  have hr_nonneg : 0 ≤ (2 : ℝ) ^ (-δ) := by positivity
  have hr_lt : (2 : ℝ) ^ (-δ) < 1 := by
    have hlt : (2 : ℝ) ^ (-δ) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hδ0)
    simpa using hlt
  have hne1 : (2 : ℝ) ^ (-δ) - 1 ≠ 0 := sub_ne_zero.mpr hr_lt.ne
  have hne2 : 1 - (2 : ℝ) ^ (-δ) ≠ 0 := sub_ne_zero.mpr hr_lt.ne.symm
  rw [geom_sum_eq hr_lt.ne]
  have heq : (((2 : ℝ) ^ (-δ)) ^ N - 1) / ((2 : ℝ) ^ (-δ) - 1) =
      (1 - ((2 : ℝ) ^ (-δ)) ^ N) / (1 - (2 : ℝ) ^ (-δ)) := by
    field_simp; ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nonneg N]) (by linarith)

private lemma two_inv_pow_rpow {δ : ℝ} {k : ℕ} :
    ((2 : ℝ)⁻¹ ^ k) ^ δ = ((2 : ℝ) ^ (-δ)) ^ k := by
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) k, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) k, ← Real.rpow_mul (by positivity),
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by norm_num)]
  congr 1
  ring

private lemma eLpNorm_sum_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    {m : ℕ} (hm : 1 ≤ m) {A δ K Δ : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (w : ι → ℝ) (hw_nonneg : ∀ i ∈ s, 0 ≤ w i)
    (hterm : ∀ i ∈ s, eLpNorm (f i) m P ≤ ENNReal.ofReal (A ^ ((1 : ℝ) / m) * w i ^ δ))
    (hsum : ∑ i ∈ s, w i ^ δ ≤ K * Δ ^ δ) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) m P ^ m ≤
      ENNReal.ofReal ((K ^ m * A) * Δ ^ (δ * (m : ℝ))) := by
  have hm1 : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := Nat.one_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsum_fn : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by ext ω; simp
  rw [hsum_fn]
  have hmink : eLpNorm (∑ i ∈ s, f i) m P ≤ ∑ i ∈ s, eLpNorm (f i) m P := eLpNorm_sum_le hm1
  have hsum_le : ∑ i ∈ s, eLpNorm (f i) m P ≤
      ENNReal.ofReal (A ^ ((1 : ℝ) / m) * (K * Δ ^ δ)) := by
    calc ∑ i ∈ s, eLpNorm (f i) m P
        ≤ ∑ i ∈ s, ENNReal.ofReal (A ^ ((1 : ℝ) / m) * w i ^ δ) := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ i ∈ s, A ^ ((1 : ℝ) / m) * w i ^ δ) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i hi ↦
            mul_nonneg (by positivity) (Real.rpow_nonneg (hw_nonneg i hi) _)]
      _ ≤ ENNReal.ofReal (A ^ ((1 : ℝ) / m) * (K * Δ ^ δ)) := by
          rw [← Finset.mul_sum]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum (by positivity))
  refine (pow_le_pow_left' (hmink.trans hsum_le) m).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (A ^ ((1 : ℝ) / m)) m,
    ← Real.rpow_mul hA, one_div_mul_cancel hm_pos.ne', Real.rpow_one,
    ← Real.rpow_natCast (Δ ^ δ) m, ← Real.rpow_mul hΔ]
  ring

private lemma rectIncrement_eLpNorm_pair_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Fin d → ℝ} {X : Ω → (Fin d → ℝ) → ℝ}
    (hX_meas : ∀ t : Fin d → ℝ, Measurable (fun ω ↦ X ω t))
    {m : ℕ} (hm : 1 ≤ m) {δ : Fin d → ℝ} {A : ℝ} (hA : 0 ≤ A) (i₀ : Fin d)
    {s t : Fin d → ℝ} (hstT : ∀ i : Fin d, 0 ≤ s i ∧ s i ≤ t i ∧ t i ≤ T i)
    (hprev : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 2 * u → v ≤ T i₀ →
      (∫⁻ ω, ENNReal.ofReal
        (|rectIncrement (X ω) (Function.update s i₀ u) (Function.update t i₀ v)| ^ m) ∂P) ≤
        ENNReal.ofReal (A * ∏ i : Fin d,
          (Function.update t i₀ v i - Function.update s i₀ u i) ^ ((m : ℝ) * δ i)))
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv2u : v ≤ 2 * u) (hvT : v ≤ T i₀) :
    eLpNorm (fun ω ↦ rectIncrement (X ω) (Function.update s i₀ u) (Function.update t i₀ v)) m P ≤
      ENNReal.ofReal ((A * ∏ i ∈ Finset.univ.erase i₀, (t i - s i) ^ ((m : ℝ) * δ i)) ^
        ((1 : ℝ) / m) * (v - u) ^ δ i₀) := by
  let P_rest := ∏ i ∈ Finset.univ.erase i₀, (t i - s i) ^ ((m : ℝ) * δ i)
  have hP_rest_nonneg : 0 ≤ P_rest :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (hstT i).2.1) _
  have hprev_r := hprev u v hu huv hv2u hvT
  have hprod_split : ∏ i : Fin d,
      (Function.update t i₀ v i - Function.update s i₀ u i) ^ ((m : ℝ) * δ i) =
      (v - u) ^ ((m : ℝ) * δ i₀) * P_rest := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1]
  rw [hprod_split, lintegral_ofReal_pow_eq_eLpNorm_pow
    (measurable_rectIncrement_of_meas hX_meas _ _) hm] at hprev_r
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1m_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hrpow := ENNReal.rpow_le_rpow hprev_r h1m_nonneg
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    mul_one_div_cancel hm_pos.ne', ENNReal.rpow_one] at hrpow
  refine hrpow.trans ?_
  have hassoc : A * ((v - u) ^ ((m : ℝ) * δ i₀) * P_rest) =
      (A * P_rest) * (v - u) ^ ((m : ℝ) * δ i₀) := by ring
  have hnonneg_base : 0 ≤ (A * P_rest) * (v - u) ^ ((m : ℝ) * δ i₀) :=
    mul_nonneg (mul_nonneg hA hP_rest_nonneg) (Real.rpow_nonneg (sub_nonneg.mpr huv) _)
  rw [hassoc, ENNReal.ofReal_rpow_of_nonneg hnonneg_base h1m_nonneg,
    Real.mul_rpow (mul_nonneg hA hP_rest_nonneg) (Real.rpow_nonneg (sub_nonneg.mpr huv) _),
    ← Real.rpow_mul (sub_nonneg.mpr huv),
    mul_comm (m : ℝ) (δ i₀), mul_assoc, mul_one_div_cancel hm_pos.ne', mul_one]

private lemma rectIncrement_lintegral_step_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Fin d → ℝ} {X : Ω → (Fin d → ℝ) → ℝ}
    (hX_meas : ∀ t : Fin d → ℝ, Measurable (fun ω ↦ X ω t))
    {m : ℕ} (hm : 1 ≤ m) {δ : Fin d → ℝ} (hδ : ∀ i : Fin d, 0 < δ i ∧ δ i < 1)
    {A : ℝ} (hA : 0 ≤ A) (i₀ : Fin d)
    {s t : Fin d → ℝ} (hstT : ∀ i : Fin d, 0 ≤ s i ∧ s i ≤ t i ∧ t i ≤ T i)
    (hprev : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 2 * u → v ≤ T i₀ →
      (∫⁻ ω, ENNReal.ofReal
        (|rectIncrement (X ω) (Function.update s i₀ u) (Function.update t i₀ v)| ^ m) ∂P) ≤
        ENNReal.ofReal (A * ∏ i : Fin d,
          (Function.update t i₀ v i - Function.update s i₀ u i) ^ ((m : ℝ) * δ i)))
    (hs0 : 0 < s i₀) (h2 : 2 * s i₀ < t i₀) :
    (∫⁻ ω, ENNReal.ofReal (|rectIncrement (X ω) s t| ^ m) ∂P) ≤
      ENNReal.ofReal ((((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) ^ m * A) *
        ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i)) := by
  let a := s i₀
  let b := t i₀
  have hba_nonneg : 0 ≤ b - a := by linarith
  have hexists : ∃ N : ℕ, b ≤ (2 : ℝ) ^ (N + 1) * a := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (b / a) (by norm_num : (1 : ℝ) < 2)
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hs0] at hN
    have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
    nlinarith
  let N := Nat.find hexists
  have hN_spec : b ≤ (2 : ℝ) ^ (N + 1) * a := Nat.find_spec hexists
  have hN_pos : 1 ≤ N := by
    by_contra hN0
    have hN_eq : N = 0 := by omega
    have h0 := hN_spec; rw [hN_eq] at h0; norm_num at h0; linarith
  have hN_min : (2 : ℝ) ^ N * a < b := by
    by_contra hle; push Not at hle
    have hspec' : b ≤ (2 : ℝ) ^ (N - 1 + 1) * a := by
      have : N - 1 + 1 = N := by omega
      rw [this]; exact hle
    exact Nat.find_min hexists (by omega) hspec'
  obtain ⟨x, hx_def⟩ : ∃ x : ℕ → ℝ, ∀ r, x r = min ((2 : ℝ) ^ r * a) b := ⟨_, fun _ ↦ rfl⟩
  have hx_step : ∀ r : ℕ, 0 < x r ∧ x r ≤ x (r + 1) ∧ x (r + 1) ≤ 2 * x r ∧ x (r + 1) ≤ T i₀ := by
    intro r
    rw [hx_def r, hx_def (r + 1)]
    refine ⟨lt_min (by positivity) (by linarith),
      le_min (min_le_of_left_le (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)) hs0.le)) (min_le_right _ _),
      ?_, (min_le_right _ _).trans (hstT i₀).2.2⟩
    rcases le_total ((2 : ℝ) ^ r * a) b with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by rw [pow_succ']; ring_nf; exact le_rfl)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by linarith)
  have htele : ∀ ω : Ω, rectIncrement (X ω) s t =
      ∑ r ∈ Finset.range (N + 1),
        rectIncrement (X ω) (Function.update s i₀ (x r)) (Function.update t i₀ (x (r + 1))) := by
    intro ω
    have hx0 : x 0 = a := by rw [hx_def 0]; simp only [pow_zero, one_mul, min_eq_left_iff]; linarith
    have hxN1 : x (N + 1) = b := by rw [hx_def (N + 1)]; exact min_eq_right hN_spec
    have hgen : ∀ K : ℕ,
        rectIncrement (X ω) (Function.update s i₀ (x 0)) (Function.update t i₀ (x K)) =
          ∑ r ∈ Finset.range K,
            rectIncrement (X ω) (Function.update s i₀ (x r))
              (Function.update t i₀ (x (r + 1))) := by
      intro K
      induction K with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact @rectIncrement_eq_zero_of_coord_eq d (X ω) _ _ i₀ (by simp)
      | succ K ih =>
        rw [Finset.sum_range_succ, ← ih]
        exact rectIncrement_update_add (X ω) s t i₀ (x 0) (x K) (x (K + 1))
    have h := hgen (N + 1)
    rwa [hx0, hxN1, Function.update_eq_self, Function.update_eq_self] at h
  have hba_lower : (2 : ℝ) ^ (N - 1) * a ≤ b - a := by
    have h2N : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hsum_rpow : ∑ r ∈ Finset.range (N + 1), (x (r + 1) - x r) ^ δ i₀ ≤
      ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) * (b - a) ^ δ i₀ := by
    have hdiff_bound : ∀ r ∈ Finset.range (N + 1),
        x (r + 1) - x r ≤ 2 * ((2 : ℝ)⁻¹ ^ (N - r)) * (b - a) := by
      intro r hr
      have hr_le_N : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [hx_def (r + 1), hx_def r]
      have hxr1 : min ((2 : ℝ) ^ (r + 1) * a) b ≤ (2 : ℝ) ^ (r + 1) * a := min_le_left _ _
      have hxr : min ((2 : ℝ) ^ r * a) b = (2 : ℝ) ^ r * a := min_eq_left
        ((mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hr_le_N) hs0.le).trans hN_min.le)
      have hsub : min ((2 : ℝ) ^ (r + 1) * a) b - min ((2 : ℝ) ^ r * a) b ≤ (2 : ℝ) ^ r * a := by
        rw [hxr]
        have hxr1' : min ((2 : ℝ) ^ (r + 1) * a) b ≤ (2 : ℝ) ^ r * a + (2 : ℝ) ^ r * a := by
          calc min ((2 : ℝ) ^ (r + 1) * a) b ≤ (2 : ℝ) ^ (r + 1) * a := hxr1
            _ = (2 : ℝ) ^ r * a + (2 : ℝ) ^ r * a := by rw [pow_succ']; ring
        linarith
      have hpow_rel : (2 : ℝ) ^ r = 2 * ((2 : ℝ)⁻¹ ^ (N - r)) * (2 : ℝ) ^ (N - 1) := by
        have h1 : (2 : ℝ) ^ r * (2 : ℝ) ^ (N - r) = (2 : ℝ) ^ N := by rw [← pow_add]; congr 1; omega
        have h2 : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
        have hne : (2 : ℝ) ^ (N - r) ≠ 0 := by positivity
        rw [inv_pow]; field_simp; linarith
      calc min ((2 : ℝ) ^ (r + 1) * a) b - min ((2 : ℝ) ^ r * a) b ≤ (2 : ℝ) ^ r * a := hsub
        _ = 2 * ((2 : ℝ)⁻¹ ^ (N - r)) * ((2 : ℝ) ^ (N - 1) * a) := by rw [hpow_rel]; ring
        _ ≤ 2 * ((2 : ℝ)⁻¹ ^ (N - r)) * (b - a) := by gcongr
    have h2d_nonneg : 0 ≤ (2 : ℝ) ^ δ i₀ := Real.rpow_nonneg (by norm_num) _
    have hba_rpow_nonneg : 0 ≤ (b - a) ^ δ i₀ := Real.rpow_nonneg hba_nonneg _
    calc ∑ r ∈ Finset.range (N + 1), (x (r + 1) - x r) ^ δ i₀
        ≤ ∑ r ∈ Finset.range (N + 1), (2 * ((2 : ℝ)⁻¹ ^ (N - r)) * (b - a)) ^ δ i₀ :=
          Finset.sum_le_sum fun r hr ↦ Real.rpow_le_rpow (sub_nonneg.mpr (hx_step r).2.1)
            (hdiff_bound r hr) (hδ i₀).1.le
      _ = (2 : ℝ) ^ δ i₀ * (b - a) ^ δ i₀ *
            ∑ r ∈ Finset.range (N + 1), ((2 : ℝ) ^ (-δ i₀)) ^ (N - r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Real.mul_rpow (by positivity) hba_nonneg,
            Real.mul_rpow (by norm_num) (by positivity), two_inv_pow_rpow]
          ring
      _ = (2 : ℝ) ^ δ i₀ * (b - a) ^ δ i₀ *
            ∑ j ∈ Finset.range (N + 1), ((2 : ℝ) ^ (-δ i₀)) ^ j := by
          congr 1; exact Finset.sum_range_reflect (fun j ↦ ((2 : ℝ) ^ (-δ i₀)) ^ j) (N + 1)
      _ ≤ (2 : ℝ) ^ δ i₀ * (b - a) ^ δ i₀ * (1 / (1 - (2 : ℝ) ^ (-δ i₀))) :=
          mul_le_mul_of_nonneg_left (geom_rpow_sum_le (hδ i₀).1)
            (mul_nonneg h2d_nonneg hba_rpow_nonneg)
      _ = ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) * (b - a) ^ δ i₀ := by ring
  let P_rest := ∏ i ∈ Finset.univ.erase i₀, (t i - s i) ^ ((m : ℝ) * δ i)
  have hP_rest_nonneg : 0 ≤ P_rest :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (hstT i).2.1) _
  rw [lintegral_ofReal_pow_eq_eLpNorm_pow (measurable_rectIncrement_of_meas hX_meas s t) hm]
  have hfn_eq : (fun ω ↦ rectIncrement (X ω) s t) = fun ω ↦ ∑ r ∈ Finset.range (N + 1),
      rectIncrement (X ω) (Function.update s i₀ (x r)) (Function.update t i₀ (x (r + 1))) :=
    funext htele
  rw [hfn_eq]
  have hK_nonneg : 0 ≤ (2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀)) := by
    refine div_nonneg (by positivity) ?_
    have hlt : (2 : ℝ) ^ (-δ i₀) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (neg_lt_zero.mpr (hδ i₀).1)
    linarith
  refine (eLpNorm_sum_rpow_le (Finset.range (N + 1)) _ hm
    (mul_nonneg hA hP_rest_nonneg) hK_nonneg (sub_nonneg.mpr (hstT i₀).2.1)
    (fun r ↦ x (r + 1) - x r) (fun r _ ↦ sub_nonneg.mpr (hx_step r).2.1)
    (fun r _ ↦ rectIncrement_eLpNorm_pair_le hX_meas hm hA i₀ hstT hprev
      (hx_step r).1 (hx_step r).2.1 (hx_step r).2.2.1 (hx_step r).2.2.2) hsum_rpow).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hprod_back : (t i₀ - s i₀) ^ (δ i₀ * (m : ℝ)) * P_rest =
      ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (t i - s i) ^ ((m : ℝ) * δ i))
      (Finset.mem_univ i₀), mul_comm (δ i₀) (m : ℝ)]
  calc ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) ^ m * (A * P_rest) *
          (t i₀ - s i₀) ^ (δ i₀ * (m : ℝ))
      = ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) ^ m * A *
          ((t i₀ - s i₀) ^ (δ i₀ * (m : ℝ)) * P_rest) := by ring
    _ = ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) ^ m * A *
          ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i) := by rw [hprod_back]

private lemma rectIncrement_lintegral_step_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Fin d → ℝ} {X : Ω → (Fin d → ℝ) → ℝ}
    (hX_cont : ∀ ω : Ω, Continuous (X ω))
    (hX_meas : ∀ t : Fin d → ℝ, Measurable (fun ω ↦ X ω t))
    {m : ℕ} (hm : 1 ≤ m) {δ : Fin d → ℝ} (hδ : ∀ i : Fin d, 0 < δ i ∧ δ i < 1)
    {A : ℝ} (hA : 0 ≤ A) (i₀ : Fin d)
    {s t : Fin d → ℝ} (hstT : ∀ i : Fin d, 0 ≤ s i ∧ s i ≤ t i ∧ t i ≤ T i)
    (hprev : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 2 * u → v ≤ T i₀ →
      (∫⁻ ω, ENNReal.ofReal
        (|rectIncrement (X ω) (Function.update s i₀ u) (Function.update t i₀ v)| ^ m) ∂P) ≤
        ENNReal.ofReal (A * ∏ i : Fin d,
          (Function.update t i₀ v i - Function.update s i₀ u i) ^ ((m : ℝ) * δ i)))
    (hs_eq0 : s i₀ = 0) (ht_pos : 0 < t i₀) :
    (∫⁻ ω, ENNReal.ofReal (|rectIncrement (X ω) s t| ^ m) ∂P) ≤
      ENNReal.ofReal ((((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) ^ m * A) *
        ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i)) := by
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-δ i₀) := by
    have hlt : (2 : ℝ) ^ (-δ i₀) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (neg_lt_zero.mpr (hδ i₀).1)
    linarith
  let b := t i₀
  obtain ⟨y, hy_def⟩ : ∃ y : ℕ → ℝ, ∀ r, y r = b / (2 : ℝ) ^ r := ⟨_, fun _ ↦ rfl⟩
  have hy_step : ∀ r : ℕ, 0 < y (r + 1) ∧ y (r + 1) ≤ y r ∧ y r ≤ 2 * y (r + 1) ∧ y r ≤ T i₀ := by
    intro r
    rw [hy_def (r + 1), hy_def r]
    refine ⟨by positivity,
      div_le_div_of_nonneg_left ht_pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)),
      by rw [pow_succ']; field_simp; exact le_rfl,
      (div_le_self ht_pos.le (one_le_pow₀ (by norm_num))).trans (hstT i₀).2.2⟩
  let P_rest := ∏ i ∈ Finset.univ.erase i₀, (t i - s i) ^ ((m : ℝ) * δ i)
  have hP_rest_nonneg : 0 ≤ P_rest :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (hstT i).2.1) _
  have hbound_R : ∀ R : ℕ,
      (∫⁻ ω, ENNReal.ofReal (|rectIncrement (X ω) (Function.update s i₀ (y R)) t| ^ m) ∂P) ≤
      ENNReal.ofReal ((((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) ^ m * A) *
        ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i)) := by
    intro R
    have htele : ∀ ω : Ω, rectIncrement (X ω) (Function.update s i₀ (y R)) t =
        ∑ r ∈ Finset.range R,
          rectIncrement (X ω) (Function.update s i₀ (y (r + 1))) (Function.update t i₀ (y r)) := by
      intro ω
      have hy0 : y 0 = b := by rw [hy_def 0]; simp
      have hupdt : Function.update t i₀ (y 0) = t := by rw [hy0]; exact Function.update_eq_self i₀ t
      induction R with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact @rectIncrement_eq_zero_of_coord_eq d (X ω) _ _ i₀ (by simp [hy0, b])
      | succ R ih =>
        rw [Finset.sum_range_succ, ← ih,
          add_comm (rectIncrement (X ω) (Function.update s i₀ (y R)) t)]
        have hstep_upd := rectIncrement_update_add (X ω) s t i₀ (y (R + 1)) (y R) (y 0)
        rw [hupdt] at hstep_upd
        exact hstep_upd
    have hsum_rpow : ∑ r ∈ Finset.range R, (y r - y (r + 1)) ^ δ i₀ ≤
        ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) * (t i₀ - s i₀) ^ δ i₀ := by
      have hdiff_eq : ∀ r : ℕ, y r - y (r + 1) = (2 : ℝ)⁻¹ ^ (r + 1) * b := by
        intro r; rw [hy_def r, hy_def (r + 1), pow_succ', inv_pow]; field_simp; ring
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ δ i₀ := Real.one_le_rpow (by norm_num) (hδ i₀).1.le
      calc ∑ r ∈ Finset.range R, (y r - y (r + 1)) ^ δ i₀
          ≤ ∑ r ∈ Finset.range R, ((2 : ℝ)⁻¹ ^ r * b) ^ δ i₀ := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [hdiff_eq]
            exact Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
                (by norm_num) (Nat.le_succ r)) ht_pos.le) (hδ i₀).1.le
        _ = b ^ δ i₀ * ∑ r ∈ Finset.range R, ((2 : ℝ) ^ (-δ i₀)) ^ r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Real.mul_rpow (by positivity) ht_pos.le, two_inv_pow_rpow]
            ring
        _ ≤ b ^ δ i₀ * (1 / (1 - (2 : ℝ) ^ (-δ i₀))) :=
            mul_le_mul_of_nonneg_left (geom_rpow_sum_le (hδ i₀).1) (Real.rpow_nonneg ht_pos.le _)
        _ ≤ ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) * (t i₀ - s i₀) ^ δ i₀ := by
            rw [hs_eq0, sub_zero]
            have hb_nonneg : 0 ≤ b ^ δ i₀ := Real.rpow_nonneg ht_pos.le _
            have hinv_nonneg : 0 ≤ (1 - (2 : ℝ) ^ (-δ i₀))⁻¹ := inv_nonneg.mpr hden_pos.le
            calc b ^ δ i₀ * (1 / (1 - (2 : ℝ) ^ (-δ i₀)))
                = 1 * (1 - (2 : ℝ) ^ (-δ i₀))⁻¹ * b ^ δ i₀ := by ring
              _ ≤ (2 : ℝ) ^ δ i₀ * (1 - (2 : ℝ) ^ (-δ i₀))⁻¹ * b ^ δ i₀ := by gcongr
              _ = ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) * b ^ δ i₀ := by ring
    rw [lintegral_ofReal_pow_eq_eLpNorm_pow
      (measurable_rectIncrement_of_meas hX_meas (Function.update s i₀ (y R)) t) hm]
    have hfn_eq : (fun ω ↦ rectIncrement (X ω) (Function.update s i₀ (y R)) t) =
        fun ω ↦ ∑ r ∈ Finset.range R,
          rectIncrement (X ω) (Function.update s i₀ (y (r + 1))) (Function.update t i₀ (y r)) :=
      funext htele
    rw [hfn_eq]
    refine (eLpNorm_sum_rpow_le (Finset.range R) _ hm
      (mul_nonneg hA hP_rest_nonneg) (div_pos (by positivity) hden_pos).le
      (sub_nonneg.mpr (hstT i₀).2.1)
      (fun r ↦ y r - y (r + 1)) (fun r _ ↦ sub_nonneg.mpr (hy_step r).2.1)
      (fun r _ ↦ rectIncrement_eLpNorm_pair_le hX_meas hm hA i₀ hstT hprev
        (hy_step r).1 (hy_step r).2.1 (hy_step r).2.2.1 (hy_step r).2.2.2) hsum_rpow).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hprod_back : (t i₀ - s i₀) ^ (δ i₀ * (m : ℝ)) * P_rest =
        ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (t i - s i) ^ ((m : ℝ) * δ i))
        (Finset.mem_univ i₀), mul_comm (δ i₀) (m : ℝ)]
    calc ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) ^ m * (A * P_rest) *
            (t i₀ - s i₀) ^ (δ i₀ * (m : ℝ))
        = ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) ^ m * A *
            ((t i₀ - s i₀) ^ (δ i₀ * (m : ℝ)) * P_rest) := by ring
      _ = ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) ^ m * A *
            ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i) := by rw [hprod_back]
  have hy_tendsto : Tendsto (fun R : ℕ ↦ Function.update s i₀ (y R)) atTop (𝓝 s) := by
    have hlim0 : Tendsto y atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℕ ↦ b / (2 : ℝ) ^ R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      exact h0.congr fun R ↦ (hy_def R).symm
    have hupd0 : Function.update s i₀ 0 = s := by rw [← hs_eq0]; exact Function.update_eq_self i₀ s
    rw [← hupd0, tendsto_pi_nhds]
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [hlim0]
    · simp [hi]
  have hlim_pt : ∀ ω : Ω,
      Tendsto
        (fun R : ℕ ↦ ENNReal.ofReal (|rectIncrement (X ω) (Function.update s i₀ (y R)) t| ^ m))
        atTop (𝓝 (ENNReal.ofReal (|rectIncrement (X ω) s t| ^ m))) := fun ω ↦
    ENNReal.tendsto_ofReal
      (((continuous_rectIncrement_left_of_cont (hX_cont ω) t).continuousAt.tendsto.comp
        hy_tendsto).abs.pow m)
  have hmeas_R_fn : ∀ R : ℕ, Measurable
      (fun ω ↦ ENNReal.ofReal (|rectIncrement (X ω) (Function.update s i₀ (y R)) t| ^ m)) :=
    fun R ↦ ENNReal.measurable_ofReal.comp
      ((measurable_rectIncrement_of_meas hX_meas _ t).norm.pow_const m)
  have hfatou := lintegral_liminf_le (μ := P) (u := atTop) hmeas_R_fn
  have heq_lim :
      (fun ω ↦ liminf
        (fun R ↦ ENNReal.ofReal (|rectIncrement (X ω) (Function.update s i₀ (y R)) t| ^ m)) atTop) =
      fun ω ↦ ENNReal.ofReal (|rectIncrement (X ω) s t| ^ m) := by
    ext ω; exact (hlim_pt ω).liminf_eq
  rw [heq_lim] at hfatou
  exact hfatou.trans (liminf_le_of_le
    ⟨(0 : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ bot_le⟩
    fun _ hb ↦ by
      obtain ⟨R, hR⟩ := hb.exists
      exact hR.trans (hbound_R R))

private lemma rectIncrement_lintegral_step_coord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Fin d → ℝ} {X : Ω → (Fin d → ℝ) → ℝ}
    (hX_cont : ∀ ω : Ω, Continuous (X ω))
    (hX_meas : ∀ t : Fin d → ℝ, Measurable (fun ω ↦ X ω t))
    {m : ℕ} (hm : 1 ≤ m) {δ : Fin d → ℝ} (hδ : ∀ i : Fin d, 0 < δ i ∧ δ i < 1)
    {A : ℝ} (hA : 0 ≤ A) (i₀ : Fin d)
    {s t : Fin d → ℝ} (hstT : ∀ i : Fin d, 0 ≤ s i ∧ s i ≤ t i ∧ t i ≤ T i)
    (hprev : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 2 * u → v ≤ T i₀ →
      (∫⁻ ω, ENNReal.ofReal
        (|rectIncrement (X ω) (Function.update s i₀ u) (Function.update t i₀ v)| ^ m) ∂P) ≤
        ENNReal.ofReal (A * ∏ i : Fin d,
          (Function.update t i₀ v i - Function.update s i₀ u i) ^ ((m : ℝ) * δ i))) :
    (∫⁻ ω, ENNReal.ofReal (|rectIncrement (X ω) s t| ^ m) ∂P) ≤
      ENNReal.ofReal ((((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) ^ m * A) *
        ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i)) := by
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-δ i₀) := by
    have hlt : (2 : ℝ) ^ (-δ i₀) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (neg_lt_zero.mpr (hδ i₀).1)
    linarith
  have hK_ge_one : 1 ≤ (2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀)) := by
    have hnum : 1 ≤ (2 : ℝ) ^ δ i₀ := Real.one_le_rpow (by norm_num) (hδ i₀).1.le
    have hden_le : 1 - (2 : ℝ) ^ (-δ i₀) ≤ 1 := by
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-δ i₀)]
    rw [le_div_iff₀ hden_pos]; linarith
  have hKm_ge_one : 1 ≤ ((2 : ℝ) ^ δ i₀ / (1 - (2 : ℝ) ^ (-δ i₀))) ^ m := one_le_pow₀ hK_ge_one
  by_cases hs0 : 0 < s i₀
  · by_cases h2 : t i₀ ≤ 2 * s i₀
    · have h0 := hprev (s i₀) (t i₀) hs0 (hstT i₀).2.1 h2 (hstT i₀).2.2
      rw [Function.update_eq_self, Function.update_eq_self] at h0
      refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
      have hprod_nonneg : 0 ≤ A * ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i) :=
        mul_nonneg hA
          (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (hstT i).2.1) _)
      nlinarith
    · push Not at h2
      exact rectIncrement_lintegral_step_pos hX_meas hm hδ hA i₀ hstT hprev hs0 h2
  · have hs_eq0 : s i₀ = 0 := le_antisymm (not_lt.mp hs0) (hstT i₀).1
    by_cases ht0 : t i₀ = 0
    · have hzero : ∀ ω : Ω, rectIncrement (X ω) s t = 0 := fun ω ↦
        rectIncrement_eq_zero_of_coord_eq (X ω) (hs_eq0.trans ht0.symm)
      have hm0 : m ≠ 0 := by omega
      simp [hzero, hm0]
    · have ht_pos : 0 < t i₀ := lt_of_le_of_ne ((hstT i₀).1.trans (hstT i₀).2.1) (Ne.symm ht0)
      exact rectIncrement_lintegral_step_zero hX_cont hX_meas hm hδ hA i₀ hstT hprev hs_eq0 ht_pos

/-- **Lemma 3.1** of `arXiv:2504.00733`, process version:
if a continuous measurable process $X : \Omega \to (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$
satisfies $\mathbb{E}[|\Delta_s X(t)|^m] \leq C \prod_{i=1}^d (t_i - s_i)^{m \delta_i}$ for all
$0 < s < t < 2s$ with $t \leq T$, then the same bound holds for all $0 \leq s \leq t \leq T$ with
constant $\tilde{C}(d, m, \delta) \cdot C$. -/
theorem rectIncrement_moment_le_of_local_process {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Fin d → ℝ} {X : Ω → (Fin d → ℝ) → ℝ}
    (hX_cont : ∀ ω : Ω, Continuous (X ω))
    (hX_meas : ∀ t : Fin d → ℝ, Measurable (fun ω ↦ X ω t))
    {m : ℕ} (hm : 1 ≤ m) {δ : Fin d → ℝ} (hδ : ∀ i : Fin d, 0 < δ i ∧ δ i < 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hloc_int : ∀ s t : Fin d → ℝ,
      (∀ i : Fin d, 0 < s i ∧ s i < t i ∧ t i < 2 * s i) → t ≤ T →
      Integrable (fun ω ↦ |rectIncrement (X ω) s t| ^ m) P)
    (hloc : ∀ s t : Fin d → ℝ,
      (∀ i : Fin d, 0 < s i ∧ s i < t i ∧ t i < 2 * s i) → t ≤ T →
      ∫ ω, |rectIncrement (X ω) s t| ^ m ∂P ≤
        C * ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i))
    {s t : Fin d → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Integrable (fun ω ↦ |rectIncrement (X ω) s t| ^ m) P ∧
      ∫ ω, |rectIncrement (X ω) s t| ^ m ∂P ≤
        (localToGlobalMomentConst m δ * C) * ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i) := by
  have hloc_lin : ∀ s' t' : Fin d → ℝ,
      (∀ i : Fin d, 0 < s' i ∧ s' i < t' i ∧ t' i < 2 * s' i) → t' ≤ T →
      (∫⁻ ω, ENNReal.ofReal (|rectIncrement (X ω) s' t'| ^ m) ∂P) ≤
        ENNReal.ofReal (C * ∏ i : Fin d, (t' i - s' i) ^ ((m : ℝ) * δ i)) :=
    fun s' t' h1 h2 ↦
      lintegral_ofReal_pow_le_of_integrable (hloc_int s' t' h1 h2) (hloc s' t' h1 h2)
  have hbase : ∀ s' t' : Fin d → ℝ,
      (∀ i : Fin d, 0 ≤ s' i ∧ s' i ≤ t' i ∧ t' i ≤ T i) →
      (∀ i : Fin d, 0 < s' i ∧ t' i ≤ 2 * s' i) →
      (∫⁻ ω, ENNReal.ofReal (|rectIncrement (X ω) s' t'| ^ m) ∂P) ≤
        ENNReal.ofReal (C * ∏ i : Fin d, (t' i - s' i) ^ ((m : ℝ) * δ i)) := by
    intro s' t' h1 h2
    exact rectIncrement_lintegral_le_closed_double hX_cont hX_meas hm hδ hC hloc_lin
      (fun i ↦ ⟨(h2 i).1, (h1 i).2.1, (h2 i).2⟩) (fun i ↦ (h1 i).2.2)
  have hind : ∀ k : ℕ, (hk : k ≤ d) →
      ∀ s' t' : Fin d → ℝ,
      (∀ i : Fin d, 0 ≤ s' i ∧ s' i ≤ t' i ∧ t' i ≤ T i) →
      (∀ i : Fin d, k ≤ i.1 → 0 < s' i ∧ t' i ≤ 2 * s' i) →
      (∫⁻ ω, ENNReal.ofReal (|rectIncrement (X ω) s' t'| ^ m) ∂P) ≤
        ENNReal.ofReal (((∏ j ∈ Finset.range k,
          if hj : j < d then ((2 : ℝ) ^ δ ⟨j, hj⟩ / (1 - (2 : ℝ) ^ (-δ ⟨j, hj⟩))) ^ m else 1) * C) *
          ∏ i : Fin d, (t' i - s' i) ^ ((m : ℝ) * δ i)) := by
    intro k
    induction k with
    | zero =>
      intro _ s' t' h1 h2
      simpa using hbase s' t' h1 (fun i ↦ h2 i (Nat.zero_le _))
    | succ k ih =>
      intro hk s' t' h1 h2
      let i₀ : Fin d := ⟨k, Nat.lt_of_succ_le hk⟩
      have hA_nonneg : 0 ≤ (∏ j ∈ Finset.range k,
          if hj : j < d then
            ((2 : ℝ) ^ δ ⟨j, hj⟩ / (1 - (2 : ℝ) ^ (-δ ⟨j, hj⟩))) ^ m else 1) * C := by
        refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) hC
        split_ifs with hj
        · refine pow_nonneg (div_nonneg (by positivity) ?_) m
          have hlt : (2 : ℝ) ^ (-δ ⟨j, hj⟩) < 1 := by
            simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
              (neg_lt_zero.mpr (hδ ⟨j, hj⟩).1)
          linarith
        · exact zero_le_one
      have hstep := rectIncrement_lintegral_step_coord hX_cont hX_meas hm hδ hA_nonneg i₀ h1
        (fun u v hu huv hv2u hvT ↦ ih (Nat.le_of_succ_le hk)
          (Function.update s' i₀ u) (Function.update t' i₀ v)
          (fun i ↦ by
            by_cases hi_eq : i = i₀
            · subst hi_eq; simp [hu.le, huv, hvT]
            · simp [hi_eq, h1 i])
          (fun i hi ↦ by
            by_cases hi_eq : i = i₀
            · subst hi_eq; simp [hu, hv2u]
            · have hi_ne : i.1 ≠ k := fun h ↦ hi_eq (Fin.ext h)
              simp only [Function.update_of_ne hi_eq]
              exact h2 i (by omega)))
      refine hstep.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [Finset.prod_range_succ]
      simp only [Nat.lt_of_succ_le hk, ↓reduceDIte]
      ring
  have hfinal := hind d le_rfl s t (fun i ↦ ⟨hs i, hst i, htT i⟩)
    (fun i hi ↦ absurd hi (not_le.mpr i.2))
  have hconst_eq : (∏ j ∈ Finset.range d,
      if hj : j < d then ((2 : ℝ) ^ δ ⟨j, hj⟩ / (1 - (2 : ℝ) ^ (-δ ⟨j, hj⟩))) ^ m else 1) =
      localToGlobalMomentConst m δ := by
    rw [localToGlobalMomentConst,
      ← Finset.prod_fin_eq_prod_range
        (fun i : Fin d ↦ ((2 : ℝ) ^ δ i / (1 - (2 : ℝ) ^ (-δ i))) ^ m)]
  rw [hconst_eq] at hfinal
  have hrhs_nonneg : 0 ≤ (localToGlobalMomentConst m δ * C) *
      ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i) :=
    mul_nonneg (mul_nonneg (localToGlobalMomentConst_pos m hδ).le hC)
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (hst i)) _)
  exact integrable_and_integral_le_of_lintegral_ofReal_pow_le
    (measurable_rectIncrement_of_meas hX_meas s t) hrhs_nonneg hfinal

/-- **Lemma 3.1** of `arXiv:2504.00733`, `C(paramBox T, ℝ)`
version: if $Z : \Omega \to C([0, T], \mathbb{R})$ is Borel-measurable and satisfies the
rectangular increment moment bound
$\mathbb{E}[(\Delta_s Z(t))^m] \leq C \prod_{i=1}^d (t_i - s_i)^{m \delta_i}$
for an even integer $m \geq 2$ on $0 < s < t < 2s$ ($t \leq T$), then there exists
$\tilde{C} > 0$ depending only on $d, m, \delta$ such that the bound holds for all
$0 \leq s \leq t \leq T$ with constant $\tilde{C} \cdot C$. -/
theorem rectIncrement_moment_le_of_local {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Fin d → ℝ} (hT : 0 ≤ T) {Z : Ω → C(paramBox T, ℝ)}
    (hZ : @Measurable Ω C(paramBox T, ℝ) _ (borel _) Z) {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m)
    {δ : Fin d → ℝ} (hδ : ∀ i : Fin d, 0 < δ i ∧ δ i < 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hloc_int : ∀ s t : Fin d → ℝ,
      (∀ i : Fin d, 0 < s i ∧ s i < t i ∧ t i < 2 * s i) → t ≤ T →
      Integrable (fun ω ↦ (rectIncrement (extendBoxPath hT (Z ω)) s t) ^ m) P)
    (hloc : ∀ s t : Fin d → ℝ,
      (∀ i : Fin d, 0 < s i ∧ s i < t i ∧ t i < 2 * s i) → t ≤ T →
      ∫ ω, (rectIncrement (extendBoxPath hT (Z ω)) s t) ^ m ∂P ≤
        C * ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i)) :
    ∃ C_tilde : ℝ, 0 < C_tilde ∧
      ∀ s t : Fin d → ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        Integrable (fun ω ↦ (rectIncrement (extendBoxPath hT (Z ω)) s t) ^ m) P ∧
        ∫ ω, (rectIncrement (extendBoxPath hT (Z ω)) s t) ^ m ∂P ≤
          (C_tilde * C) * ∏ i : Fin d, (t i - s i) ^ ((m : ℝ) * δ i) := by
  have hpow_abs : ∀ (s t : Fin d → ℝ) (ω : Ω),
      |rectIncrement (extendBoxPath hT (Z ω)) s t| ^ m =
        (rectIncrement (extendBoxPath hT (Z ω)) s t) ^ m := fun s t ω ↦ hm.pow_abs _
  simp_rw [← hpow_abs]
  exact ⟨localToGlobalMomentConst m δ, localToGlobalMomentConst_pos m hδ, fun s t hs hst htT ↦
    rectIncrement_moment_le_of_local_process
      (fun ω ↦ continuous_extendBoxPath hT (Z ω))
      (measurable_extendBoxPath hT hZ)
      (by omega) hδ hC
      (fun s' t' h1 h2 ↦ by simp_rw [hpow_abs]; exact hloc_int s' t' h1 h2)
      (fun s' t' h1 h2 ↦ by simp_rw [hpow_abs]; exact hloc s' t' h1 h2)
      hs hst htT⟩

end LocalToGlobal

end Papers.arxiv_2504_00733
