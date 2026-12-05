module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergence
   almost everywhere of ergodic averages", arXiv:2508.00463, https://arxiv.org/abs/2508.00463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00463.Defs

/-!
# Asymptotic Invariance and Integral Control (Lemma 3 of `arXiv:2508.00463`)

This module formalizes Lemma 3 of Valery V. Ryzhikov, *"Slow convergence almost everywhere of
ergodic averages"* (`arXiv:2508.00463`, `aa25arx.tex:75–84`), together with the $\mathbb{Z}^n$
von Neumann $L^1$ mean ergodic convergence along cubes $Q_M$, symmetric-difference bounds for
translates of Rokhlin cube towers, and the combined Lemma 2 + Lemma 3 integral approximation
(`aa25arx.tex:92–96`).

## Main declarations

- `Papers.«arxiv-2508.00463».exists_rokhlin_cube_tower`: **Lemma 2** (`aa25arx.tex:57–58`) —
  Rokhlin cube tower lemma producing a measurable base $B$ whose $Q_h$-translates are pairwise
  disjoint and cover a tower $U$ of exact measure $a \in (0, 1)$.
- `Papers.«arxiv-2508.00463».tendsto_integral_abs_cubicErgodicAverage_sub_const`: $L^1$ mean
  ergodic convergence of cubic averages $A(x, M, f) \to \int_X f \, d\mu$ as $M \to \infty$
  (`aa25arx.tex:79–80`).
- `Papers.«arxiv-2508.00463».tendsto_setIntegral_of_tendsto_measure_vadd_symmDiff`: **Lemma 3**
  (`aa25arx.tex:75–76`) — for asymptotically invariant sets $C_k$ with $\mu(C_k) \to c$,
  $\int_{C_k} f \, d\mu \to c \int_X f \, d\mu$.
- `Papers.«arxiv-2508.00463».exists_rokhlin_cube_tower_setIntegral_close`: combined Lemma 2 and
  Lemma 3 construction producing a tower $U$ of exact measure $a \in (0, 1)$ whose complement
  $C = X \setminus U$ satisfies $|\int_C f \, d\mu - (1 - a) \int_X f \, d\mu| < \eta$
  (`aa25arx.tex:92–96`).
- `Papers.«arxiv-2508.00463».exists_cubicErgodicAverage_forall_ge_lt`: uniform-in-tail
  convergence of cubic ergodic averages off a small exceptional set.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Pointwise Topology symmDiff

namespace Papers.arxiv_2508_00463

public section

private lemma measurePreserving_vadd_left {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ] (z : Fin n → ℤ) :
    MeasurePreserving (fun x : X ↦ z +ᵥ x) μ μ := by
  refine ⟨measurable_const_vadd z, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_const_vadd z) hs]
  have hpre : (fun x : X ↦ z +ᵥ x) ⁻¹' s = (-z) +ᵥ s := by
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem]
  rw [hpre, measure_vadd]

private lemma integrable_cubicErgodicAverage {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ]
    (N : ℕ) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (cubicErgodicAverage n N f) μ := by
  have hsum : Integrable (fun x : X ↦ ∑ z ∈ cubicSet n N, f (z +ᵥ x)) μ := by
    classical
    induction (cubicSet n N) using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih =>
      simp_rw [Finset.sum_insert hz]
      exact (((measurePreserving_vadd_left (μ := μ) z).integrable_comp_emb
        (measurableEmbedding_const_vadd z)).mpr hf).add ih
  have heq : cubicErgodicAverage n N f =
      fun x : X ↦ ((N ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubicSet n N, f (z +ᵥ x) :=
    funext fun x ↦ cubicErgodicAverage_apply n N f x
  rw [heq]
  exact hsum.const_mul (((N ^ n : ℕ) : ℝ)⁻¹)

private lemma integral_abs_cubicErgodicAverage_le {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [VAddInvariantMeasure (Fin n → ℤ) X μ]
    {N : ℕ} (hN : 1 ≤ N) {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, |cubicErgodicAverage n N f x| ∂μ ≤ ∫ x, |f x| ∂μ := by
  have hdom : Integrable (fun x : X ↦ cubicErgodicAverage n N (fun y ↦ |f y|) x) μ :=
    integrable_cubicErgodicAverage N hf.norm
  have hint_finset : ∀ s : Finset (Fin n → ℤ),
      Integrable (fun x : X ↦ ∑ w ∈ s, |f (w +ᵥ x)|) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert w s' hw ih' =>
      simp_rw [Finset.sum_insert hw]
      exact (((measurePreserving_vadd_left (μ := μ) w).integrable_comp_emb
        (measurableEmbedding_const_vadd w)).mpr hf.norm).add ih'
  have hsum_int : ∫ x, ∑ z ∈ cubicSet n N, |f (z +ᵥ x)| ∂μ =
      ∑ z ∈ cubicSet n N, ∫ x, |f (z +ᵥ x)| ∂μ := by
    classical
    induction (cubicSet n N) using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih =>
      simp_rw [Finset.sum_insert hz]
      have hint_z : Integrable (fun x : X ↦ |f (z +ᵥ x)|) μ :=
        ((measurePreserving_vadd_left (μ := μ) z).integrable_comp_emb
          (measurableEmbedding_const_vadd z)).mpr hf.norm
      rw [integral_add hint_z (hint_finset s), ih]
  calc ∫ x, |cubicErgodicAverage n N f x| ∂μ
    _ ≤ ∫ x, cubicErgodicAverage n N (fun y ↦ |f y|) x ∂μ :=
        integral_mono (integrable_cubicErgodicAverage N hf).norm hdom
          (fun x ↦ abs_cubicErgodicAverage_le n N f x)
    _ = ((N ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubicSet n N, ∫ x, |f (z +ᵥ x)| ∂μ := by
        simp only [cubicErgodicAverage_apply]
        rw [integral_const_mul, hsum_int]
    _ = ((N ^ n : ℕ) : ℝ)⁻¹ * ∑ _ ∈ cubicSet n N, ∫ x, |f x| ∂μ := by
        congr 1
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        exact (measurePreserving_vadd_left (μ := μ) z).integral_comp
          (measurableEmbedding_const_vadd z) (fun x ↦ |f x|)
    _ = ∫ x, |f x| ∂μ := by
        rw [Finset.sum_const, card_cubicSet, nsmul_eq_mul]
        have hpos : ((N ^ n : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]

private lemma tendsto_integral_abs_cubicErgodicAverage_sub_const_of_bdd {n : ℕ} {X : Type*}
    [MeasurableSpace X] [AddAction (Fin n → ℤ) X] [MeasurableVAdd₂ (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {g : X → ℝ} (hg_meas : AEStronglyMeasurable g μ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, |g x| ≤ B) :
    Tendsto (fun M : ℕ ↦ ∫ x, |cubicErgodicAverage n M g x - ∫ y, g y ∂μ| ∂μ) atTop (𝓝 0) := by
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas B
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
  have hint_le : |∫ y, g y ∂μ| ≤ B := by
    calc |∫ y, g y ∂μ| ≤ ∫ y, |g y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, B ∂μ := integral_mono hg_int.norm (integrable_const B) hB
      _ = B := by simp [probReal_univ]
  have hae := tendsto_cubicErgodicAverage_ae (n := n) hg_int
  have hlim : Tendsto (fun M : ℕ ↦ ∫ x, |cubicErgodicAverage n M g x - ∫ y, g y ∂μ| ∂μ)
      atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * B)
      (fun M ↦ ((integrable_cubicErgodicAverage M hg_int).sub
        (integrable_const _)).norm.aestronglyMeasurable)
      (integrable_const (2 * B)) ?_ ?_
    · intro M
      refine Eventually.of_forall fun x ↦ ?_
      have havg_le : |cubicErgodicAverage n M g x| ≤ B := by
        rcases Nat.eq_zero_or_pos (M ^ n) with hMn | hMn
        · simp [hMn, hB0]
        · calc |cubicErgodicAverage n M g x|
            _ ≤ cubicErgodicAverage n M (fun y ↦ |g y|) x := abs_cubicErgodicAverage_le n M g x
            _ ≤ cubicErgodicAverage n M (fun _ ↦ B) x := by
                rw [cubicErgodicAverage_apply, cubicErgodicAverage_apply]
                exact mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun z _ ↦ hB (z +ᵥ x)) (by positivity)
            _ = B := by
                rw [cubicErgodicAverage_apply, Finset.sum_const, card_cubicSet, nsmul_eq_mul]
                have hpos : ((M ^ n : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp [hpos]
      rw [Real.norm_eq_abs, abs_abs]
      calc |cubicErgodicAverage n M g x - ∫ y, g y ∂μ|
        _ ≤ |cubicErgodicAverage n M g x| + |∫ y, g y ∂μ| := abs_sub _ _
        _ ≤ B + B := add_le_add havg_le hint_le
        _ = 2 * B := by ring
    · filter_upwards [hae] with x hx
      simpa using (hx.sub (tendsto_const_nhds (x := ∫ y, g y ∂μ))).abs
  have hzero : (∫ _ : X, (0 : ℝ) ∂μ) = 0 := integral_zero X ℝ
  rwa [hzero] at hlim

/-- $\mathbb{Z}^n$ von Neumann $L^1$ mean ergodic theorem along cubes $Q_M$: for every integrable
function $f \in L^1(X, \mu)$, $\int_X |A(x, M, f) - \int_X f \, d\mu| \, d\mu(x) \to 0$ as
$M \to \infty$ (`aa25arx.tex:79–80`). -/
theorem tendsto_integral_abs_cubicErgodicAverage_sub_const {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableVAdd₂ (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun M : ℕ ↦ ∫ x, |cubicErgodicAverage n M f x - ∫ y, f y ∂μ| ∂μ) atTop (𝓝 0) := by
  let g : ℕ → X → ℝ := fun R x ↦ max (-(R : ℝ)) (min (R : ℝ) (f x))
  have hg_meas : ∀ R : ℕ, AEStronglyMeasurable (g R) μ := fun R ↦
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hf.aestronglyMeasurable)
  have hg_bdd : ∀ (R : ℕ) (x : X), |g R x| ≤ (R : ℝ) := fun R x ↦ by
    dsimp [g]
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hfg_le : ∀ (R : ℕ) (x : X), |f x - g R x| ≤ |f x| := fun R x ↦ by
    dsimp [g]
    rcases le_total (R : ℝ) (f x) with h1 | h1
    · have hmin : min (R : ℝ) (f x) = (R : ℝ) := min_eq_left h1
      have hmax : max (-(R : ℝ)) (R : ℝ) = (R : ℝ) := max_eq_right (by linarith)
      rw [hmin, hmax, abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith [le_abs_self (f x)]
    · rw [min_eq_right h1]
      rcases le_total (-(R : ℝ)) (f x) with h2 | h2
      · rw [max_eq_right h2, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [max_eq_left h2, abs_of_nonpos (sub_nonpos.mpr h2)]
        linarith [neg_le_abs (f x)]
  have htrunc_lim : Tendsto (fun R : ℕ ↦ ∫ x, |f x - g R x| ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℕ ↦ ∫ x, |f x - g R x| ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
        (fun R ↦ (hf.aestronglyMeasurable.sub (hg_meas R)).norm) hf.norm
        (fun R ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact hfg_le R x)
        (Eventually.of_forall fun x ↦ ?_)
      obtain ⟨R₀, hR₀⟩ := exists_nat_gt |f x|
      have hev : ∀ᶠ R : ℕ in atTop, |f x - g R x| = 0 := by
        filter_upwards [eventually_ge_atTop R₀] with R hR
        have hlt : |f x| < (R : ℝ) := hR₀.trans_le (Nat.cast_le.mpr hR)
        have hb := abs_lt.mp hlt
        dsimp [g]
        rw [min_eq_right hb.2.le, max_eq_right hb.1.le, sub_self, abs_zero]
      exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun _ h ↦ h.symm)
    simpa using h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (htrunc_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  have hR_int : ∫ x, |f x - g R x| ∂μ < ε / 3 := by
    simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using hR R le_rfl
  have hgR_int : Integrable (g R) μ :=
    Integrable.of_bound (hg_meas R) (R : ℝ)
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bdd R x)
  have hbdd_lim := tendsto_integral_abs_cubicErgodicAverage_sub_const_of_bdd (n := n)
    (hg_meas R) (Nat.cast_nonneg R) (hg_bdd R)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (hbdd_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hM0' : M₀ ≤ M := (le_max_left _ _).trans hM
  have hint_diff : |∫ y, g R y ∂μ - ∫ y, f y ∂μ| < ε / 3 := by
    calc |∫ y, g R y ∂μ - ∫ y, f y ∂μ|
      _ = |∫ y, (g R y - f y) ∂μ| := by rw [← integral_sub hgR_int hf]
      _ ≤ ∫ y, |g R y - f y| ∂μ := abs_integral_le_integral_abs
      _ = ∫ y, |f y - g R y| ∂μ := integral_congr_ae (Eventually.of_forall fun y ↦ abs_sub_comm _ _)
      _ < ε / 3 := hR_int
  have hpt : ∀ x : X, |cubicErgodicAverage n M f x - ∫ y, f y ∂μ| ≤
      |cubicErgodicAverage n M (fun y ↦ f y - g R y) x| +
        |cubicErgodicAverage n M (g R) x - ∫ y, g R y ∂μ| +
        |∫ y, g R y ∂μ - ∫ y, f y ∂μ| := fun x ↦ by
    have hsplit : cubicErgodicAverage n M f x - ∫ y, f y ∂μ =
        cubicErgodicAverage n M (fun y ↦ f y - g R y) x +
          (cubicErgodicAverage n M (g R) x - ∫ y, g R y ∂μ) +
          (∫ y, g R y ∂μ - ∫ y, f y ∂μ) := by
      have hsub : cubicErgodicAverage n M (fun y ↦ f y - g R y) x =
          cubicErgodicAverage n M f x - cubicErgodicAverage n M (g R) x :=
        cubicErgodicAverage_sub n M f (g R) x
      linarith
    rw [hsplit]
    linarith [abs_add_le
      (cubicErgodicAverage n M (fun y ↦ f y - g R y) x +
        (cubicErgodicAverage n M (g R) x - ∫ y, g R y ∂μ))
      (∫ y, g R y ∂μ - ∫ y, f y ∂μ),
      abs_add_le (cubicErgodicAverage n M (fun y ↦ f y - g R y) x)
        (cubicErgodicAverage n M (g R) x - ∫ y, g R y ∂μ)]
  have hint1 : Integrable (fun x ↦ |cubicErgodicAverage n M f x - ∫ y, f y ∂μ|) μ :=
    ((integrable_cubicErgodicAverage M hf).sub (integrable_const _)).norm
  have hint2 : Integrable (fun x ↦
      |cubicErgodicAverage n M (fun y ↦ f y - g R y) x| +
        |cubicErgodicAverage n M (g R) x - ∫ y, g R y ∂μ| +
        |∫ y, g R y ∂μ - ∫ y, f y ∂μ|) μ :=
    ((integrable_cubicErgodicAverage M (hf.sub hgR_int)).norm.add
      ((integrable_cubicErgodicAverage M hgR_int).sub (integrable_const _)).norm).add
      (integrable_const _)
  have hint12 : Integrable (fun x ↦
      |cubicErgodicAverage n M (fun y ↦ f y - g R y) x| +
        |cubicErgodicAverage n M (g R) x - ∫ y, g R y ∂μ|) μ :=
    (integrable_cubicErgodicAverage M (hf.sub hgR_int)).norm.add
      ((integrable_cubicErgodicAverage M hgR_int).sub (integrable_const _)).norm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  calc ∫ x, |cubicErgodicAverage n M f x - ∫ y, f y ∂μ| ∂μ
    _ ≤ ∫ x, (|cubicErgodicAverage n M (fun y ↦ f y - g R y) x| +
          |cubicErgodicAverage n M (g R) x - ∫ y, g R y ∂μ| +
          |∫ y, g R y ∂μ - ∫ y, f y ∂μ|) ∂μ := integral_mono hint1 hint2 hpt
    _ = (∫ x, |cubicErgodicAverage n M (fun y ↦ f y - g R y) x| ∂μ +
          ∫ x, |cubicErgodicAverage n M (g R) x - ∫ y, g R y ∂μ| ∂μ) +
          ∫ _ : X, |∫ y, g R y ∂μ - ∫ y, f y ∂μ| ∂μ := by
        rw [integral_add hint12 (integrable_const _)]
        congr 1
        exact integral_add (integrable_cubicErgodicAverage M (hf.sub hgR_int)).norm
          ((integrable_cubicErgodicAverage M hgR_int).sub (integrable_const _)).norm
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have hterm1 : ∫ x, |cubicErgodicAverage n M (fun y ↦ f y - g R y) x| ∂μ < ε / 3 :=
          (integral_abs_cubicErgodicAverage_le hM1 (hf.sub hgR_int)).trans_lt hR_int
        have hterm2 : ∫ x, |cubicErgodicAverage n M (g R) x - ∫ y, g R y ∂μ| ∂μ < ε / 3 := by
          simpa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using
            hM₀ M hM0'
        have hterm3 : ∫ _ : X, |∫ y, g R y ∂μ - ∫ y, f y ∂μ| ∂μ < ε / 3 := by
          simpa [probReal_univ] using hint_diff
        linarith
    _ = ε := by ring

private lemma abs_setIntegral_sub_setIntegral_le_symmDiff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {A B : Set X} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    {f : X → ℝ} (hf : Integrable f μ) :
    |∫ x in A, f x ∂μ - ∫ x in B, f x ∂μ| ≤ ∫ x in symmDiff A B, |f x| ∂μ := by
  have hA : ∫ x in A, f x ∂μ = ∫ x in A \ B, f x ∂μ + ∫ x in A ∩ B, f x ∂μ := by
    have hunion : (A \ B) ∪ (A ∩ B) = A := Set.sdiff_union_inter A B
    conv_lhs => rw [← hunion]
    exact setIntegral_union disjoint_sdiff_inter (hAm.inter hBm) hf.integrableOn hf.integrableOn
  have hB : ∫ x in B, f x ∂μ = ∫ x in B \ A, f x ∂μ + ∫ x in A ∩ B, f x ∂μ := by
    have hunion : (B \ A) ∪ (B ∩ A) = B := Set.sdiff_union_inter B A
    conv_lhs => rw [← hunion]
    rw [Set.inter_comm A B]
    exact setIntegral_union disjoint_sdiff_inter (hBm.inter hAm) hf.integrableOn hf.integrableOn
  have hdiff : ∫ x in A, f x ∂μ - ∫ x in B, f x ∂μ =
      ∫ x in A \ B, f x ∂μ - ∫ x in B \ A, f x ∂μ := by linarith
  have hsymm : ∫ x in symmDiff A B, |f x| ∂μ =
      ∫ x in A \ B, |f x| ∂μ + ∫ x in B \ A, |f x| ∂μ :=
    setIntegral_union disjoint_sdiff_sdiff (hBm.diff hAm)
      hf.norm.integrableOn hf.norm.integrableOn
  rw [hdiff, hsymm]
  calc |∫ x in A \ B, f x ∂μ - ∫ x in B \ A, f x ∂μ|
    _ ≤ |∫ x in A \ B, f x ∂μ| + |∫ x in B \ A, f x ∂μ| := abs_sub _ _
    _ ≤ ∫ x in A \ B, |f x| ∂μ + ∫ x in B \ A, |f x| ∂μ :=
        add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs

/-- **Lemma 3 (`aa25arx.tex:75–84`)**: let $\{T^z\}_{z \in \mathbb{Z}^n}$ be an ergodic
measure-preserving action on a probability space $(X, \mu)$. If $(C_k)_{k \in \mathbb{N}}$ is a
sequence of measurable sets with $\mu(C_k) \to \mathrm{ENNReal.ofReal}\, c$ ($0 \le c \le 1$) and
$\mu((z +ᵥ C_k) \triangle C_k) \to 0$ as $k \to \infty$ for every fixed $z \in \mathbb{Z}^n$, then
$\int_{C_k} f \, d\mu \to c \int_X f \, d\mu$ as $k \to \infty$ for every $f \in L^1(X, \mu)$. -/
theorem tendsto_setIntegral_of_tendsto_measure_vadd_symmDiff {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableVAdd₂ (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {C : ℕ → Set X} (hCm : ∀ k : ℕ, MeasurableSet (C k))
    {c : ℝ} (hc0 : 0 ≤ c) (hc : Tendsto (fun k : ℕ ↦ μ (C k)) atTop (𝓝 (ENNReal.ofReal c)))
    (hinv : ∀ z : Fin n → ℤ, Tendsto (fun k : ℕ ↦ μ (symmDiff (z +ᵥ C k) (C k))) atTop (𝓝 0))
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun k : ℕ ↦ ∫ x in C k, f x ∂μ) atTop (𝓝 (c * ∫ x, f x ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmean := tendsto_integral_abs_cubicErgodicAverage_sub_const (n := n) hf
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (hmean.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  let M : ℕ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM_bound : ∫ x, |cubicErgodicAverage n M f x - ∫ y, f y ∂μ| ∂μ < ε / 3 :=
    hM₀ M (le_max_left _ _)
  have hshift_tendsto : ∀ z : Fin n → ℤ,
      Tendsto (fun k : ℕ ↦ ∫ x in symmDiff (z +ᵥ C k) (C k), |f x| ∂μ) atTop (𝓝 0) :=
    fun z ↦ hf.norm.tendsto_setIntegral_nhds_zero (hinv z)
  have havg_tendsto : Tendsto (fun k : ℕ ↦
      ((M ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubicSet n M,
        ∫ x in symmDiff (z +ᵥ C k) (C k), |f x| ∂μ) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k : ℕ ↦
        ∑ z ∈ cubicSet n M, ∫ x in symmDiff (z +ᵥ C k) (C k), |f x| ∂μ) atTop (𝓝 0) := by
      classical
      induction (cubicSet n M) using Finset.induction_on with
      | empty => simp
      | @insert z s hz ih =>
        simp_rw [Finset.sum_insert hz]
        simpa using (hshift_tendsto z).add ih
    simpa using hsum.const_mul (((M ^ n : ℕ) : ℝ)⁻¹)
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
    (havg_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  have hc_real : Tendsto (fun k : ℕ ↦ (μ (C k)).toReal) atTop (𝓝 c) := by
    have h1 : Tendsto (fun k : ℕ ↦ (μ (C k)).toReal) atTop (𝓝 (ENNReal.ofReal c).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hc
    simpa [ENNReal.toReal_ofReal hc0] using h1
  have hc_mul : Tendsto (fun k : ℕ ↦ (μ (C k)).toReal * ∫ y, f y ∂μ) atTop
      (𝓝 (c * ∫ y, f y ∂μ)) :=
    hc_real.mul tendsto_const_nhds
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp
    (hc_mul.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3)))
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : K₂ ≤ k := (le_max_right _ _).trans hk
  have hshift_eq : ∀ z : Fin n → ℤ,
      ∫ x in C k, f (z +ᵥ x) ∂μ = ∫ x in z +ᵥ C k, f x ∂μ := by
    intro z
    have hmp := measurePreserving_vadd_left (μ := μ) z
    have hemb := measurableEmbedding_const_vadd (G := Fin n → ℤ) (α := X) z
    have hpre : (fun x : X ↦ z +ᵥ x) ⁻¹' (z +ᵥ C k) = C k := by
      ext x
      simp [mem_vadd_set_iff_neg_vadd_mem]
    have h1 := hmp.setIntegral_preimage_emb hemb f (z +ᵥ C k)
    rw [hpre] at h1
    exact h1
  have hterm1 : |∫ x in C k, f x ∂μ - ∫ x in C k, cubicErgodicAverage n M f x ∂μ| < ε / 3 := by
    have hintOn_finset : ∀ s : Finset (Fin n → ℤ),
        IntegrableOn (fun x : X ↦ ∑ w ∈ s, f (w +ᵥ x)) (C k) μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert w s' hw ih' =>
        simp_rw [Finset.sum_insert hw]
        exact (((measurePreserving_vadd_left (μ := μ) w).integrable_comp_emb
          (measurableEmbedding_const_vadd w)).mpr hf).integrableOn.add ih'
    have hsum_int : ∫ x in C k, cubicErgodicAverage n M f x ∂μ =
        ((M ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubicSet n M, ∫ x in C k, f (z +ᵥ x) ∂μ := by
      simp only [cubicErgodicAverage_apply]
      rw [integral_const_mul]
      congr 1
      classical
      induction (cubicSet n M) using Finset.induction_on with
      | empty => simp
      | @insert z s hz ih =>
        simp_rw [Finset.sum_insert hz]
        have hint_z : IntegrableOn (fun x : X ↦ f (z +ᵥ x)) (C k) μ :=
          (((measurePreserving_vadd_left (μ := μ) z).integrable_comp_emb
            (measurableEmbedding_const_vadd z)).mpr hf).integrableOn
        rw [integral_add hint_z (hintOn_finset s), ih]
    have hconst_int : ∫ x in C k, f x ∂μ =
        ((M ^ n : ℕ) : ℝ)⁻¹ * ∑ _ ∈ cubicSet n M, ∫ x in C k, f x ∂μ := by
      rw [Finset.sum_const, card_cubicSet, nsmul_eq_mul]
      have hpos : ((M ^ n : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hconst_int, hsum_int, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Finset.sum_sub_distrib]
    calc ((M ^ n : ℕ) : ℝ)⁻¹ *
          |∑ z ∈ cubicSet n M, (∫ x in C k, f x ∂μ - ∫ x in C k, f (z +ᵥ x) ∂μ)|
      _ ≤ ((M ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubicSet n M,
            |∫ x in C k, f x ∂μ - ∫ x in C k, f (z +ᵥ x) ∂μ| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((M ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubicSet n M,
            ∫ x in symmDiff (z +ᵥ C k) (C k), |f x| ∂μ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ ?_) (by positivity)
          rw [hshift_eq z, abs_sub_comm]
          exact abs_setIntegral_sub_setIntegral_le_symmDiff
            ((measurableEmbedding_const_vadd z).measurableSet_image.mpr (hCm k)) (hCm k) hf
      _ < ε / 3 := hK₁ k hk1
  have hterm2 : |∫ x in C k, cubicErgodicAverage n M f x ∂μ - (μ (C k)).toReal * ∫ y, f y ∂μ| <
      ε / 3 := by
    have hconst_set : ∫ _ in C k, (∫ y, f y ∂μ) ∂μ = (μ (C k)).toReal * ∫ y, f y ∂μ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    rw [← hconst_set, ← integral_sub (integrable_cubicErgodicAverage M hf).integrableOn
      (integrable_const _).integrableOn]
    calc |∫ x in C k, (cubicErgodicAverage n M f x - ∫ y, f y ∂μ) ∂μ|
      _ ≤ ∫ x in C k, |cubicErgodicAverage n M f x - ∫ y, f y ∂μ| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, |cubicErgodicAverage n M f x - ∫ y, f y ∂μ| ∂μ :=
          setIntegral_le_integral
            ((integrable_cubicErgodicAverage M hf).sub (integrable_const _)).norm
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
      _ < ε / 3 := hM_bound
  have hterm3 : |(μ (C k)).toReal * ∫ y, f y ∂μ - c * ∫ y, f y ∂μ| < ε / 3 := by
    simpa [Real.dist_eq] using hK₂ k hk2
  rw [Real.dist_eq]
  have hsplit : ∫ x in C k, f x ∂μ - c * ∫ x, f x ∂μ =
      (∫ x in C k, f x ∂μ - ∫ x in C k, cubicErgodicAverage n M f x ∂μ) +
        (∫ x in C k, cubicErgodicAverage n M f x ∂μ - (μ (C k)).toReal * ∫ y, f y ∂μ) +
        ((μ (C k)).toReal * ∫ y, f y ∂μ - c * ∫ y, f y ∂μ) := by ring
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans_lt (by linarith)

/-- Symmetric difference bound for a fixed shift `z` of a Rokhlin cube tower
`U = ⋃ w ∈ cubicSet n h, w +ᵥ B`: for `h ≥ 1` and `K = Finset.univ.sup (fun i ↦ (z i).natAbs)`,
`μ (symmDiff (z +ᵥ U) U) ≤ 2 * ENNReal.ofReal ((1 + 2 * (K : ℝ) / (h : ℝ)) ^ n - 1)`. -/
theorem measure_vadd_tower_symmDiff_le {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableConstVAdd (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [VAddInvariantMeasure (Fin n → ℤ) X μ]
    {h : ℕ} (hh : 1 ≤ h) {B : Set X} (hBm : MeasurableSet B)
    (hBdisj : Pairwise (Disjoint on fun w : cubeBox n h ↦ w.1 +ᵥ B))
    (z : Fin n → ℤ) :
    let U : Set X := ⋃ w ∈ cubicSet n h, w +ᵥ B
    let K : ℕ := Finset.univ.sup fun i : Fin n ↦ (z i).natAbs
    μ (symmDiff (z +ᵥ U) U) ≤
      2 * ENNReal.ofReal ((1 + 2 * (K : ℝ) / (h : ℝ)) ^ n - 1) := by
  intro U K
  let outerBox : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦
    Finset.Icc (1 - (K : ℤ)) ((h : ℤ) + (K : ℤ))
  let diffBox : Finset (Fin n → ℤ) := outerBox \ cubicSet n h
  have hK_le : ∀ i : Fin n, (z i).natAbs ≤ K :=
    fun i ↦ Finset.le_sup (f := fun j : Fin n ↦ (z j).natAbs) (Finset.mem_univ i)
  have hsub_outer : cubicSet n h ⊆ outerBox := by
    intro w hw
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
    have hwi := (mem_cubicSet_iff n h w).mp hw i
    omega
  have hdiff1 : (z +ᵥ U) \ U ⊆ ⋃ d ∈ diffBox, d +ᵥ B := by
    rintro x ⟨⟨y, hy, rfl⟩, hxU⟩
    rcases mem_iUnion₂.mp hy with ⟨w, hw, b, hbB, rfl⟩
    have hzw_outer : z + w ∈ outerBox := by
      refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
      have hwi := (mem_cubicSet_iff n h w).mp hw i
      have hzi := abs_le.mp (Int.natCast_natAbs (z i) ▸ Int.ofNat_le.mpr (hK_le i))
      dsimp only [Pi.add_apply]
      omega
    have hzw_not : z + w ∉ cubicSet n h := fun hzwc ↦
      hxU (mem_iUnion₂.mpr ⟨z + w, hzwc, b, hbB, add_vadd z w b⟩)
    exact mem_iUnion₂.mpr ⟨z + w, Finset.mem_sdiff.mpr ⟨hzw_outer, hzw_not⟩,
      b, hbB, add_vadd z w b⟩
  have hdiff2 : U \ (z +ᵥ U) ⊆ ⋃ d ∈ diffBox, (z + d) +ᵥ B := by
    rintro x ⟨hxU, hxzU⟩
    rcases mem_iUnion₂.mp hxU with ⟨w, hw, b, hbB, rfl⟩
    have hwz_outer : w - z ∈ outerBox := by
      refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
      have hwi := (mem_cubicSet_iff n h w).mp hw i
      have hzi := abs_le.mp (Int.natCast_natAbs (z i) ▸ Int.ofNat_le.mpr (hK_le i))
      dsimp only [Pi.sub_apply]
      omega
    have hwz_not : w - z ∉ cubicSet n h := by
      intro hwzc
      apply hxzU
      refine ⟨(w - z) +ᵥ b, mem_iUnion₂.mpr ⟨w - z, hwzc, b, hbB, rfl⟩, ?_⟩
      dsimp only
      rw [vadd_vadd]
      congr 1; abel_nf
    refine mem_iUnion₂.mpr ⟨w - z, Finset.mem_sdiff.mpr ⟨hwz_outer, hwz_not⟩, b, hbB, ?_⟩
    dsimp only
    congr 1; abel_nf
  have hU_meas : μ U = ((h ^ n : ℕ) : ℝ≥0∞) * μ B := by
    calc μ U = ∑ w ∈ cubicSet n h, μ (w +ᵥ B) :=
          measure_biUnion_finset
            (fun w₁ hw₁ w₂ hw₂ hne ↦ hBdisj (show (⟨w₁, hw₁⟩ : cubeBox n h) ≠ ⟨w₂, hw₂⟩ from
              fun heq ↦ hne (congrArg Subtype.val heq)))
            (fun w _ ↦ (measurableEmbedding_const_vadd w).measurableSet_image.mpr hBm)
      _ = ∑ _ ∈ cubicSet n h, μ B := Finset.sum_congr rfl fun w _ ↦ measure_vadd (μ := μ) w B
      _ = ((h ^ n : ℕ) : ℝ≥0∞) * μ B := by
          rw [Finset.sum_const, card_cubicSet, nsmul_eq_mul]
  have hdiffBox_card : diffBox.card = (h + 2 * K) ^ n - h ^ n := by
    rw [Finset.card_sdiff_of_subset hsub_outer, card_cubicSet, Fintype.card_piFinset]
    have hc : (Finset.Icc (1 - (K : ℤ)) ((h : ℤ) + (K : ℤ))).card = h + 2 * K := by
      rw [Int.card_Icc]
      omega
    rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpiece_le : ((diffBox.card : ℕ) : ℝ≥0∞) * μ B ≤
      ENNReal.ofReal ((1 + 2 * (K : ℝ) / (h : ℝ)) ^ n - 1) := by
    have hpow_le : h ^ n ≤ (h + 2 * K) ^ n := Nat.pow_le_pow_left (by omega) n
    have hB_bound : (((h ^ n : ℕ) : ℝ)) * (μ B).toReal ≤ 1 := by
      have h1 : ((h ^ n : ℕ) : ℝ≥0∞) * μ B ≤ 1 := by
        rw [← hU_meas]
        exact prob_le_one
      have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h2
    have hnonneg : 0 ≤ (((h + 2 * K : ℕ) : ℝ) ^ n - ((h : ℕ) : ℝ) ^ n) := by
      have hle : ((h : ℕ) : ℝ) ≤ ((h + 2 * K : ℕ) : ℝ) := by
        exact_mod_cast (by omega : h ≤ h + 2 * K)
      exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hle n)
    have hsub_cast : ENNReal.ofReal (((h + 2 * K : ℕ) : ℝ) ^ n - ((h : ℕ) : ℝ) ^ n) =
        ((diffBox.card : ℕ) : ℝ≥0∞) := by
      have hsub_eq : (((h + 2 * K : ℕ) : ℝ) ^ n - ((h : ℕ) : ℝ) ^ n) =
          ((diffBox.card : ℕ) : ℝ) := by
        rw [hdiffBox_card, Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow]
      rw [hsub_eq, ENNReal.ofReal_natCast]
    have hprod_le : (((diffBox.card : ℕ) : ℝ≥0∞) * μ B).toReal ≤
        (1 + 2 * (K : ℝ) / (h : ℝ)) ^ n - 1 := by
      rw [← hsub_cast, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnonneg]
      have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
      have hhn_pos : (0 : ℝ) < ((h : ℝ) ^ n) := by positivity
      have hratio : (((h + 2 * K : ℕ) : ℝ) ^ n - ((h : ℕ) : ℝ) ^ n) * (μ B).toReal ≤
          (((h + 2 * K : ℕ) : ℝ) ^ n - ((h : ℕ) : ℝ) ^ n) / ((h : ℝ) ^ n) := by
        have h1 : (((h + 2 * K : ℕ) : ℝ) ^ n - ((h : ℕ) : ℝ) ^ n) * (μ B).toReal ≤
            (((h + 2 * K : ℕ) : ℝ) ^ n - ((h : ℕ) : ℝ) ^ n) * (1 / ((h : ℝ) ^ n)) := by
          refine mul_le_mul_of_nonneg_left ?_ hnonneg
          rw [le_div_iff₀' hhn_pos]
          simpa [Nat.cast_pow] using hB_bound
        exact h1.trans_eq (mul_one_div _ _)
      have hdiv_eq : (((h + 2 * K : ℕ) : ℝ) ^ n - ((h : ℕ) : ℝ) ^ n) / ((h : ℝ) ^ n) =
          (1 + 2 * (K : ℝ) / (h : ℝ)) ^ n - 1 := by
        rw [sub_div, div_self hhn_pos.ne', ← div_pow]
        congr 2
        push_cast
        field_simp [hh_pos.ne']
      exact hratio.trans_eq hdiv_eq
    calc ((diffBox.card : ℕ) : ℝ≥0∞) * μ B
      _ = ENNReal.ofReal (((diffBox.card : ℕ) : ℝ≥0∞) * μ B).toReal :=
          (ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (measure_ne_top μ B))).symm
      _ ≤ ENNReal.ofReal ((1 + 2 * (K : ℝ) / (h : ℝ)) ^ n - 1) :=
          ENNReal.ofReal_le_ofReal hprod_le
  have hμ1 : μ ((z +ᵥ U) \ U) ≤ ((diffBox.card : ℕ) : ℝ≥0∞) * μ B := by
    calc μ ((z +ᵥ U) \ U)
      _ ≤ μ (⋃ d ∈ diffBox, d +ᵥ B) := measure_mono hdiff1
      _ ≤ ∑ d ∈ diffBox, μ (d +ᵥ B) := measure_biUnion_finset_le _ _
      _ = ∑ _ ∈ diffBox, μ B := Finset.sum_congr rfl fun d _ ↦ measure_vadd (μ := μ) d B
      _ = ((diffBox.card : ℕ) : ℝ≥0∞) * μ B := by rw [Finset.sum_const, nsmul_eq_mul]
  have hμ2 : μ (U \ (z +ᵥ U)) ≤ ((diffBox.card : ℕ) : ℝ≥0∞) * μ B := by
    calc μ (U \ (z +ᵥ U))
      _ ≤ μ (⋃ d ∈ diffBox, (z + d) +ᵥ B) := measure_mono hdiff2
      _ ≤ ∑ d ∈ diffBox, μ ((z + d) +ᵥ B) := measure_biUnion_finset_le _ _
      _ = ∑ _ ∈ diffBox, μ B := Finset.sum_congr rfl fun d _ ↦ measure_vadd (μ := μ) (z + d) B
      _ = ((diffBox.card : ℕ) : ℝ≥0∞) * μ B := by rw [Finset.sum_const, nsmul_eq_mul]
  calc μ (symmDiff (z +ᵥ U) U)
    _ ≤ μ ((z +ᵥ U) \ U) + μ (U \ (z +ᵥ U)) := measure_union_le _ _
    _ ≤ ((diffBox.card : ℕ) : ℝ≥0∞) * μ B + ((diffBox.card : ℕ) : ℝ≥0∞) * μ B :=
        add_le_add hμ1 hμ2
    _ = 2 * (((diffBox.card : ℕ) : ℝ≥0∞) * μ B) := (two_mul _).symm
    _ ≤ 2 * ENNReal.ofReal ((1 + 2 * (K : ℝ) / (h : ℝ)) ^ n - 1) :=
        mul_le_mul_of_nonneg_left hpiece_le zero_le

/-- Combined Lemma 2 + Lemma 3 integral approximation (`aa25arx.tex:92–96`): for `n ≥ 1`, an
ergodic, essentially free measure-preserving `Fin n → ℤ`-action on a countably separated
atomless probability space `(X, μ)`, any `f ∈ L^1(X, μ)`, any `a ∈ (0, 1)`, any `η > 0`, and
any lower height bound `H₀ : ℕ`, there exist `h ≥ max 1 H₀` and a measurable base `B` whose
translates `{w +ᵥ B : w ∈ cubicSet n h}` are pairwise disjoint and cover a tower `U` of measure
`ENNReal.ofReal a` such that `C = Set.univ \ U` satisfies
`|∫ x in C, f x ∂μ - (1 - a) * ∫ x, f x ∂μ| < η`. -/
theorem exists_rokhlin_cube_tower_setIntegral_close {n : ℕ} (hn : 1 ≤ n) {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableVAdd₂ (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [ErgodicVAdd (Fin n → ℤ) X μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    {f : X → ℝ} (hf : Integrable f μ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {η : ℝ} (hη : 0 < η) (H₀ : ℕ) :
    ∃ (h : ℕ) (B : Set X), max 1 H₀ ≤ h ∧ MeasurableSet B ∧
      Pairwise (Disjoint on fun w : cubeBox n h ↦ w.1 +ᵥ B) ∧
      μ (⋃ w ∈ cubicSet n h, w +ᵥ B) = ENNReal.ofReal a ∧
      |∫ x in Set.univ \ ⋃ w ∈ cubicSet n h, w +ᵥ B, f x ∂μ - (1 - a) * ∫ x, f x ∂μ| < η := by
  let hseq : ℕ → ℕ := fun k ↦ max 1 H₀ + k
  have hh_ge : ∀ k : ℕ, max 1 H₀ ≤ hseq k := fun k ↦ Nat.le_add_right _ k
  have hh_pos : ∀ k : ℕ, 1 ≤ hseq k := fun k ↦ (le_max_left 1 H₀).trans (hh_ge k)
  have hex : ∀ k : ℕ, ∃ B : Set X, MeasurableSet B ∧
      Pairwise (Disjoint on fun w : cubeBox n (hseq k) ↦ w.1 +ᵥ B) ∧
      μ (⋃ w ∈ cubicSet n (hseq k), w +ᵥ B) = ENNReal.ofReal a :=
    fun k ↦ MeasureTheory.exists_rokhlin_cube_tower_measure_eq hn hfree (hh_pos k) ha0 ha1
  choose B hBm hBdisj hUmeas using hex
  let U : ℕ → Set X := fun k ↦ ⋃ w ∈ cubicSet n (hseq k), w +ᵥ B k
  let C : ℕ → Set X := fun k ↦ Set.univ \ U k
  have hUm : ∀ k : ℕ, MeasurableSet (U k) := fun k ↦
    MeasurableSet.biUnion (cubicSet n (hseq k)).countable_toSet fun w _ ↦
      (measurableEmbedding_const_vadd w).measurableSet_image.mpr (hBm k)
  have hCm : ∀ k : ℕ, MeasurableSet (C k) := fun k ↦ MeasurableSet.univ.diff (hUm k)
  have hCmeas : ∀ k : ℕ, μ (C k) = ENNReal.ofReal (1 - a) := by
    intro k
    have hsum : μ (C k) + μ (U k) = 1 := by
      have h1 := measure_sdiff_add_inter (μ := μ) Set.univ (hUm k)
      rwa [Set.univ_inter, measure_univ] at h1
    have h1a : ENNReal.ofReal (1 - a) = 1 - ENNReal.ofReal a := by
      rw [ENNReal.ofReal_sub 1 ha0.le, ENNReal.ofReal_one]
    rw [h1a]
    calc μ (C k)
      _ = (μ (C k) + μ (U k)) - μ (U k) :=
          (ENNReal.add_sub_cancel_right (hUmeas k ▸ ENNReal.ofReal_ne_top)).symm
      _ = 1 - ENNReal.ofReal a := by rw [hsum, hUmeas k]
  have hinv : ∀ z : Fin n → ℤ,
      Tendsto (fun k : ℕ ↦ μ (symmDiff (z +ᵥ C k) (C k))) atTop (𝓝 0) := by
    intro z
    let K : ℕ := Finset.univ.sup fun i : Fin n ↦ (z i).natAbs
    have hsymm_eq : ∀ k : ℕ, symmDiff (z +ᵥ C k) (C k) = symmDiff (z +ᵥ U k) (U k) := by
      intro k
      have hcomp : z +ᵥ C k = Set.univ \ (z +ᵥ U k) := by
        ext x
        simp only [C, Set.mem_sdiff, Set.mem_univ, true_and, mem_vadd_set_iff_neg_vadd_mem]
      rw [hcomp]
      ext x
      simp only [C, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_univ, true_and]
      tauto
    have hlim : Tendsto (fun k : ℕ ↦
        2 * ENNReal.ofReal ((1 + 2 * (K : ℝ) / (hseq k : ℝ)) ^ n - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 2 * (K : ℝ) / (hseq k : ℝ)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        have hcast : Tendsto (fun k : ℕ ↦ ((max 1 H₀ : ℝ) + (k : ℝ))) atTop atTop :=
          tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop
        simpa [hseq, Nat.cast_add] using hcast
      have h2 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) + 2 * (K : ℝ) / (hseq k : ℝ)) ^ n - 1) atTop
          (𝓝 (((1 : ℝ) + 0) ^ n - 1)) :=
        ((tendsto_const_nhds.add h1).pow n).sub tendsto_const_nhds
      have h3 : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal ((1 + 2 * (K : ℝ) / (hseq k : ℝ)) ^ n - 1)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        simpa using h2
      simpa using ENNReal.Tendsto.const_mul h3 (Or.inr ENNReal.ofNat_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) (fun k ↦ ?_)
    rw [hsymm_eq k]
    exact measure_vadd_tower_symmDiff_le (hh_pos k) (hBm k) (hBdisj k) z
  have hlim_int := tendsto_setIntegral_of_tendsto_measure_vadd_symmDiff hCm
    (sub_nonneg.mpr ha1.le) (tendsto_const_nhds.congr fun k ↦ (hCmeas k).symm) hinv hf
  rw [Metric.tendsto_atTop] at hlim_int
  obtain ⟨k, hk⟩ := hlim_int η hη
  refine ⟨hseq k, B k, hh_ge k, hBm k, hBdisj k, hUmeas k, ?_⟩
  simpa [C, U, Real.dist_eq] using hk k le_rfl

/-- **Lemma 2 (`Лемма 2`, `aa25arx.tex:57–58`)**: Rokhlin cube tower lemma for essentially free
measure-preserving $\mathbb{Z}^n$-actions ($n \ge 1$) on a countably separated atomless
probability space $(X, \mu)$: for every $h \ge 1$ and $a \in (0, 1)$, there exists a measurable
base $B$ whose translates $\{w +ᵥ B : w \in Q_h\}$ are pairwise disjoint and cover a tower
$U = \bigsqcup_{w \in Q_h} (w +ᵥ B)$ of measure $\mu(U) = \mathrm{ENNReal.ofReal}\, a$. -/
theorem exists_rokhlin_cube_tower {n : ℕ} (hn : 1 ≤ n) {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [AddAction (Fin n → ℤ) X]
    [MeasurableConstVAdd (Fin n → ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    [VAddInvariantMeasure (Fin n → ℤ) X μ]
    (hfree : ∀ z : Fin n → ℤ, z ≠ 0 → μ {x : X | z +ᵥ x = x} = 0)
    {h : ℕ} (hh : 1 ≤ h) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ B : Set X, MeasurableSet B ∧
      Pairwise (Disjoint on fun w : cubicSet n h ↦ w.1 +ᵥ B) ∧
      μ (⋃ w ∈ cubicSet n h, w +ᵥ B) = ENNReal.ofReal a :=
  MeasureTheory.exists_rokhlin_cube_tower_measure_eq hn hfree hh ha0 ha1

/-- Uniform-in-tail convergence of cubic ergodic averages off a small exceptional set: given
`f ∈ L¹(X, μ)`, `M₀ : ℕ`, `η > 0`, and `δ > 0`, there exist `N₁ > M₀` and a measurable set `E`
with `μ E < ENNReal.ofReal δ` such that `|A(x, N, f) - ∫ f dμ| < η` for all `x ∉ E` and all
`N ≥ N₁`. -/
theorem exists_cubicErgodicAverage_forall_ge_lt {n : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Fin n → ℤ) X] [MeasurableVAdd₂ (Fin n → ℤ) X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicVAdd (Fin n → ℤ) X μ]
    {f : X → ℝ} (hf : Integrable f μ) (M₀ : ℕ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (N₁ : ℕ) (E : Set X), M₀ < N₁ ∧ MeasurableSet E ∧ μ E < ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ N : ℕ, N₁ ≤ N →
        |cubicErgodicAverage n N f x - ∫ y, f y ∂μ| < η := by
  classical
  let f_meas : X → ℝ := hf.aestronglyMeasurable.mk f
  have hf_ae : f =ᵐ[μ] f_meas := hf.aestronglyMeasurable.ae_eq_mk
  have hf_meas : Measurable f_meas := hf.aestronglyMeasurable.measurable_mk
  have havg_meas : ∀ N : ℕ, Measurable (cubicErgodicAverage n N f_meas) := by
    intro N
    have heq : cubicErgodicAverage n N f_meas =
        fun x : X ↦ ((N ^ n : ℕ) : ℝ)⁻¹ * ∑ z ∈ cubicSet n N, f_meas (z +ᵥ x) :=
      funext fun x ↦ cubicErgodicAverage_apply n N f_meas x
    rw [heq]
    exact (Finset.measurable_fun_sum _ fun z _ ↦
      hf_meas.comp (measurable_const_vadd z)).const_mul _
  let N_null : Set X := ⋃ z : Fin n → ℤ, {x : X | f (z +ᵥ x) ≠ f_meas (z +ᵥ x)}
  have hN_null_zero : μ N_null = 0 := by
    refine measure_iUnion_null fun z ↦ ?_
    exact ae_iff.mp ((measurePreserving_vadd_left (μ :=
      μ) z).quasiMeasurePreserving.ae_eq_comp hf_ae)
  let N_meas : Set X := toMeasurable μ N_null
  have hNm : MeasurableSet N_meas := measurableSet_toMeasurable μ N_null
  have hN0 : μ N_meas = 0 := (measure_toMeasurable N_null).trans hN_null_zero
  have havg_eq_of_not_mem : ∀ {x : X}, x ∉ N_meas → ∀ N : ℕ,
      cubicErgodicAverage n N f x = cubicErgodicAverage n N f_meas x := by
    intro x hx N
    simp only [cubicErgodicAverage_apply]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_contra hne
    exact hx (subset_toMeasurable μ N_null (mem_iUnion.mpr ⟨z, hne⟩))
  let bad : ℕ → Set X := fun N ↦ {x : X | η ≤ |cubicErgodicAverage n N f_meas x - ∫ y, f y ∂μ|}
  have hbad_m : ∀ N : ℕ, MeasurableSet (bad N) := fun N ↦
    measurableSet_le measurable_const ((havg_meas N).sub measurable_const).norm
  let badTail : ℕ → Set X := fun K ↦ ⋃ N ∈ Set.Ici K, bad N
  have hbadTail_m : ∀ K : ℕ, MeasurableSet (badTail K) := fun K ↦
    MeasurableSet.biUnion (Set.Ici K).to_countable fun N _ ↦ hbad_m N
  have hbadTail_anti : Antitone badTail := fun K₁ K₂ hK x hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨N, hN, hxN⟩
    exact mem_iUnion₂.mpr ⟨N, le_trans hK hN, hxN⟩
  have hinter_zero : μ (⋂ K : ℕ, badTail K) = 0 := by
    have hae := tendsto_cubicErgodicAverage_ae (n := n) hf
    have hsub : (⋂ K : ℕ, badTail K) \ N_meas ⊆
        {x : X | ¬ Tendsto (fun N : ℕ ↦ cubicErgodicAverage n N f x) atTop (𝓝 (∫ y, f y ∂μ))} := by
      rintro x ⟨hxInter, hxN⟩ htend
      rw [Metric.tendsto_atTop] at htend
      obtain ⟨K, hK⟩ := htend η hη
      rcases mem_iUnion₂.mp (mem_iInter.mp hxInter K) with ⟨N, hKN, hxbad⟩
      have hlt : |cubicErgodicAverage n N f x - ∫ y, f y ∂μ| < η := by
        simpa [Real.dist_eq] using hK N hKN
      rw [havg_eq_of_not_mem hxN N] at hlt
      exact not_lt_of_ge hxbad hlt
    have hdiff_zero : μ ((⋂ K : ℕ, badTail K) \ N_meas) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae)
    have hunion : ⋂ K : ℕ, badTail K ⊆ ((⋂ K : ℕ, badTail K) \ N_meas) ∪ N_meas :=
      fun x hx ↦ by
        by_cases hxN : x ∈ N_meas
        · exact Or.inr hxN
        · exact Or.inl ⟨hx, hxN⟩
    exact le_antisymm ((measure_mono hunion).trans
      ((measure_union_le _ _).trans (by rw [hdiff_zero, hN0, add_zero]))) zero_le
  have hlim : Tendsto (fun K : ℕ ↦ μ (badTail K)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop
      (fun K ↦ (hbadTail_m K).nullMeasurableSet) hbadTail_anti ⟨0, measure_ne_top μ _⟩
    rwa [hinter_zero] at h1
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ)))
  let N₁ : ℕ := max K₀ (M₀ + 1)
  let E : Set X := badTail N₁ ∪ N_meas
  refine ⟨N₁, E, Nat.lt_of_lt_of_le (Nat.lt_succ_self M₀) (le_max_right _ _),
    (hbadTail_m N₁).union hNm, ?_, fun x hxE N hN ↦ ?_⟩
  · calc μ E
      _ ≤ μ (badTail N₁) + μ N_meas := measure_union_le _ _
      _ = μ (badTail N₁) := by rw [hN0, add_zero]
      _ ≤ μ (badTail K₀) := measure_mono (hbadTail_anti (le_max_left _ _))
      _ < ENNReal.ofReal δ := hK₀ K₀ le_rfl
  · have hxTail : x ∉ badTail N₁ := fun h ↦ hxE (Or.inl h)
    have hxN : x ∉ N_meas := fun h ↦ hxE (Or.inr h)
    have hxBad : x ∉ bad N := fun h ↦ hxTail (mem_iUnion₂.mpr ⟨N, hN, h⟩)
    rw [havg_eq_of_not_mem hxN N]
    exact not_le.mp hxBad

end

end Papers.arxiv_2508_00463

