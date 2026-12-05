module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Riabinin, Egor Shulgin, Kaja
   Gruntkowska, Peter Richtárik, "Gluon: Making Muon & Scion Great Again! (Bridging Theory and
   Practice of LMO-based Optimizers for LLMs)", arXiv:2505.13416 (v1),
   https://arxiv.org/abs/2505.13416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Probability.Independence.DisjointBlocks
public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Probability.Independence.IIDSample
public import Papers.arxiv_2505_13416.BallLMO

/-!
# Problem Setup, Assumptions 1–4, and Deterministic & Stochastic Gluon Trajectories

This module formalizes the optimization problem setup (`eq:problem`), Assumptions 1–4, bridges to
canonical `TauCeti` / `PaperLib` predicates, and Algorithms 1–2 of `arXiv:2505.13416v1`:

1. **Layer gradients and initial suboptimality**: `layerGrad f X i := gradient f X i` on the
   product space `PiLp 2 S`, inner-product decomposition, and `initSuboptimality`
   (`Δ⁰ := f(X⁰) - inf_X f(X)`).
2. **Assumptions 1–4 and canonical bridges**:
   * `IsLayerwiseL0L1Smooth`: Assumption 1 (`ass:generalized-smoothness`), plus continuity and
     linear growth of layer gradients.
   * `IsUnbiasedBoundedVar`: Assumption 2 (`ass:bounded_var`).
   * `IsLayerwisePL`: Assumption 3 (`ass:pl`), plus exact equivalence with
     `TauCeti.IsPolyakLojasiewicz` under Euclidean layer norms (`arxiv.tex:829`).
   * `IsUnbiasedBoundedRelVar`: Assumption 4 (`ass:grad_stochastic`), plus bridge to Definition 6
     (`def:contractive_compr`, `Optimization.IsContractiveCompressor`).
3. **Algorithms 2 & 1**: `IsDetGluonTrajectory`, `detAdaptiveStepsize`, `detGluonIter`,
   `IsStochGluonTrajectory`, `stochAdaptiveStepsize`, `stochGluonIter` / `stochGluonMom`, and
   `blockSigma`-adapted Fubini independence lemmas for `ProbabilityTheory.IsIIDSample`.

## Main declarations

* `Papers.arxiv_2505_13416.layerGrad`, `Papers.arxiv_2505_13416.initSuboptimality`
* `Papers.arxiv_2505_13416.IsLayerwiseL0L1Smooth` (`ass:generalized-smoothness`)
* `Papers.arxiv_2505_13416.IsUnbiasedBoundedVar` (`ass:bounded_var`)
* `Papers.arxiv_2505_13416.IsLayerwisePL` (`ass:pl`),
  `Papers.arxiv_2505_13416.isLayerwisePL_normSeminorm_iff`
* `Papers.arxiv_2505_13416.IsUnbiasedBoundedRelVar` (`ass:grad_stochastic`),
  `Papers.arxiv_2505_13416.isContractiveCompressor_of_ae_relBound` (`def:contractive_compr`)
* `Papers.arxiv_2505_13416.IsDetGluonTrajectory` (`algo:deterministic`),
  `Papers.arxiv_2505_13416.IsStochGluonTrajectory` (`algo:stochastic`)

## Source correspondence

* `arxiv.tex` (`arXiv:2505.13416v1`):
  - Lines 91–115: `IsStochGluonTrajectory`, `stochGluonIter`.
  - Lines 118–126: `layerGrad`, `initSuboptimality`.
  - Lines 189–195: `IsLayerwiseL0L1Smooth`.
  - Lines 327–332: `IsUnbiasedBoundedVar`.
  - Lines 595–616: `IsDetGluonTrajectory`, `detGluonIter`.
  - Lines 821–829: `IsLayerwisePL`, `isLayerwisePL_normSeminorm_iff`.
  - Lines 913–932:
    `IsUnbiasedBoundedRelVar`, `isContractiveCompressor_of_ae_relBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_13416

open MeasureTheory ProbabilityTheory Optimization Set
open scoped InnerProductSpace NNReal ENNReal

/-! ### Layer Gradients and Initial Suboptimality (`eq:problem`) -/

section ProblemSetup

variable {ι : Type*}
variable {S : ι → Type*}

/-- Initial objective gap `Δ⁰ := f(X⁰) - inf_X f(X)` (`arXiv:2505.13416v1`, line 306). -/
noncomputable def initSuboptimality (f : PiLp 2 S → ℝ) (X0 : PiLp 2 S) : ℝ :=
  f X0 - sInf (Set.range f)

lemma initSuboptimality_def (f : PiLp 2 S → ℝ) (X0 : PiLp 2 S) :
    initSuboptimality f X0 = f X0 - sInf (Set.range f) := by
  rfl

lemma sInf_range_le_apply {f : PiLp 2 S → ℝ} (hbdd : BddBelow (Set.range f)) (X : PiLp 2 S) :
    sInf (Set.range f) ≤ f X :=
  csInf_le hbdd ⟨X, rfl⟩

lemma initSuboptimality_nonneg {f : PiLp 2 S → ℝ} (hbdd : BddBelow (Set.range f))
    (X0 : PiLp 2 S) : 0 ≤ initSuboptimality f X0 :=
  sub_nonneg.mpr (sInf_range_le_apply hbdd X0)

lemma sub_le_initSuboptimality {f : PiLp 2 S → ℝ} (hbdd : BddBelow (Set.range f))
    (X0 X : PiLp 2 S) : f X0 - f X ≤ initSuboptimality f X0 :=
  sub_le_sub_left (sInf_range_le_apply hbdd X) (f X0)

variable [Fintype ι] [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]

/-- Layer-`i` component `∇_i f(X)` of the Riesz gradient `gradient f X` on `PiLp 2 S`. -/
noncomputable def layerGrad [∀ i, CompleteSpace (S i)] (f : PiLp 2 S → ℝ) (X : PiLp 2 S)
    (i : ι) : S i :=
  gradient f X i

@[simp]
lemma layerGrad_apply [∀ i, CompleteSpace (S i)] (f : PiLp 2 S → ℝ) (X : PiLp 2 S) (i : ι) :
    layerGrad f X i = gradient f X i := by
  rfl

lemma inner_gradient_eq_sum_layerGrad [∀ i, CompleteSpace (S i)] (f : PiLp 2 S → ℝ)
    (X Z : PiLp 2 S) :
    ⟪gradient f X, Z⟫_ℝ = ∑ i : ι, ⟪layerGrad f X i, Z i⟫_ℝ := by
  rw [PiLp.inner_apply]
  rfl

end ProblemSetup

/-! ### Assumptions 1–4 and Bridges to Canonical Predicates -/

section Assumptions

variable {ι : Type*} [Fintype ι]
variable {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]

/-- **Assumption 1: Layer-wise `(L⁰, L¹)`-smoothness** (`arXiv:2505.13416v1`,
`ass:generalized-smoothness`, lines 189–195). -/
def IsLayerwiseL0L1Smooth [∀ i, CompleteSpace (S i)] (N : ∀ i, Seminorm ℝ (S i))
    (L0 L1 : ι → ℝ) (f : PiLp 2 S → ℝ) : Prop :=
  Differentiable ℝ f ∧ (∀ i, 0 ≤ L0 i ∧ 0 ≤ L1 i) ∧
    ∀ (i : ι) (X Y : PiLp 2 S),
      dualNorm (N i) (layerGrad f X i - layerGrad f Y i) ≤
        (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) * N i (X i - Y i)

lemma isLayerwiseL0L1Smooth_def [∀ i, CompleteSpace (S i)] (N : ∀ i, Seminorm ℝ (S i))
    (L0 L1 : ι → ℝ) (f : PiLp 2 S → ℝ) :
    IsLayerwiseL0L1Smooth N L0 L1 f =
      (Differentiable ℝ f ∧ (∀ i, 0 ≤ L0 i ∧ 0 ≤ L1 i) ∧
        ∀ (i : ι) (X Y : PiLp 2 S),
          dualNorm (N i) (layerGrad f X i - layerGrad f Y i) ≤
            (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) * N i (X i - Y i)) := by
  rfl

lemma IsLayerwiseL0L1Smooth.differentiable [∀ i, CompleteSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (h : IsLayerwiseL0L1Smooth N L0 L1 f) : Differentiable ℝ f :=
  h.1

lemma IsLayerwiseL0L1Smooth.L0_nonneg [∀ i, CompleteSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (h : IsLayerwiseL0L1Smooth N L0 L1 f) (i : ι) : 0 ≤ L0 i :=
  (h.2.1 i).1

lemma IsLayerwiseL0L1Smooth.L1_nonneg [∀ i, CompleteSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (h : IsLayerwiseL0L1Smooth N L0 L1 f) (i : ι) : 0 ≤ L1 i :=
  (h.2.1 i).2

lemma IsLayerwiseL0L1Smooth.dualNorm_layerGrad_sub_le [∀ i, CompleteSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (h : IsLayerwiseL0L1Smooth N L0 L1 f) (i : ι) (X Y : PiLp 2 S) :
    dualNorm (N i) (layerGrad f X i - layerGrad f Y i) ≤
      (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) * N i (X i - Y i) :=
  h.2.2 i X Y

/-- Linear growth of `dualNorm (N i) (layerGrad f Y i)` around any basepoint `X`. -/
theorem IsLayerwiseL0L1Smooth.dualNorm_layerGrad_le [∀ i, FiniteDimensional ℝ (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite) {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (i : ι) (X Y : PiLp 2 S) :
    dualNorm (N i) (layerGrad f Y i) ≤
      dualNorm (N i) (layerGrad f X i) +
        (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) * N i (X i - Y i) := by
  have htri : dualNorm (N i) (layerGrad f Y i) ≤
      dualNorm (N i) (layerGrad f X i) + dualNorm (N i) (layerGrad f X i - layerGrad f Y i) := by
    have h := dualNorm_add_le (hN i) (layerGrad f X i) (layerGrad f Y i - layerGrad f X i)
    rw [add_sub_cancel, ← neg_sub (layerGrad f X i) (layerGrad f Y i), dualNorm_neg] at h
    exact h
  exact htri.trans (add_le_add_right (hsmooth.dualNorm_layerGrad_sub_le i X Y) _)

/-- Layer gradients of a layer-wise `(L⁰, L¹)`-smooth function are continuous. -/
theorem IsLayerwiseL0L1Smooth.continuous_layerGrad [∀ i, FiniteDimensional ℝ (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite) {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) (i : ι) :
    Continuous (fun X ↦ layerGrad f X i) := by
  rw [continuous_iff_continuousAt]
  intro X
  rw [Metric.continuousAt_iff]
  intro ε hε
  set C := primalSupOnEuclidUnit (N i) *
    ((L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) * primalSupOnEuclidUnit (N i))
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    have hp := primalSupOnEuclidUnit_nonneg (hN i)
    have hL0 := hsmooth.L0_nonneg i
    have hL1 := hsmooth.L1_nonneg i
    have hd := dualNorm_nonneg (N i) (hN i) (layerGrad f X i)
    positivity
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun {Y} hY ↦ ?_⟩
  rw [dist_eq_norm] at hY ⊢
  have h1 : ‖layerGrad f Y i - layerGrad f X i‖ ≤
      primalSupOnEuclidUnit (N i) * dualNorm (N i) (layerGrad f X i - layerGrad f Y i) := by
    rw [norm_sub_rev]
    exact norm_le_primalSupOnEuclidUnit_mul_dualNorm (hN i) (layerGrad f X i - layerGrad f Y i)
  have h2 : dualNorm (N i) (layerGrad f X i - layerGrad f Y i) ≤
      (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) * N i (X i - Y i) :=
    hsmooth.dualNorm_layerGrad_sub_le i X Y
  have h3 : N i (X i - Y i) ≤ primalSupOnEuclidUnit (N i) * ‖Y - X‖ := by
    calc
      N i (X i - Y i) ≤ primalSupOnEuclidUnit (N i) * ‖X i - Y i‖ :=
        seminorm_le_primalSupOnEuclidUnit_mul_norm (hN i) (X i - Y i)
      _ = primalSupOnEuclidUnit (N i) * ‖(Y - X) i‖ := by
        rw [PiLp.sub_apply, norm_sub_rev]
      _ ≤ primalSupOnEuclidUnit (N i) * ‖Y - X‖ :=
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (Y - X) i)
          (primalSupOnEuclidUnit_nonneg (hN i))
  have hle : ‖layerGrad f Y i - layerGrad f X i‖ ≤ C * ‖Y - X‖ := by
    have hp := primalSupOnEuclidUnit_nonneg (hN i)
    have hL : 0 ≤ L0 i + L1 i * dualNorm (N i) (layerGrad f X i) := by
      have := hsmooth.L0_nonneg i
      have := hsmooth.L1_nonneg i
      have := dualNorm_nonneg (N i) (hN i) (layerGrad f X i)
      positivity
    calc
      ‖layerGrad f Y i - layerGrad f X i‖
          ≤ primalSupOnEuclidUnit (N i) *
              ((L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) * N i (X i - Y i)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hp)
      _ ≤ primalSupOnEuclidUnit (N i) *
            ((L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) *
              (primalSupOnEuclidUnit (N i) * ‖Y - X‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hL) hp
      _ = C * ‖Y - X‖ := by dsimp [C]; ring
  have hlt : (C + 1) * ‖Y - X‖ < ε := by
    have := mul_lt_mul_of_pos_left hY (show 0 < C + 1 by linarith)
    rwa [mul_div_cancel₀ ε (by linarith : C + 1 ≠ 0)] at this
  have hnn : 0 ≤ ‖Y - X‖ := norm_nonneg _
  linarith

/-- The full gradient `gradient f : PiLp 2 S → PiLp 2 S` is continuous under Assumption 1. -/
theorem IsLayerwiseL0L1Smooth.continuous_gradient [∀ i, FiniteDimensional ℝ (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite) {L0 L1 : ι → ℝ} {f : PiLp 2 S → ℝ}
    (hsmooth : IsLayerwiseL0L1Smooth N L0 L1 f) :
    Continuous (gradient f) := by
  have heq : gradient f = fun X ↦ WithLp.toLp 2 (fun i ↦ layerGrad f X i) := by
    ext X i; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 S).comp (continuous_pi fun i ↦ hsmooth.continuous_layerGrad hN i)

/-- **Assumption 2: Unbiased stochastic gradient with bounded non-Euclidean variance**
(`arXiv:2505.13416v1`, `ass:bounded_var`, lines 327–332). -/
def IsUnbiasedBoundedVar {Ξ : Type*} [MeasurableSpace Ξ]
    [∀ i, CompleteSpace (S i)] [∀ i, MeasurableSpace (S i)]
    (N : ∀ i, Seminorm ℝ (S i)) (D : Measure Ξ) (f : PiLp 2 S → ℝ)
    (g_stoch : Ξ → PiLp 2 S → PiLp 2 S) (σ : ℝ) : Prop :=
  Measurable (Function.uncurry g_stoch) ∧ 0 ≤ σ ∧
    (∀ X : PiLp 2 S, Integrable (fun ξ ↦ g_stoch ξ X) D ∧
      ∫ ξ, g_stoch ξ X ∂D = gradient f X) ∧
    ∀ (X : PiLp 2 S) (i : ι),
      Integrable (fun ξ ↦ dualNorm (N i) (g_stoch ξ X i - layerGrad f X i) ^ 2) D ∧
        ∫ ξ, dualNorm (N i) (g_stoch ξ X i - layerGrad f X i) ^ 2 ∂D ≤ σ ^ 2

lemma isUnbiasedBoundedVar_def {Ξ : Type*} [MeasurableSpace Ξ]
    [∀ i, CompleteSpace (S i)] [∀ i, MeasurableSpace (S i)]
    (N : ∀ i, Seminorm ℝ (S i)) (D : Measure Ξ) (f : PiLp 2 S → ℝ)
    (g_stoch : Ξ → PiLp 2 S → PiLp 2 S) (σ : ℝ) :
    IsUnbiasedBoundedVar N D f g_stoch σ =
      (Measurable (Function.uncurry g_stoch) ∧ 0 ≤ σ ∧
        (∀ X : PiLp 2 S, Integrable (fun ξ ↦ g_stoch ξ X) D ∧
          ∫ ξ, g_stoch ξ X ∂D = gradient f X) ∧
        ∀ (X : PiLp 2 S) (i : ι),
          Integrable (fun ξ ↦ dualNorm (N i) (g_stoch ξ X i - layerGrad f X i) ^ 2) D ∧
            ∫ ξ, dualNorm (N i) (g_stoch ξ X i - layerGrad f X i) ^ 2 ∂D ≤ σ ^ 2) := by
  rfl

lemma IsUnbiasedBoundedVar.integral_layer_eq {Ξ : Type*} [MeasurableSpace Ξ]
    [∀ i, FiniteDimensional ℝ (S i)] [∀ i, MeasurableSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} {D : Measure Ξ} {f : PiLp 2 S → ℝ}
    {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {σ : ℝ}
    (h : IsUnbiasedBoundedVar N D f g_stoch σ) (X : PiLp 2 S) (i : ι) :
    Integrable (fun ξ ↦ g_stoch ξ X i) D ∧ ∫ ξ, g_stoch ξ X i ∂D = layerGrad f X i := by
  have hint := (h.2.2.1 X).1
  have heq := (h.2.2.1 X).2
  let proj : PiLp 2 S →L[ℝ] S i := PiLp.proj (p := 2) (𝕜 := ℝ) S i
  refine ⟨proj.integrable_comp hint, ?_⟩
  have hmap : ∫ ξ, proj (g_stoch ξ X) ∂D = proj (∫ ξ, g_stoch ξ X ∂D) :=
    proj.integral_comp_comm hint
  simpa [proj, heq] using hmap

/-- **Assumption 3: Layer-wise Polyak–Łojasiewicz (PŁ) condition**
(`arXiv:2505.13416v1`, `ass:pl`, lines 821–827). -/
def IsLayerwisePL [∀ i, CompleteSpace (S i)] (N : ∀ i, Seminorm ℝ (S i)) (μ : ℝ)
    (f : PiLp 2 S → ℝ) : Prop :=
  0 < μ ∧ BddBelow (Set.range f) ∧
    ∀ X : PiLp 2 S,
      2 * μ * (f X - sInf (Set.range f)) ≤ ∑ i : ι, dualNorm (N i) (layerGrad f X i) ^ 2

lemma isLayerwisePL_def [∀ i, CompleteSpace (S i)] (N : ∀ i, Seminorm ℝ (S i)) (μ : ℝ)
    (f : PiLp 2 S → ℝ) :
    IsLayerwisePL N μ f =
      (0 < μ ∧ BddBelow (Set.range f) ∧
        ∀ X : PiLp 2 S,
          2 * μ * (f X - sInf (Set.range f)) ≤ ∑ i : ι, dualNorm (N i) (layerGrad f X i) ^ 2) := by
  rfl

/-- Equivalence between `IsLayerwisePL` under Euclidean layer norms `normSeminorm ℝ (S i)` and the
canonical Polyak–Łojasiewicz predicate `TauCeti.IsPolyakLojasiewicz` (`arXiv:2505.13416v1`,
line 829). -/
theorem isLayerwisePL_normSeminorm_iff [∀ i, FiniteDimensional ℝ (S i)] {μ : ℝ}
    {f : PiLp 2 S → ℝ} :
    IsLayerwisePL (fun i ↦ normSeminorm ℝ (S i)) μ f ↔
      BddBelow (Set.range f) ∧
        TauCeti.IsPolyakLojasiewicz μ (sInf (Set.range f)) f (gradient f) := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  constructor
  · rintro ⟨hμ, hbdd, hpl⟩
    refine ⟨hbdd, hμ, fun X ↦ ⟨sInf_range_le_apply hbdd X, ?_⟩⟩
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [dualNorm_normSeminorm] using hpl X
  · rintro ⟨hbdd, hμ, hpl⟩
    refine ⟨hμ, hbdd, fun X ↦ ?_⟩
    have h := (hpl X).2
    rw [PiLp.norm_sq_eq_of_L2] at h
    simpa [dualNorm_normSeminorm] using h

/-- **Assumption 4: Unbiased stochastic gradient with bounded relative variance**
(`arXiv:2505.13416v1`, `ass:grad_stochastic`, lines 913–919). -/
def IsUnbiasedBoundedRelVar {Ξ : Type*} [MeasurableSpace Ξ]
    [∀ i, CompleteSpace (S i)] [∀ i, MeasurableSpace (S i)]
    (N : ∀ i, Seminorm ℝ (S i)) (D : Measure Ξ) (f : PiLp 2 S → ℝ)
    (g_stoch : Ξ → PiLp 2 S → PiLp 2 S) (ζ : ℝ) : Prop :=
  Measurable (Function.uncurry g_stoch) ∧ 0 ≤ ζ ∧ ζ < 1 ∧
    (∀ X : PiLp 2 S, Integrable (fun ξ ↦ g_stoch ξ X) D ∧
      ∫ ξ, g_stoch ξ X ∂D = gradient f X) ∧
    ∀ X : PiLp 2 S, ∀ᵐ ξ ∂D, ∀ i : ι,
      dualNorm (N i) (g_stoch ξ X i - layerGrad f X i) ≤ ζ * dualNorm (N i) (g_stoch ξ X i)

lemma isUnbiasedBoundedRelVar_def {Ξ : Type*} [MeasurableSpace Ξ]
    [∀ i, CompleteSpace (S i)] [∀ i, MeasurableSpace (S i)]
    (N : ∀ i, Seminorm ℝ (S i)) (D : Measure Ξ) (f : PiLp 2 S → ℝ)
    (g_stoch : Ξ → PiLp 2 S → PiLp 2 S) (ζ : ℝ) :
    IsUnbiasedBoundedRelVar N D f g_stoch ζ =
      (Measurable (Function.uncurry g_stoch) ∧ 0 ≤ ζ ∧ ζ < 1 ∧
        (∀ X : PiLp 2 S, Integrable (fun ξ ↦ g_stoch ξ X) D ∧
          ∫ ξ, g_stoch ξ X ∂D = gradient f X) ∧
        ∀ X : PiLp 2 S, ∀ᵐ ξ ∂D, ∀ i : ι,
          dualNorm (N i) (g_stoch ξ X i - layerGrad f X i) ≤
            ζ * dualNorm (N i) (g_stoch ξ X i)) := by
  rfl

lemma IsUnbiasedBoundedRelVar.integral_layer_eq {Ξ : Type*} [MeasurableSpace Ξ]
    [∀ i, FiniteDimensional ℝ (S i)] [∀ i, MeasurableSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} {D : Measure Ξ} {f : PiLp 2 S → ℝ}
    {g_stoch : Ξ → PiLp 2 S → PiLp 2 S} {ζ : ℝ}
    (h : IsUnbiasedBoundedRelVar N D f g_stoch ζ) (X : PiLp 2 S) (i : ι) :
    Integrable (fun ξ ↦ g_stoch ξ X i) D ∧ ∫ ξ, g_stoch ξ X i ∂D = layerGrad f X i := by
  have hint := (h.2.2.2.1 X).1
  have heq := (h.2.2.2.1 X).2
  let proj : PiLp 2 S →L[ℝ] S i := PiLp.proj (p := 2) (𝕜 := ℝ) S i
  refine ⟨proj.integrable_comp hint, ?_⟩
  have hmap : ∫ ξ, proj (g_stoch ξ X) ∂D = proj (∫ ξ, g_stoch ξ X ∂D) :=
    proj.integral_comp_comm hint
  simpa [proj, heq] using hmap

/-- Pointwise dual-norm sandwich consequences of `dualNorm N (g - v) ≤ ζ * dualNorm N g`:
`(1 - ζ) * dualNorm N g ≤ dualNorm N v` and `dualNorm N v ≤ (1 + ζ) * dualNorm N g`. -/
theorem dualNorm_rel_bounds_of_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Seminorm ℝ E} (hN : N.IsDefinite) {g v : E} {ζ : ℝ}
    (hrel : dualNorm N (g - v) ≤ ζ * dualNorm N g) :
    (1 - ζ) * dualNorm N g ≤ dualNorm N v ∧ dualNorm N v ≤ (1 + ζ) * dualNorm N g := by
  have hlow : dualNorm N g ≤ dualNorm N v + dualNorm N (g - v) := by
    have h := dualNorm_add_le hN v (g - v)
    rwa [add_sub_cancel] at h
  have hhigh : dualNorm N v ≤ dualNorm N g + dualNorm N (g - v) := by
    have h := dualNorm_add_le hN g (v - g)
    rw [add_sub_cancel, ← neg_sub g v, dualNorm_neg] at h
    exact h
  exact ⟨by linarith, by linarith⟩

/-- **Bridge to Definition 6 (`def:contractive_compr`, `arXiv:2505.13416v1`, lines 924–932)**:
any stochastic operator `C : Ξ → H → H` satisfying an almost-sure relative error bound
`‖C ξ X - X‖ ≤ ζ * ‖X‖` with `0 ≤ ζ < 1` is a contractive compressor
`Optimization.IsContractiveCompressor C D (1 - ζ ^ 2)` with `1 - ζ ^ 2 ∈ (0, 1]`. -/
theorem isContractiveCompressor_of_ae_relBound {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] {D : Measure Ξ} [IsProbabilityMeasure D]
    {C : Ξ → H → H} {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hmeas : ∀ X : H, AEStronglyMeasurable (fun ξ ↦ C ξ X) D)
    (hrel : ∀ X : H, ∀ᵐ ξ ∂D, ‖C ξ X - X‖ ≤ ζ * ‖X‖) :
    0 < 1 - ζ ^ 2 ∧ 1 - ζ ^ 2 ≤ 1 ∧
      Optimization.IsContractiveCompressor C D (1 - ζ ^ 2) := by
  refine ⟨by nlinarith, by nlinarith [sq_nonneg ζ], ?_⟩
  rw [Optimization.isContractiveCompressor_iff]
  refine ⟨fun X ↦ ?_, fun X ↦ ?_⟩
  · refine MemLp.of_bound (hmeas X) ((1 + ζ) * ‖X‖) ?_
    filter_upwards [hrel X] with ξ hξ
    have htri : ‖C ξ X‖ ≤ ‖X‖ + ‖C ξ X - X‖ := by
      simpa using norm_add_le X (C ξ X - X)
    linarith
  · have hae_sq : ∀ᵐ ξ ∂D, ‖C ξ X - X‖ ^ 2 ≤ ζ ^ 2 * ‖X‖ ^ 2 := by
      filter_upwards [hrel X] with ξ hξ
      have h1 := norm_nonneg (C ξ X - X)
      have h2 : 0 ≤ ζ * ‖X‖ := mul_nonneg hζ0 (norm_nonneg X)
      nlinarith [sq_nonneg (ζ * ‖X‖ - ‖C ξ X - X‖)]
    have hint_lhs : Integrable (fun ξ ↦ ‖C ξ X - X‖ ^ 2) D := by
      refine Integrable.mono' (integrable_const (ζ ^ 2 * ‖X‖ ^ 2)) ?_ ?_
      · exact ((hmeas X).sub aestronglyMeasurable_const).norm.pow 2
      · filter_upwards [hae_sq] with ξ hξ
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hξ
    calc
      ∫ ξ, ‖C ξ X - X‖ ^ 2 ∂D ≤ ∫ _, ζ ^ 2 * ‖X‖ ^ 2 ∂D :=
        integral_mono_ae hint_lhs (integrable_const _) hae_sq
      _ = ζ ^ 2 * ‖X‖ ^ 2 := by simp
      _ = (1 - (1 - ζ ^ 2)) * ‖X‖ ^ 2 := by ring

end Assumptions

/-! ### Algorithms 2 & 1: Deterministic and Stochastic Gluon Trajectories -/

section DetAlgorithms

variable {ι : Type*} [Fintype ι]
variable {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]

/-- **Algorithm 2: Deterministic Gluon trajectory** (`arXiv:2505.13416v1`, `algo:deterministic`,
lines 595–616): at each iteration `k` and layer `i`, `X (k + 1) i` solves the ball LMO over
`seminormBall (N i) (X k i) (t k i)` for `layerGrad f (X k) i`. -/
def IsDetGluonTrajectory [∀ i, CompleteSpace (S i)] (N : ∀ i, Seminorm ℝ (S i))
    (f : PiLp 2 S → ℝ) (t : ℕ → ι → ℝ) (X : ℕ → PiLp 2 S) : Prop :=
  ∀ (k : ℕ) (i : ι),
    0 ≤ t k i ∧
      IsLinearMinOracle (seminormBall (N i) (X k i) (t k i)) (layerGrad f (X k) i) (X (k + 1) i)

lemma isDetGluonTrajectory_def [∀ i, CompleteSpace (S i)] (N : ∀ i, Seminorm ℝ (S i))
    (f : PiLp 2 S → ℝ) (t : ℕ → ι → ℝ) (X : ℕ → PiLp 2 S) :
    IsDetGluonTrajectory N f t X =
      (∀ (k : ℕ) (i : ι),
        0 ≤ t k i ∧
          IsLinearMinOracle (seminormBall (N i) (X k i) (t k i))
            (layerGrad f (X k) i) (X (k + 1) i)) := by
  rfl

/-- Adaptive deterministic stepsize
`t_i^k = ‖∇_i f(X^k)‖_{(i)⋆} / (L_i^0 + L_i^1 ‖∇_i f(X^k)‖_{(i)⋆})`
from Theorems 1, 3, and 5 (`arXiv:2505.13416v1`, lines 296, 671, 832). -/
noncomputable def detAdaptiveStepsize [∀ i, CompleteSpace (S i)] (N : ∀ i, Seminorm ℝ (S i))
    (L0 L1 : ι → ℝ) (f : PiLp 2 S → ℝ) (X : PiLp 2 S) (i : ι) : ℝ :=
  dualNorm (N i) (layerGrad f X i) /
    (L0 i + L1 i * dualNorm (N i) (layerGrad f X i))

lemma detAdaptiveStepsize_def [∀ i, CompleteSpace (S i)] (N : ∀ i, Seminorm ℝ (S i))
    (L0 L1 : ι → ℝ) (f : PiLp 2 S → ℝ) (X : PiLp 2 S) (i : ι) :
    detAdaptiveStepsize N L0 L1 f X i =
      dualNorm (N i) (layerGrad f X i) /
        (L0 i + L1 i * dualNorm (N i) (layerGrad f X i)) := by
  rfl

lemma detAdaptiveStepsize_nonneg [∀ i, FiniteDimensional ℝ (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite) {L0 L1 : ι → ℝ}
    (hL0 : ∀ i, 0 ≤ L0 i) (hL1 : ∀ i, 0 ≤ L1 i) (f : PiLp 2 S → ℝ) (X : PiLp 2 S) (i : ι) :
    0 ≤ detAdaptiveStepsize N L0 L1 f X i := by
  rw [detAdaptiveStepsize_def]
  have hd := dualNorm_nonneg (N i) (hN i) (layerGrad f X i)
  exact div_nonneg hd (add_nonneg (hL0 i) (mul_nonneg (hL1 i) hd))

/-- Canonical deterministic Gluon iterate sequence constructed via `canonicalUnitBallLMO`. -/
noncomputable def detGluonIter [∀ i, FiniteDimensional ℝ (S i)] (N : ∀ i, Seminorm ℝ (S i))
    (hN : ∀ i, (N i).IsDefinite) (f : PiLp 2 S → ℝ) (stepRule : ℕ → PiLp 2 S → ι → ℝ)
    (X0 : PiLp 2 S) : ℕ → PiLp 2 S
  | 0 => X0
  | k + 1 =>
    let Xk := detGluonIter N hN f stepRule X0 k
    WithLp.toLp 2 fun i ↦
      Xk i + stepRule k Xk i • canonicalUnitBallLMO (N i) (hN i) (layerGrad f Xk i)

@[simp]
lemma detGluonIter_zero [∀ i, FiniteDimensional ℝ (S i)] (N : ∀ i, Seminorm ℝ (S i))
    (hN : ∀ i, (N i).IsDefinite) (f : PiLp 2 S → ℝ) (stepRule : ℕ → PiLp 2 S → ι → ℝ)
    (X0 : PiLp 2 S) :
    detGluonIter N hN f stepRule X0 0 = X0 := by
  rfl

lemma isDetGluonTrajectory_detGluonIter [∀ i, FiniteDimensional ℝ (S i)]
    (N : ∀ i, Seminorm ℝ (S i)) (hN : ∀ i, (N i).IsDefinite) (f : PiLp 2 S → ℝ)
    (stepRule : ℕ → PiLp 2 S → ι → ℝ)
    (hstep : ∀ k X i, 0 ≤ stepRule k X i) (X0 : PiLp 2 S) :
    let X := detGluonIter N hN f stepRule X0
    IsDetGluonTrajectory N f (fun k i ↦ stepRule k (X k) i) X := by
  intro X k i
  refine ⟨hstep k (X k) i, ?_⟩
  exact isLinearMinOracle_seminormBall_of_unitBall (hN i) (hstep k (X k) i)
    (canonicalUnitBallLMO_isLinearMinOracle (hN i) (layerGrad f (X k) i))

end DetAlgorithms

section StochAlgorithms

variable {ι : Type*}
variable {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]

/-- Adaptive stochastic stepsize
`t_i^k = (1 - ζ) ‖g_i‖_{(i)⋆} / (L_i^0 + (1 + ζ) L_i^1 ‖g_i‖_{(i)⋆})`
from Theorem 7 (`arXiv:2505.13416v1`, `theorem:2`, line 936). -/
noncomputable def stochAdaptiveStepsize (N : ∀ i, Seminorm ℝ (S i)) (L0 L1 : ι → ℝ) (ζ : ℝ)
    (g : PiLp 2 S) (i : ι) : ℝ :=
  ((1 - ζ) * dualNorm (N i) (g i)) /
    (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g i))

lemma stochAdaptiveStepsize_def (N : ∀ i, Seminorm ℝ (S i)) (L0 L1 : ι → ℝ) (ζ : ℝ)
    (g : PiLp 2 S) (i : ι) :
    stochAdaptiveStepsize N L0 L1 ζ g i =
      ((1 - ζ) * dualNorm (N i) (g i)) /
        (L0 i + (1 + ζ) * L1 i * dualNorm (N i) (g i)) := by
  rfl

/-- **Algorithm 1: Stochastic Gluon trajectory with momentum** (`arXiv:2505.13416v1`,
`algo:stochastic`, lines 91–115). Covers any adapted measurable ball-LMO selection rule:
* `X 0 ω = X0`,
* `X k` is measurable with respect to `blockSigma ξ {m | m < k}` (`ξ^0, …, ξ^{k-1}`),
* `M 0 ω i = β 0 • M_init i + (1 - β 0) • g_stoch (ξ 0 ω) (X 0 ω) i` and
  `M (k + 1) ω i = β (k + 1) • M k ω i + (1 - β (k + 1)) • g_stoch (ξ (k + 1) ω) (X (k + 1) ω) i`,
* `0 ≤ t k ω i` and `X (k + 1) ω i` solves `LMO_{B_i^k}(M k ω i)`. -/
def IsStochGluonTrajectory {Ω Ξ : Type*} [MeasurableSpace Ξ] [∀ i, MeasurableSpace (S i)]
    (N : ∀ i, Seminorm ℝ (S i)) (ξ : ℕ → Ω → Ξ) (g_stoch : Ξ → PiLp 2 S → PiLp 2 S)
    (β : ℕ → ℝ) (t : ℕ → Ω → ι → ℝ) (X0 M_init : PiLp 2 S)
    (X M : ℕ → Ω → PiLp 2 S) : Prop :=
  (∀ ω, X 0 ω = X0) ∧
  (∀ k, Measurable[TauCeti.Probability.blockSigma ξ {m | m < k}] (X k)) ∧
  (∀ ω i, M 0 ω i = β 0 • M_init i + (1 - β 0) • g_stoch (ξ 0 ω) (X 0 ω) i) ∧
  (∀ k ω i,
    M (k + 1) ω i =
      β (k + 1) • M k ω i + (1 - β (k + 1)) • g_stoch (ξ (k + 1) ω) (X (k + 1) ω) i) ∧
  ∀ k ω i,
    0 ≤ t k ω i ∧
      IsLinearMinOracle (seminormBall (N i) (X k ω i) (t k ω i)) (M k ω i) (X (k + 1) ω i)

/-- Measurable unit-ball LMO family across layers `i : ι`. -/
def IsMeasurableUnitBallLMO [∀ i, MeasurableSpace (S i)] (N : ∀ i, Seminorm ℝ (S i))
    (lmo : ∀ i, S i → S i) : Prop :=
  ∀ i : ι, Measurable (lmo i) ∧ ∀ m : S i, IsLinearMinOracle (seminormBall (N i) 0 1) m (lmo i m)

theorem isMeasurableUnitBallLMO_canonical [∀ i, FiniteDimensional ℝ (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite) :
    IsMeasurableUnitBallLMO N (fun i ↦ canonicalUnitBallLMO (N i) (hN i)) :=
  fun i ↦ ⟨measurable_canonicalUnitBallLMO (hN i), canonicalUnitBallLMO_isLinearMinOracle (hN i)⟩

/-- Explicit recursive state `(X^k, M^{k-1})` of Stochastic Gluon (`algo:stochastic`) driven by a
unit-ball LMO family `lmo` and step-size rule `stepRule k X_k M_k g_k i`. -/
noncomputable def stochGluonState {Ω Ξ : Type*}
    (lmo : ∀ i, S i → S i) (ξ : ℕ → Ω → Ξ) (g_stoch : Ξ → PiLp 2 S → PiLp 2 S)
    (β : ℕ → ℝ) (stepRule : ℕ → PiLp 2 S → PiLp 2 S → PiLp 2 S → ι → ℝ)
    (X0 M_init : PiLp 2 S) : ℕ → Ω → PiLp 2 S × PiLp 2 S
  | 0, _ => (X0, M_init)
  | k + 1, ω =>
    let prev := stochGluonState lmo ξ g_stoch β stepRule X0 M_init k ω
    let Xk := prev.1
    let Mprev := prev.2
    let gk := g_stoch (ξ k ω) Xk
    let Mk : PiLp 2 S := WithLp.toLp 2 fun i ↦ β k • Mprev i + (1 - β k) • gk i
    let tk := stepRule k Xk Mk gk
    let Xnext : PiLp 2 S := WithLp.toLp 2 fun i ↦ Xk i + tk i • lmo i (Mk i)
    (Xnext, Mk)

/-- Parameter iterate `X^k` of `stochGluonState`. -/
noncomputable def stochGluonIter {Ω Ξ : Type*}
    (lmo : ∀ i, S i → S i) (ξ : ℕ → Ω → Ξ) (g_stoch : Ξ → PiLp 2 S → PiLp 2 S)
    (β : ℕ → ℝ) (stepRule : ℕ → PiLp 2 S → PiLp 2 S → PiLp 2 S → ι → ℝ)
    (X0 M_init : PiLp 2 S) (k : ℕ) (ω : Ω) : PiLp 2 S :=
  (stochGluonState lmo ξ g_stoch β stepRule X0 M_init k ω).1

/-- Momentum iterate `M^k` of `stochGluonState`. -/
noncomputable def stochGluonMom {Ω Ξ : Type*}
    (lmo : ∀ i, S i → S i) (ξ : ℕ → Ω → Ξ) (g_stoch : Ξ → PiLp 2 S → PiLp 2 S)
    (β : ℕ → ℝ) (stepRule : ℕ → PiLp 2 S → PiLp 2 S → PiLp 2 S → ι → ℝ)
    (X0 M_init : PiLp 2 S) (k : ℕ) (ω : Ω) : PiLp 2 S :=
  (stochGluonState lmo ξ g_stoch β stepRule X0 M_init (k + 1) ω).2

theorem isStochGluonTrajectory_stochGluonIter {Ω Ξ : Type*} [MeasurableSpace Ξ]
    [∀ i, FiniteDimensional ℝ (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite)
    {lmo : ∀ i, S i → S i} (hlmo : IsMeasurableUnitBallLMO N lmo)
    (ξ : ℕ → Ω → Ξ) {g_stoch : Ξ → PiLp 2 S → PiLp 2 S}
    (hg_meas : Measurable (Function.uncurry g_stoch))
    (β : ℕ → ℝ)
    {stepRule : ℕ → PiLp 2 S → PiLp 2 S → PiLp 2 S → ι → ℝ}
    (hstep_meas : ∀ k i, Measurable fun p : PiLp 2 S × PiLp 2 S × PiLp 2 S ↦
      stepRule k p.1 p.2.1 p.2.2 i)
    (hstep_nonneg : ∀ k X M g i, 0 ≤ stepRule k X M g i)
    (X0 M_init : PiLp 2 S) :
    let X := stochGluonIter lmo ξ g_stoch β stepRule X0 M_init
    let M := stochGluonMom lmo ξ g_stoch β stepRule X0 M_init
    IsStochGluonTrajectory N ξ g_stoch β
      (fun k ω i ↦ stepRule k (X k ω) (M k ω) (g_stoch (ξ k ω) (X k ω)) i)
      X0 M_init X M := by
  intro X M
  have hstate_meas : ∀ k : ℕ,
      Measurable[TauCeti.Probability.blockSigma ξ {m | m < k}]
        (stochGluonState lmo ξ g_stoch β stepRule X0 M_init k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hmono : TauCeti.Probability.blockSigma ξ {m | m < k} ≤
          TauCeti.Probability.blockSigma ξ {m | m < k + 1} :=
        TauCeti.Probability.blockSigma_mono fun m hm ↦ Nat.lt_succ_of_lt hm
      let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma ξ {m | m < k + 1}
      have hprev : Measurable (stochGluonState lmo ξ g_stoch β stepRule X0 M_init k) :=
        ih.mono hmono le_rfl
      have hξk : Measurable (ξ k) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Nat.lt_succ_self k)
      have hXk : Measurable (X k) := measurable_fst.comp hprev
      have hMprev : Measurable (fun ω ↦ (stochGluonState
          lmo ξ g_stoch β stepRule X0 M_init k ω).2) :=
        measurable_snd.comp hprev
      have hgk : Measurable (fun ω ↦ g_stoch (ξ k ω) (X k ω)) :=
        hg_meas.comp (hξk.prodMk hXk)
      have hMk : Measurable (M k) := by
        refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
        have h1 : Measurable
            (fun ω ↦ (stochGluonState lmo ξ g_stoch β stepRule X0 M_init k ω).2 i) :=
          (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hMprev)
        have h2 : Measurable (fun ω ↦ g_stoch (ξ k ω) (X k ω) i) :=
          (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hgk)
        exact (h1.const_smul (β k)).add (h2.const_smul (1 - β k))
      have hXnext : Measurable (X (k + 1)) := by
        refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
        have hXki : Measurable (fun ω ↦ X k ω i) :=
          (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hXk)
        have hMki : Measurable (fun ω ↦ M k ω i) :=
          (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hMk)
        have hlmoi : Measurable (fun ω ↦ lmo i (M k ω i)) :=
          (hlmo i).1.comp hMki
        have htriple : Measurable
            (fun ω ↦ (X k ω, M k ω, g_stoch (ξ k ω) (X k ω))) :=
          hXk.prodMk (hMk.prodMk hgk)
        have htki : Measurable
            (fun ω ↦ stepRule k (X k ω) (M k ω) (g_stoch (ξ k ω) (X k ω)) i) :=
          (hstep_meas k i).comp htriple
        exact hXki.add (Measurable.smul htki hlmoi)
      exact hXnext.prodMk hMk
  refine ⟨fun _ ↦ rfl, fun k ↦ measurable_fst.comp (hstate_meas k),
    fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun k ω i ↦ ⟨hstep_nonneg k _ _ _ i, ?_⟩⟩
  exact isLinearMinOracle_seminormBall_of_unitBall (hN i) (hstep_nonneg k _ _ _ i)
    ((hlmo i).2 (M k ω i))

end StochAlgorithms

/-! ### Block-Adapted Independence and Fubini Lemmas for `IsIIDSample` -/

section ProbabilityHelpers

variable {Ω Ξ γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace γ]

/-- Under `IsIIDSample ξ D P`, any `blockSigma ξ {m | m < k}`-measurable random element `U` is
measurable in the ambient σ-algebra on `Ω`. -/
theorem measurable_of_blockSigma_lt {ξ : ℕ → Ω → Ξ} {D : Measure Ξ} {P : Measure Ω}
    (hξ : IsIIDSample ξ D P) {k : ℕ} {U : Ω → γ}
    (hU : Measurable[TauCeti.Probability.blockSigma ξ {m | m < k}] U) :
    Measurable U :=
  hU.mono (TauCeti.Probability.blockSigma_le _ fun m _ ↦ hξ.measurable m) le_rfl

/-- Under `IsIIDSample ξ D P`, the `k`-th sample `ξ k` is independent of any random element `U`
measurable with respect to `blockSigma ξ {m | m < k}`. -/
theorem indepFun_sample_of_blockSigma_lt {ξ : ℕ → Ω → Ξ} {D : Measure Ξ} {P : Measure Ω}
    (hξ : IsIIDSample ξ D P) {k : ℕ} {U : Ω → γ}
    (hU : Measurable[TauCeti.Probability.blockSigma ξ {m | m < k}] U) :
    IndepFun (ξ k) U P := by
  have hdisj : Disjoint ({k} : Set ℕ) {m | m < k} := by
    rw [Set.disjoint_singleton_left]; simp
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hξ.iIndepFun hξ.measurable hdisj
  have hξk : Measurable[TauCeti.Probability.blockSigma ξ {k}] (ξ k) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton k)
  exact ProbabilityTheory.indep_of_indep_of_le hind hξk.comap_le hU.comap_le

/-- Joint law factorization `P.map (fun ω ↦ (U ω, ξ k ω)) = (P.map U).prod D` for `U` adapted to
`{m | m < k}`. -/
theorem map_prod_sample_of_blockSigma_lt {ξ : ℕ → Ω → Ξ} {D : Measure Ξ} {P : Measure Ω}
    (hξ : IsIIDSample ξ D P) {k : ℕ} {U : Ω → γ}
    (hU : Measurable[TauCeti.Probability.blockSigma ξ {m | m < k}] U) :
    P.map (fun ω ↦ (U ω, ξ k ω)) = (P.map U).prod D := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hU_meas : Measurable U := measurable_of_blockSigma_lt hξ hU
  rw [(indepFun_sample_of_blockSigma_lt hξ hU).symm.map_prod_eq_prod_map_map
    hU_meas.aemeasurable (hξ.measurable k).aemeasurable, hξ.map_eq k]

/-- Almost-sure lifting: if `Pred : γ × Ξ → Prop` has measurable truth set and holds `D`-a.e. for
every `u : γ`, then `Pred (U ω, ξ k ω)` holds `P`-a.e. for any `{m | m < k}`-measurable `U`. -/
theorem ae_sample_of_blockSigma_lt {ξ : ℕ → Ω → Ξ} {D : Measure Ξ} {P : Measure Ω}
    (hξ : IsIIDSample ξ D P) {k : ℕ} {U : Ω → γ}
    (hU : Measurable[TauCeti.Probability.blockSigma ξ {m | m < k}] U)
    {Pred : γ × Ξ → Prop} (hP_meas : MeasurableSet {p : γ × Ξ | Pred p})
    (hP_ae : ∀ u : γ, ∀ᵐ x ∂D, Pred (u, x)) :
    ∀ᵐ ω ∂P, Pred (U ω, ξ k ω) := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure D := hξ.isProbabilityMeasure_right
  have hU_meas : Measurable U := measurable_of_blockSigma_lt hξ hU
  have : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply hU_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprod_ae : ∀ᵐ p ∂((P.map U).prod D), Pred p := by
    rw [Measure.ae_prod_iff_ae_ae hP_meas]
    exact Filter.Eventually.of_forall hP_ae
  have hmap := map_prod_sample_of_blockSigma_lt hξ hU
  rw [← hmap] at hprod_ae
  exact ae_of_ae_map (hU_meas.prodMk (hξ.measurable k)).aemeasurable hprod_ae

/-- Fubini expectation identity `∫ ω, Φ (U ω, ξ k ω) ∂P = ∫ ω, (∫ x, Φ (U ω, x) ∂D) ∂P` for any
integrable observable of `(U, ξ k)` when `U` is `{m | m < k}`-adapted. -/
theorem integral_sample_of_blockSigma_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ξ : ℕ → Ω → Ξ} {D : Measure Ξ} {P : Measure Ω}
    (hξ : IsIIDSample ξ D P) {k : ℕ} {U : Ω → γ}
    (hU : Measurable[TauCeti.Probability.blockSigma ξ {m | m < k}] U)
    {Φ : γ × Ξ → F} (hΦ_meas : AEStronglyMeasurable Φ ((P.map U).prod D))
    (hΦ_int : Integrable (fun ω ↦ Φ (U ω, ξ k ω)) P) :
    ∫ ω, Φ (U ω, ξ k ω) ∂P = ∫ ω, (∫ x, Φ (U ω, x) ∂D) ∂P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure D := hξ.isProbabilityMeasure_right
  have hU_meas : Measurable U := measurable_of_blockSigma_lt hξ hU
  have : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply hU_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpair_meas : Measurable (fun ω ↦ (U ω, ξ k ω)) := hU_meas.prodMk (hξ.measurable k)
  have hmap := map_prod_sample_of_blockSigma_lt hξ hU
  have hprod_int : Integrable Φ ((P.map U).prod D) := by
    rw [← hmap]
    exact (integrable_map_measure (by rwa [hmap]) hpair_meas.aemeasurable).mpr hΦ_int
  calc
    ∫ ω, Φ (U ω, ξ k ω) ∂P
        = ∫ p, Φ p ∂(P.map (fun ω ↦ (U ω, ξ k ω))) :=
      (integral_map hpair_meas.aemeasurable (by rwa [hmap])).symm
    _ = ∫ p, Φ p ∂((P.map U).prod D) := by rw [hmap]
    _ = ∫ u, (∫ x, Φ (u, x) ∂D) ∂(P.map U) := integral_prod Φ hprod_int
    _ = ∫ ω, (∫ x, Φ (U ω, x) ∂D) ∂P :=
      integral_map hU_meas.aemeasurable hprod_int.integral_prod_left.aestronglyMeasurable

end ProbabilityHelpers

end Papers.arxiv_2505_13416
