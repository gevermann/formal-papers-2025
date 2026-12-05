module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingfan Xia, Zhenwei Lin, Qi Deng,
   "Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz
   Continuity", arXiv:2508.13496, https://arxiv.org/abs/2508.13496. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13496.Estimators
public import Papers.arxiv_2508_13496.Smoothing
public import Papers.arxiv_2508_13496.TechnicalLemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Normalized Randomized Smoothing Gradient-Free Descent (`RS-NGF`): Schedules & Drift Bounds

Formalizes Section 4.2 and Appendix D.4 of Xia, Lin, and Deng (`arXiv:2508.13496`) under standard
Lean axioms: `rsngfBatchSize`, `rsngfStepFactor`, `rsngfStepSize`, `rsngfIter`, the step-size
inequality counterexample `counterexample_rsngf_stepsize_ineq` (`sec:nsgd` vs `thm:result_nsgd`),
and the one-step smoothness, bias, and martingale inner-product lemmas used in
`Papers.arxiv_2508_13496.ConvergenceRSNGFComplexity`.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set
  TauCeti TauCeti.Probability Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Algorithm Definitions, Positivity, and Filtration Measurability -/

section AlgorithmDefs

private lemma estimatorSigmaSq_eq {α₀ : Type*} (d : ℕ) (δ : ℝ) (α : α₀ → ℝ) (β : α₀ → ℝ → ℝ)
    (x : α₀) : estimatorSigmaSq d δ α β x =
      16 * Real.sqrt (2 * Real.pi) * (d : ℝ) * (α x + β x (2 * δ)) ^ 2 := rfl

/-- Unit-norm upper bound `‖NormedSpace.normalize v‖ ≤ 1` for every vector `v`. -/
theorem norm_normalize_le_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    ‖NormedSpace.normalize v‖ ≤ 1 := by
  by_cases hv : v = 0; · simp [hv]
  rw [NormedSpace.norm_normalize hv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma localSmoothness_eq (c δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) (r : ℝ) :
    localSmoothness c δ α β x r =
      c * Real.sqrt (Module.finrank ℝ E) * (2 * α x + β x δ + β x (r + δ)) / (2 * δ) := rfl

private lemma batchTwoPointEstimator_eq (f : E → ℝ) (δ : ℝ) (x : E) {B : ℕ}
    (S : Fin B → sphere (0 : E) 1) : batchTwoPointEstimator f δ x S =
      (B : ℝ)⁻¹ • ∑ i : Fin B, twoPointEstimator f δ x (S i : E) := rfl

/-- Cauchy–Schwarz bound `|⟪g, NormedSpace.normalize v⟫| ≤ ‖g‖`. -/
theorem abs_inner_normalize_le (g v : E) : |⟪g, NormedSpace.normalize v⟫| ≤ ‖g‖ :=
  (abs_real_inner_le_norm g _).trans
    ((mul_le_mul_of_nonneg_left (norm_normalize_le_one v) (norm_nonneg g)).trans_eq (mul_one _))

/-- Adaptive mini-batch cardinality for normalized randomized smoothing gradient-free descent. -/
def rsngfBatchSize (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℕ :=
  Nat.ceil ((T : ℝ) * estimatorSigmaSq (Module.finrank ℝ E) δ α β x /
    localSmoothness c δ α β x (Δ / ((α x + β x δ + 1) * Real.sqrt T)))

/-- Pointwise evaluation formula for `rsngfBatchSize`. -/
@[simp] theorem rsngfBatchSize_apply (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    rsngfBatchSize c δ Δ T α β x =
      Nat.ceil ((T : ℝ) * estimatorSigmaSq (Module.finrank ℝ E) δ α β x /
        localSmoothness c δ α β x (Δ / ((α x + β x δ + 1) * Real.sqrt T))) := by rfl

/-- Three-branch adaptive step factor balancing step norm, local smoothness, and batch bias. -/
def rsngfStepFactor (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℝ :=
  let c1 := α x + β x δ; let r := Δ / ((c1 + 1) * Real.sqrt T)
  let ℓ := localSmoothness c δ α β x r
  min (Δ / (12 * (c1 + 1))) (min (Real.sqrt (Δ / (3 * ℓ))) (2 * Δ / Real.sqrt ℓ))

/-- Pointwise evaluation formula for `rsngfStepFactor`. -/
@[simp] theorem rsngfStepFactor_apply (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    rsngfStepFactor c δ Δ T α β x =
      let c1 := α x + β x δ; let r := Δ / ((c1 + 1) * Real.sqrt T)
      let ℓ := localSmoothness c δ α β x r
      min (Δ / (12 * (c1 + 1))) (min (Real.sqrt (Δ / (3 * ℓ))) (2 * Δ / Real.sqrt ℓ)) := by rfl

/-- Equality step-size schedule scaling `rsngfStepFactor` by `(log (2 * T / p) * √T)⁻¹`. -/
def rsngfStepSize (c δ Δ p : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℝ :=
  rsngfStepFactor c δ Δ T α β x / (Real.log (2 * T / p) * Real.sqrt T)

/-- Pointwise evaluation formula for `rsngfStepSize`. -/
@[simp] theorem rsngfStepSize_apply (c δ Δ p : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    rsngfStepSize c δ Δ p T α β x =
      rsngfStepFactor c δ Δ T α β x / (Real.log (2 * T / p) * Real.sqrt T) := by rfl

/-- Trajectory of normalized randomized smoothing gradient-free descent on `SphereStreamSpace E`. -/
def rsngfIter (f : E → ℝ) (δ : ℝ) (B : E → ℕ) (η : E → ℝ) (x₀ : E) : ℕ → SphereStreamSpace E → E
  | 0 => fun _ ↦ x₀
  | k + 1 => fun ω ↦
      let x := rsngfIter f δ B η x₀ k ω
      x - η x • NormedSpace.normalize (batchTwoPointEstimator f δ x (fun j : Fin (B x) ↦ ω k j.1))

/-- Base-case evaluation `rsngfIter f δ B η x₀ 0 ω = x₀`. -/
@[simp] theorem rsngfIter_zero (f : E → ℝ) (δ : ℝ) (B : E → ℕ) (η : E → ℝ) (x₀ : E)
    (ω : SphereStreamSpace E) : rsngfIter f δ B η x₀ 0 ω = x₀ := by rfl

/-- Step-recurrence formula for `rsngfIter`. -/
@[simp] theorem rsngfIter_succ (f : E → ℝ) (δ : ℝ) (B : E → ℕ) (η : E → ℝ) (x₀ : E) (k : ℕ)
    (ω : SphereStreamSpace E) : rsngfIter f δ B η x₀ (k + 1) ω =
      let x := rsngfIter f δ B η x₀ k ω
      x - η x • NormedSpace.normalize
        (batchTwoPointEstimator f δ x (fun j : Fin (B x) ↦ ω k j.1)) := by rfl

/-- Strict positivity of `localSmoothness` under positive dimension, `c`, `δ`,
and growth modulus. -/
theorem rsngfSmooth_pos {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β)
    (h1 : 1 ≤ Module.finrank ℝ E) {c δ r : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hr : 0 ≤ r) {x : E}
    (hmod : 0 < α x + β x δ) : 0 < localSmoothness c δ α β x r := by
  rw [localSmoothness_eq]; have : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 (by omega)
  have : 0 < 2 * α x + β x δ + β x (r + δ) := by
    linarith [hf.alpha_nonneg x, hf.beta_nonneg x (add_nonneg hr hδ.le)]
  positivity

private lemma estimatorSigmaSq_pos {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β)
    {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) {x : E} (hmod : 0 < α x + β x δ) :
    0 < estimatorSigmaSq d δ α β x := by
  rw [estimatorSigmaSq_eq]; have : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hβ : β x δ ≤ β x (2 * δ) :=
    hf.monotoneOn_beta x (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity)) (by linarith)
  have : 0 < α x + β x (2 * δ) := by linarith
  positivity

/-- Strict positivity of `rsngfBatchSize` under positive dimension, horizon, and growth modulus. -/
theorem rsngfBatchSize_pos {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    (h1 : 1 ≤ Module.finrank ℝ E) {c δ Δ : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 ≤ Δ)
    {T : ℕ} (hT : 1 ≤ T) {x : E} (hmod : 0 < α x + β x δ) :
    0 < rsngfBatchSize c δ Δ T α β x := by
  rw [rsngfBatchSize_apply, Nat.ceil_pos]; have : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hr_nn : 0 ≤ Δ / ((α x + β x δ + 1) * Real.sqrt T) :=
    div_nonneg hΔ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have := estimatorSigmaSq_pos hf h1 hδ hmod
  have := rsngfSmooth_pos hf h1 (zero_lt_one.trans_le hc) hδ hr_nn hmod; positivity

/-- Strict positivity of `rsngfStepFactor` for `0 < Δ` and positive growth modulus. -/
theorem rsngfStepFactor_pos {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    (h1 : 1 ≤ Module.finrank ℝ E) {c δ Δ : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (T : ℕ) {x : E} (hmod : 0 < α x + β x δ) : 0 < rsngfStepFactor c δ Δ T α β x := by
  rw [rsngfStepFactor_apply]; dsimp only
  have hr_nn : 0 ≤ Δ / ((α x + β x δ + 1) * Real.sqrt T) :=
    div_nonneg hΔ.le (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hℓ := rsngfSmooth_pos hf h1 (zero_lt_one.trans_le hc) hδ hr_nn hmod
  exact lt_min (div_pos hΔ (by linarith)) (lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity))

/-- Positivity of `Real.log (2 * T / p)` for `p ∈ (0, 1)` and `1 ≤ T`. -/
theorem log_two_mul_div_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ} (hT : 1 ≤ T) :
    0 < Real.log (2 * (T : ℝ) / p) :=
  have : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  Real.log_pos ((lt_div_iff₀ hp.1).2 (by linarith [hp.2]))

/-- Strict positivity of `rsngfStepSize` for `p ∈ (0, 1)`, `1 ≤ T`, and `0 < Δ`. -/
theorem rsngfStepSize_pos {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    (h1 : 1 ≤ Module.finrank ℝ E) {c δ Δ p : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ} (hT : 1 ≤ T) {x : E} (hmod : 0 < α x + β x δ) :
    0 < rsngfStepSize c δ Δ p T α β x := by
  rw [rsngfStepSize_apply]; have := rsngfStepFactor_pos hf h1 hc hδ hΔ T hmod
  have := log_two_mul_div_pos hp hT
  have : 0 < Real.sqrt T := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega)); positivity

private lemma continuous_beta_comp {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {g : E → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) :
    Continuous (fun x ↦ β x (g x)) :=
  hf.continuousOn_beta.comp_continuous (continuous_id.prodMk hg) fun x ↦ ⟨trivial, hg0 x⟩

private lemma continuous_rsngfLocalSmoothness {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (c : ℝ) {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : 0 ≤ Δ) {T : ℕ} (hT : 1 ≤ T)
    (hmod : ∀ x, 0 < α x + β x δ) :
    Continuous (fun x ↦ localSmoothness c δ α β x (Δ / ((α x + β x δ + 1) * Real.sqrt T))) := by
  have hc1 := hf.continuous_alpha.add (continuous_beta_comp hf continuous_const fun _ ↦ hδ.le)
  have hsqrtT : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have hr_cont : Continuous (fun x ↦ Δ / ((α x + β x δ + 1) * Real.sqrt T)) :=
    continuous_const.div ((hc1.add continuous_const).mul continuous_const) fun x ↦
      mul_ne_zero (by linarith [hmod x]) hsqrtT.ne'
  simp_rw [localSmoothness_eq]
  have hβ1 := continuous_beta_comp hf continuous_const fun _ ↦ hδ.le
  have hβ2 := continuous_beta_comp hf (hr_cont.add continuous_const) fun x ↦
    add_nonneg (div_nonneg hΔ (mul_nonneg (by linarith [hmod x]) hsqrtT.le)) hδ.le
  exact (continuous_const.mul
    (((continuous_const.mul hf.continuous_alpha).add hβ1).add hβ2)).div_const (2 * δ)

/-- Continuity of `rsngfStepFactor` under `HasSubgradGrowth` and positive subgradient modulus. -/
theorem continuous_rsngfStepFactor {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (h1 : 1 ≤ Module.finrank ℝ E) {c δ Δ : ℝ} (hc : 1 ≤ c)
    (hδ : 0 < δ) (hΔ : 0 ≤ Δ) {T : ℕ} (hT : 1 ≤ T) (hmod : ∀ x, 0 < α x + β x δ) :
    Continuous (rsngfStepFactor c δ Δ T α β) := by
  let ℓ_fn (x : E) := localSmoothness c δ α β x (Δ / ((α x + β x δ + 1) * Real.sqrt T))
  have hc1 := hf.continuous_alpha.add (continuous_beta_comp hf continuous_const fun _ ↦ hδ.le)
  have hℓ_cont : Continuous ℓ_fn := continuous_rsngfLocalSmoothness hf c hδ hΔ hT hmod
  have hℓ_pos (x : E) : 0 < ℓ_fn x := rsngfSmooth_pos hf h1 (zero_lt_one.trans_le hc) hδ
    (div_nonneg hΔ (mul_nonneg (by linarith [hmod x]) (Real.sqrt_nonneg _))) (hmod x)
  have hb1 : Continuous (fun x ↦ Δ / (12 * (α x + β x δ + 1))) :=
    continuous_const.div (continuous_const.mul (hc1.add continuous_const)) fun x ↦
      by linarith [hmod x]
  have hb2 : Continuous (fun x ↦ Real.sqrt (Δ / (3 * ℓ_fn x))) := Real.continuous_sqrt.comp <|
    continuous_const.div (continuous_const.mul hℓ_cont) fun x ↦ by linarith [hℓ_pos x]
  have hb3 : Continuous (fun x ↦ 2 * Δ / Real.sqrt (ℓ_fn x)) :=
    continuous_const.div (Real.continuous_sqrt.comp hℓ_cont) fun x ↦
      (Real.sqrt_pos.2 (hℓ_pos x)).ne'
  exact hb1.min (hb2.min hb3)

/-- Borel measurability of `rsngfBatchSize` under `HasSubgradGrowth` and positive modulus. -/
theorem measurable_rsngfBatchSize [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {α : E → ℝ}
    {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β) (h1 : 1 ≤ Module.finrank ℝ E) {c δ Δ : ℝ}
    (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 ≤ Δ) {T : ℕ} (hT : 1 ≤ T) (hmod : ∀ x, 0 < α x + β x δ) :
    Measurable (rsngfBatchSize c δ Δ T α β) := by
  have hσ : Continuous (fun x ↦ estimatorSigmaSq (Module.finrank ℝ E) δ α β x) := by
    simp_rw [estimatorSigmaSq_eq]; exact continuous_const.mul ((hf.continuous_alpha.add
      (continuous_beta_comp hf continuous_const fun _ ↦ by positivity)).pow 2)
  exact ((continuous_const.mul hσ).div (continuous_rsngfLocalSmoothness hf c hδ hΔ hT hmod) fun x ↦
    (rsngfSmooth_pos hf h1 (zero_lt_one.trans_le hc) hδ
      (div_nonneg hΔ (mul_nonneg (by linarith [hmod x]) (Real.sqrt_nonneg _)))
      (hmod x)).ne').measurable.nat_ceil

/-- Borel measurability of `rsngfStepSize` under `HasSubgradGrowth` and positive modulus. -/
theorem measurable_rsngfStepSize [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {α : E → ℝ}
    {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β) (h1 : 1 ≤ Module.finrank ℝ E) (p : ℝ)
    {c δ Δ : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 ≤ Δ) {T : ℕ} (hT : 1 ≤ T)
    (hmod : ∀ x, 0 < α x + β x δ) : Measurable (rsngfStepSize c δ Δ p T α β) :=
  ((continuous_rsngfStepFactor hf h1 hc hδ hΔ hT hmod).div_const _).measurable

/-- Joint measurability of `(x, r) ↦ batchTwoPointEstimator f δ x (fun j : Fin (B x) ↦ r j.1)`. -/
theorem measurable_batchTwoPointEstimator_of_measurable [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : Continuous f) (δ : ℝ) {B : E → ℕ}
    (hB : Measurable B) : Measurable (fun p : E × SphereRow E ↦
      batchTwoPointEstimator f δ p.1 (fun j : Fin (B p.1) ↦ p.2 j.1)) := by
  have htpe : Continuous (fun q : E × E ↦ twoPointEstimator f δ q.1 q.2) := by
    simp only [twoPointEstimator_def]; fun_prop
  let F (n : ℕ) (p : E × SphereRow E) := batchTwoPointEstimator f δ p.1 (fun j : Fin n ↦ p.2 j.1)
  have hF (n : ℕ) : Measurable (F n) := by
    simp only [F, batchTwoPointEstimator_eq]
    refine (Finset.measurable_sum Finset.univ fun (j : Fin n) _ ↦ ?_).const_smul (n : ℝ)⁻¹
    exact htpe.measurable.comp (measurable_fst.prodMk
      (measurable_subtype_coe.comp ((measurable_pi_apply j.1).comp measurable_snd)))
  intro s hs
  rw [show (fun p : E × SphereRow E ↦ batchTwoPointEstimator f δ p.1
      (fun j : Fin (B p.1) ↦ p.2 j.1)) ⁻¹' s = ⋃ n : ℕ, (B ∘ Prod.fst) ⁻¹' {n} ∩ F n ⁻¹' s by
    ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, comp_apply, mem_singleton_iff]
    exact ⟨fun hp ↦ ⟨B p.1, rfl, hp⟩, fun ⟨_, hn, hp⟩ ↦ hn ▸ hp⟩]
  exact MeasurableSet.iUnion fun n ↦
    ((hB.comp measurable_fst) (measurableSet_singleton n)).inter (hF n hs)

private lemma measurable_normalize [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (NormedSpace.normalize : E → E) := by
  change Measurable (fun g : E ↦ ‖g‖⁻¹ • g); exact measurable_norm.inv.smul measurable_id

/-- Filtration-adapted measurability of `rsngfIter` with respect to `sphereStreamFiltration E k`. -/
theorem measurable_rsngfIter [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (δ : ℝ) {B : E → ℕ} (hB : Measurable B)
    {η : E → ℝ} (hη : Measurable η) (x₀ : E) (k : ℕ) :
    Measurable[sphereStreamFiltration E k] (rsngfIter f δ B η x₀ k) := by
  have hbatch := measurable_batchTwoPointEstimator_of_measurable hf δ hB
  induction k with
  | zero => exact @measurable_const E (SphereStreamSpace E) _ (sphereStreamFiltration E 0) x₀
  | succ m ih =>
    have hx := ih.mono ((sphereStreamFiltration E).mono (Nat.le_succ m)) le_rfl
    exact hx.sub ((hη.comp hx).smul
      (measurable_normalize.comp (hbatch.comp (hx.prodMk (measurable_sphereStream_row m)))))

end AlgorithmDefs

/-! ### 2. Counterexample to Step-Size Upper Inequality -/

section StepSizeCounterexample

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private lemma hasGradientAt_half_norm_sq (z : E2) :
    HasGradientAt (fun y : E2 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z z := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [ball_mem_nhds (0 : E2) (mul_pos two_pos hc)] with h hh
  have hlt : ‖h‖ < 2 * c := by simpa [dist_zero_right] using hh
  rw [show (1 / 2 : ℝ) * ‖z + h‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2 - ⟪z, h⟫ = (1 / 2 : ℝ) * ‖h‖ ^ 2
    by rw [norm_add_sq_real]; ring, Real.norm_of_nonneg (by positivity)]; nlinarith [norm_nonneg h]

/-- Deterministic counterexample on `EuclideanSpace ℝ (Fin 2)` showing that replacing equality
`η_t = rsngfStepSize ...` by `0 < η_t ≤ rsngfStepSize ...` invalidates the `C_path` bound. -/
theorem counterexample_rsngf_stepsize_ineq :
    let f : E2 → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2; let α : E2 → ℝ := fun z ↦ ‖z‖ + 1
    let β : E2 → ℝ → ℝ := fun _ r ↦ max 0 r; let x₀ : E2 := EuclideanSpace.single 0 10
    let Δ : ℝ := 65; let p : ℝ := 1 / 2; let T : ℕ := 10 ^ 6
    let B : E2 → ℕ := rsngfBatchSize 1 1 Δ T α β
    let η_tiny : E2 → ℝ := fun _ ↦ (10 : ℝ) ^ (-10 : ℤ); let x := rsngfIter f 1 B η_tiny x₀
    let C_path (ω : SphereStreamSpace E2) :=
      (∑ k ∈ Finset.range T, rsngfStepFactor 1 1 Δ T α β (x k ω)) / T
    HasSubgradGrowth f α β ∧ (∀ z, 0 < α z + β z 1) ∧ IsLevelBounded (ballSmoothedFun 1 f) ∧
      (∀ z, 0 ≤ ballSmoothedFun 1 f z) ∧ ballSmoothedFun 1 f x₀ - 0 < Δ ∧
      (∀ ω, ∀ k < T,
        0 < η_tiny (x k ω) ∧ η_tiny (x k ω) ≤ rsngfStepSize 1 1 Δ p T α β (x k ω)) ∧
      (∀ ω, 2 * Δ * Real.log (2 * T / p) / (C_path ω * Real.sqrt T) <
        (∑ k ∈ Finset.range T, η_tiny (x k ω) * ‖gradient (ballSmoothedFun 1 f) (x k ω)‖) /
          (∑ k ∈ Finset.range T, η_tiny (x k ω))) := by
  dsimp only; set f : E2 → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
  set α : E2 → ℝ := fun z ↦ ‖z‖ + 1; set β : E2 → ℝ → ℝ := fun _ r ↦ max 0 r
  set x₀ : E2 := EuclideanSpace.single 0 10; set Δ : ℝ := 65; set p : ℝ := 1 / 2
  set T : ℕ := 10 ^ 6; set B : E2 → ℕ := rsngfBatchSize 1 1 Δ T α β
  set η_tiny : E2 → ℝ := fun _ ↦ (10 : ℝ) ^ (-10 : ℤ); set x := rsngfIter f 1 B η_tiny x₀
  have hbase := hasSubgradGrowth_real_iff.1
    (hasSubgradGrowth_of_lipschitzWith_gradient hasGradientAt_half_norm_sq LipschitzWith.id)
  have hf_growth : HasSubgradGrowth f α β := by
    rw [hasSubgradGrowth_real_iff]
    refine ⟨hbase.1, continuous_norm.add continuous_const, fun z ↦ by dsimp [α]; positivity,
      (continuous_const.max continuous_snd).continuousOn, fun _ _ _ ↦ le_max_left 0 _,
      fun _ _ _ _ _ hab ↦ max_le_max_left 0 hab,
      fun z ζ hζ ↦ (hbase.2.2.2.2.2.2.1 z ζ hζ).trans (by dsimp [α]; linarith), fun z y ↦ by
        dsimp [α, β]; exact ((abs_norm_sub_norm_le z y).trans_eq' (by ring_nf)).trans
          (by rw [norm_sub_rev]; exact le_max_right 0 _)⟩
  have hmod_pos (z : E2) : 0 < α z + β z 1 := by dsimp [α, β]; positivity
  have hlev : IsLevelBounded (ballSmoothedFun 1 f) := by
    refine isLevelBounded_ballSmoothedFun_of_error_bound hf_growth.locallyLipschitz.continuous
      zero_le_one (Set.singleton_nonempty (0 : E2)) Bornology.isBounded_singleton
      (f_star := 0) (σ := 1 / 2) (p := 2) (by norm_num) (by norm_num) fun z ↦ ?_
    rw [Metric.infDist_singleton, dist_zero_right, Real.rpow_two, zero_add]
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E2)) zero_le_one
  have hfδ_nn (z : E2) : 0 ≤ ballSmoothedFun 1 f z := by
    rw [ballSmoothedFun_def]; exact integral_nonneg fun u ↦ by dsimp [f]; positivity
  have hx₀_norm : ‖x₀‖ = 10 := by
    rw [show x₀ = (10 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) by ext i; fin_cases i <;> simp [x₀],
      norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0]; norm_num
  have hfδ_x₀ : ballSmoothedFun 1 f x₀ - 0 < Δ := by
    have hup :=
      (abs_le.1 (abs_ballSmoothedFun_sub_le_of_hasSubgradGrowth hf_growth zero_le_one x₀)).2
    have hfx₀ : f x₀ = 50 := by dsimp [f]; rw [hx₀_norm]; norm_num
    have hmod_x₀ : α x₀ + β x₀ 1 = 12 := by dsimp [α, β]; rw [hx₀_norm]; norm_num
    rw [hfx₀, hmod_x₀] at hup; dsimp [Δ]; linarith
  have hgrad_fδ (z : E2) : gradient (ballSmoothedFun 1 f) z = z := by
    rw [gradient_ballSmoothedFun_eq_integral_gradient hf_growth one_pos z]
    simp_rw [one_smul, show ∀ y : E2, gradient f y = y from fun y ↦
      (hasGradientAt_half_norm_sq y).gradient]
    have hint : Integrable (fun w : E2 ↦ w) (uniformBallMeasure (0 : E2) 1) :=
      Integrable.of_bound measurable_id.aestronglyMeasurable 1 (by
        filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E2) 1] with u hu; simpa using hu)
    rw [integral_add (integrable_const z) hint, integral_const, probReal_univ, one_smul,
      show (∫ a : E2, a ∂uniformBallMeasure (0 : E2) 1) = 0 from
        integral_id_uniformBallMeasure (0 : E2) zero_le_one, add_zero]
  have hdist_iter (ω : SphereStreamSpace E2) (k : ℕ) :
      ‖x k ω - x₀‖ ≤ (k : ℝ) * (10 : ℝ) ^ (-10 : ℤ) := by
    induction k with
    | zero => simp [x]
    | succ m ih =>
      have hstep : ‖x (m + 1) ω - x m ω‖ ≤ (10 : ℝ) ^ (-10 : ℤ) := by
        dsimp [x, η_tiny]; rw [rsngfIter_succ, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (norm_normalize_le_one _) (by positivity)).trans_eq
          (mul_one _)
      exact (norm_sub_le_norm_sub_add_norm_sub (x (m + 1) ω) (x m ω) x₀).trans
        ((add_le_add hstep ih).trans_eq (by push_cast; ring))
  have hnorm_bounds (ω : SphereStreamSpace E2) {k : ℕ} (hk : k < T) :
      9 ≤ ‖x k ω‖ ∧ ‖x k ω‖ ≤ 11 := by
    have hk_le : (k : ℝ) ≤ (10 : ℝ) ^ 6 := by exact_mod_cast Nat.le_of_lt hk
    have hd : ‖x k ω - x₀‖ ≤ (10 : ℝ) ^ (-4 : ℤ) := (hdist_iter ω k).trans <|
      (mul_le_mul_of_nonneg_right hk_le (by positivity)).trans_eq (by norm_num)
    have h1 := norm_sub_norm_le x₀ (x₀ - x k ω); rw [sub_sub_cancel, norm_sub_rev, hx₀_norm] at h1
    have h2 := norm_add_le (x k ω - x₀) x₀; rw [sub_add_cancel, hx₀_norm] at h2
    constructor <;> norm_num at hd <;> linarith
  have hsqrtT_eq : Real.sqrt (T : ℝ) = 1000 := by
    dsimp [T]; rw [show (1000000 : ℝ) = (1000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog_lt : Real.log (2 * (T : ℝ) / p) < 22 := by
    dsimp [T, p]; rw [show (2 * (1000000 : ℝ) / (1 / 2 : ℝ)) = 4 * 10 ^ 6 by norm_num,
      Real.log_lt_iff_lt_exp (by positivity)]
    refine (by norm_num : (4 * 10 ^ 6 : ℝ) < (2 : ℝ) ^ 22).trans ?_
    rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by decide)
  have hlog_pos := log_two_mul_div_pos (p := p) (T := T) (by norm_num [p]) (by norm_num [T])
  have hC_ge (ω : SphereStreamSpace E2) {k : ℕ} (hk : k < T) :
      (1 / 3 : ℝ) ≤ rsngfStepFactor 1 1 Δ T α β (x k ω) := by
    have hnk := (hnorm_bounds ω hk).2; rw [rsngfStepFactor_apply]; dsimp only
    set z := x k ω; set r := Δ / ((α z + β z 1 + 1) * Real.sqrt T)
    have hc1_le : α z + β z 1 ≤ 13 := by dsimp only [α, β]; rw [max_eq_right zero_le_one]; linarith
    have hc1_nn : 0 ≤ α z + β z 1 := by dsimp only [α, β]; positivity
    have hr_le : r ≤ 1 := by
      dsimp [r]; rw [hsqrtT_eq, div_le_iff₀ (by positivity)]; norm_num [Δ]; linarith
    have hr_nn : 0 ≤ r := by dsimp [r, Δ]; positivity
    have hℓ_le : localSmoothness 1 1 α β z r ≤ 48 := by
      rw [localSmoothness_eq, show Module.finrank ℝ E2 = 2 by simp]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hmod_r : 2 * α z + β z 1 + β z (r + 1) ≤ 28 := by
        dsimp only [α, β]; rw [max_eq_right zero_le_one, max_eq_right (by linarith)]; linarith
      have hmod_nn : 0 ≤ 2 * α z + β z 1 + β z (r + 1) := by dsimp only [α, β]; positivity
      nlinarith
    have hℓ_pos := rsngfSmooth_pos hf_growth (by simp) one_pos one_pos hr_nn (hmod_pos z)
    refine le_min (by rw [le_div_iff₀ (by linarith)]; norm_num [Δ]; linarith) (le_min ?_ ?_)
    · rw [Real.le_sqrt (by norm_num) (div_nonneg (by norm_num [Δ]) (by positivity)),
        le_div_iff₀ (by linarith)]; norm_num [Δ]; linarith
    · have : Real.sqrt (localSmoothness 1 1 α β z r) ≤ 7 :=
        Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      rw [le_div_iff₀ (Real.sqrt_pos.2 hℓ_pos)]; norm_num [Δ]; linarith
  refine ⟨hf_growth, hmod_pos, hlev, hfδ_nn, hfδ_x₀, fun ω k hk ↦ ⟨by norm_num [η_tiny], ?_⟩,
    fun ω ↦ ?_⟩
  · rw [rsngfStepSize_apply, hsqrtT_eq, le_div_iff₀ (by positivity),
      show (10 : ℝ) ^ (-10 : ℤ) = 1 / 10000000000 by norm_num]; nlinarith [hC_ge ω hk]
  · set C_path := (∑ k ∈ Finset.range T, rsngfStepFactor 1 1 Δ T α β (x k ω)) / (T : ℝ)
    have hC_path_ge : (1 / 3 : ℝ) ≤ C_path := by
      dsimp [C_path]; rw [le_div_iff₀ (by norm_num [T])]
      exact (show (1 / 3 : ℝ) * (T : ℝ) = ∑ _k ∈ Finset.range T, (1 / 3 : ℝ) by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]).trans_le
        (Finset.sum_le_sum fun k hk ↦ hC_ge ω (Finset.mem_range.1 hk))
    have hrhs_lt : 2 * Δ * Real.log (2 * (T : ℝ) / p) / (C_path * Real.sqrt T) < 9 := by
      rw [hsqrtT_eq, div_lt_iff₀ (by positivity)]; norm_num [Δ]; nlinarith
    have hsum_η_pos : 0 < ∑ k ∈ Finset.range T, η_tiny (x k ω) := Finset.sum_pos
      (fun _ _ ↦ by norm_num [η_tiny]) (Finset.nonempty_range_iff.2 (by norm_num [T]))
    refine hrhs_lt.trans_le ((le_div_iff₀ hsum_η_pos).2 ?_); rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk ↦ by
      rw [hgrad_fδ]; exact mul_le_mul_of_nonneg_left (hnorm_bounds ω (Finset.mem_range.1 hk)).1
        (by norm_num [η_tiny])

end StepSizeCounterexample

/-! ### 3. Unconditional High-Probability Convergence of `RS-NGF` -/

section MainConvergence

/-- Second-moment and centered-variance bounds for square-integrable random variables. -/
theorem sq_integral_and_centered_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h : Ω → ℝ} (hh : Integrable h μ)
    (hh2 : Integrable (fun ω ↦ (h ω) ^ 2) μ) :
    (∫ ω, h ω ∂μ) ^ 2 ≤ ∫ ω, (h ω) ^ 2 ∂μ ∧
      ∫ ω, (h ω - ∫ ω', h ω' ∂μ) ^ 2 ∂μ ≤ ∫ ω, (h ω) ^ 2 ∂μ := by
  set m := ∫ ω, h ω ∂μ; let g (ω : Ω) := 2 * m * h ω - m ^ 2
  have hg : Integrable g μ := (hh.const_mul (2 * m)).sub (integrable_const (m ^ 2))
  have hg_int : ∫ ω, g ω ∂μ = m ^ 2 := by
    dsimp [g]; rw [integral_sub (hh.const_mul (2 * m)) (integrable_const (m ^ 2)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  have h1 := integral_mono hg hh2 fun ω ↦ by dsimp [g]; nlinarith [sq_nonneg (h ω - m)]
  refine ⟨by linarith, ?_⟩
  rw [show (fun ω ↦ (h ω - m) ^ 2) = fun ω ↦ (h ω) ^ 2 - g ω by ext ω; dsimp [g]; ring,
    integral_sub hh2 hg, hg_int]; nlinarith [sq_nonneg m]

private lemma measurable_integral_prod_right {α₀ β₀ : Type*} [MeasurableSpace α₀]
    [MeasurableSpace β₀] (ν : Measure β₀) [IsProbabilityMeasure ν] {Φ : α₀ × β₀ → ℝ}
    (hΦ : Measurable Φ) : Measurable (fun a ↦ ∫ b, Φ (a, b) ∂ν) :=
  (hΦ.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- Lower bound `(4 / 3 : ℝ) < Real.log (2 * T / p)` for `p ∈ (0, 1)` and `2 ≤ T`. -/
theorem four_thirds_lt_log_two_mul_div {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ}
    (hT2 : 2 ≤ T) : (4 / 3 : ℝ) < Real.log (2 * (T : ℝ) / p) := by
  have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.2 hT2
  have hlog4 := Real.log_le_log (by norm_num) ((le_div_iff₀ hp.1).2 (by nlinarith [hp.2]) :
    (4 : ℝ) ≤ 2 * (T : ℝ) / p)
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog4
  linarith [Real.log_two_gt_d9]

/-- Index-shift identity `∑ s ∈ range m, X (s + 1) = ∑ i ∈ Icc 1 m, X i`. -/
theorem sum_range_succ_eq_sum_Icc (X : ℕ → ℝ) (m : ℕ) :
    ∑ s ∈ Finset.range m, X (s + 1) = ∑ i ∈ Finset.Icc 1 m, X i := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Single-step inner product of `∇f_δ(x)` with the normalized mini-batch gradient estimator. -/
def rsngfInnerSample (f : E → ℝ) (δ : ℝ) (B : E → ℕ) (p : E × SphereRow E) : ℝ :=
  ⟪gradient (ballSmoothedFun δ f) p.1,
    NormedSpace.normalize (batchTwoPointEstimator f δ p.1 (fun j : Fin (B p.1) ↦ p.2 j.1))⟫

/-- Pointwise evaluation formula for `rsngfInnerSample`. -/
@[simp] theorem rsngfInnerSample_apply (f : E → ℝ) (δ : ℝ) (B : E → ℕ)
    (p : E × SphereRow E) : rsngfInnerSample f δ B p =
      ⟪gradient (ballSmoothedFun δ f) p.1,
        NormedSpace.normalize
          (batchTwoPointEstimator f δ p.1 (fun j : Fin (B p.1) ↦ p.2 j.1))⟫ := by rfl

/-- Row expectation of `rsngfInnerSample` over the canonical spherical row measure. -/
def rsngfMeanInner (f : E → ℝ) (δ : ℝ) (B : E → ℕ) (z : E) : ℝ :=
  ∫ r : SphereRow E, rsngfInnerSample f δ B (z, r) ∂sphereRowMeasure E

/-- Pointwise evaluation formula for `rsngfMeanInner`. -/
@[simp] theorem rsngfMeanInner_apply (f : E → ℝ) (δ : ℝ) (B : E → ℕ) (z : E) :
    rsngfMeanInner f δ B z =
      ∫ r : SphereRow E, rsngfInnerSample f δ B (z, r) ∂sphereRowMeasure E := by rfl

/-- Joint Borel measurability of `rsngfInnerSample f δ B` on `E × SphereRow E`. -/
theorem measurable_rsngfInnerSample {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {B : E → ℕ} (hB : Measurable B) :
    Measurable (rsngfInnerSample f δ B) := by
  have hgrad : Continuous (gradient (ballSmoothedFun δ f)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_ballSmoothedFun_of_hasSubgradGrowth hf hδ).continuous_fderiv one_ne_zero)
  exact continuous_inner.measurable.comp ((hgrad.measurable.comp measurable_fst).prodMk
    (measurable_normalize.comp
      (measurable_batchTwoPointEstimator_of_measurable hf.locallyLipschitz.continuous δ hB)))

/-- Integrability of `r ↦ rsngfInnerSample f δ B (z, r)` under `sphereRowMeasure E`. -/
theorem integrable_row_inner_normalize (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ}
    {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (B : E → ℕ) (z : E) :
    Integrable (fun r : SphereRow E ↦ rsngfInnerSample f δ B (z, r)) (sphereRowMeasure E) := by
  have := isProbabilityMeasure_sphereRowMeasure (E := E) h1
  have hmeas : Measurable (fun r : SphereRow E ↦ rsngfInnerSample f δ (fun _ ↦ B z) (z, r)) :=
    (measurable_rsngfInnerSample hf hδ measurable_const).comp
      ((@measurable_const E (SphereRow E) _ _ z).prodMk measurable_id)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ‖gradient (ballSmoothedFun δ f) z‖
    (.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_inner_normalize_le _ _

/-- Absolute bound `|rsngfMeanInner f δ B z| ≤ ‖gradient (ballSmoothedFun δ f) z‖`. -/
theorem abs_rsngfMeanInner_le (h1 : 1 ≤ Module.finrank ℝ E) (f : E → ℝ) (δ : ℝ) (B : E → ℕ)
    (z : E) : |rsngfMeanInner f δ B z| ≤ ‖gradient (ballSmoothedFun δ f) z‖ := by
  have := isProbabilityMeasure_sphereRowMeasure (E := E) h1
  rw [rsngfMeanInner, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const ‖gradient (ballSmoothedFun δ f) z‖)
    (.of_forall fun r ↦ ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs]; exact abs_inner_normalize_le _ _

/-- Borel measurability of `rsngfMeanInner f δ B`. -/
theorem measurable_rsngfMeanInner (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ}
    {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {B : E → ℕ}
    (hB : Measurable B) : Measurable (rsngfMeanInner f δ B) :=
  @measurable_integral_prod_right _ _ _ _ (sphereRowMeasure E)
    (isProbabilityMeasure_sphereRowMeasure h1) _ (measurable_rsngfInnerSample hf hδ hB)

/-- Conditional expectation identity integrating out the `s`-th row of `SphereStreamSpace E`. -/
theorem condExp_row_comp_ae (h1 : 1 ≤ Module.finrank ℝ E) {g : SphereStreamSpace E → E}
    {s : ℕ} (hg : Measurable[sphereStreamFiltration E s] g) {Ψ : E × SphereRow E → ℝ}
    (hΨ : Measurable Ψ) {M : ℝ} (hbdd : ∀ z r, |Ψ (z, r)| ≤ M) :
    (sphereStreamMeasure E)[fun ω ↦ Ψ (g ω, ω s) | sphereStreamFiltration E s]
      =ᵐ[sphereStreamMeasure E] fun ω ↦ ∫ r, Ψ (g ω, r) ∂sphereRowMeasure E := by
  have := isProbabilityMeasure_sphereStreamMeasure (E := E) h1
  have hmeas : Measurable (fun ω ↦ Ψ (g ω, ω s)) := hΨ.comp
    ((hg.mono ((sphereStreamFiltration E).le s) le_rfl).prodMk (measurable_pi_apply s))
  have hint : Integrable (fun ω ↦ Ψ (g ω, ω s)) (sphereStreamMeasure E) :=
    Integrable.of_bound hmeas.aestronglyMeasurable M
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbdd (g ω) (ω s))
  filter_upwards [condExp_indep_eq_integral ((sphereStreamFiltration E).le s) hg
    (measurable_pi_apply s) (indep_sphereStreamFiltration_row h1 s) hΨ.stronglyMeasurable hint]
    with ω hω
  rw [hω, map_sphereStream_row h1 s]

private lemma norm_grad_sub_rsngfMeanInner_le (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ}
    {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {B : E → ℕ}
    {z : E} (hBz : 0 < B z) :
    ‖gradient (ballSmoothedFun δ f) z‖ - rsngfMeanInner f δ B z ≤
      2 * Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * (α z + β z δ) ^ 2 / B z) := by
  have := isProbabilityMeasure_sphereRowMeasure (E := E) h1
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have : IsProbabilityMeasure (uniformSphereBatchMeasure E (B z)) := by
    rw [uniformSphereBatchMeasure_def]; infer_instance
  set g_true := gradient (ballSmoothedFun δ f) z
  let π : SphereRow E → Fin (B z) → sphere (0 : E) 1 := fun r j ↦ r j.1
  have hπ_meas : Measurable π := measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1
  let h (S : Fin (B z) → sphere (0 : E) 1) := ‖batchTwoPointEstimator f δ z S - g_true‖
  have hh_cont : Continuous h := by
    have hs : Continuous (fun S : Fin (B z) → sphere (0 : E) 1 ↦ batchTwoPointEstimator f δ z S) :=
      by simp only [batchTwoPointEstimator_eq, twoPointEstimator_def]
         have := hf.locallyLipschitz.continuous; fun_prop
    exact (hs.sub continuous_const).norm
  set ν := uniformSphereBatchMeasure E (B z)
  have hh_lp : MemLp h 2 ν := MemLp.of_bound hh_cont.aestronglyMeasurable
    (((Module.finrank ℝ E : ℝ) + 1) * (α z + β z δ)) (.of_forall fun S ↦ by
      simp only [h, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans ((add_le_add (norm_batchTwoPointEstimator_le hf hδ z S)
        (norm_gradient_ballSmoothedFun_le hf hδ z)).trans_eq (by ring)))
  have hh_int : Integrable h ν := hh_lp.integrable one_le_two
  have hmap_eq := map_sphereRowMeasure_batch h1 (B z)
  have hcomp_int : Integrable (h ∘ π) (sphereRowMeasure E) :=
    (integrable_map_measure (by rw [hmap_eq]; exact hh_int.aestronglyMeasurable)
      hπ_meas.aemeasurable).1 (by rwa [hmap_eq])
  have hhuber (r : SphereRow E) :
      ‖g_true‖ - rsngfInnerSample f δ B (z, r) ≤ (2 : ℝ) * h (π r) := by
    have hh := huber_inner_normalize_ge_all g_true (batchTwoPointEstimator f δ z (π r))
    dsimp [h, rsngfInnerSample]; rw [norm_sub_rev]; linarith
  have hint_diff : ‖g_true‖ - rsngfMeanInner f δ B z ≤ 2 * ∫ S, h S ∂ν := by
    have h1_int := integrable_row_inner_normalize h1 hf hδ B z
    have hlhs : ‖g_true‖ - rsngfMeanInner f δ B z = ∫ r : SphereRow E,
        (‖g_true‖ - rsngfInnerSample f δ B (z, r)) ∂sphereRowMeasure E := by
      rw [integral_sub (integrable_const ‖g_true‖) h1_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul]; rfl
    rw [hlhs]; refine (integral_mono ((integrable_const ‖g_true‖).sub h1_int)
      (hcomp_int.const_mul (2 : ℝ)) hhuber).trans_eq ?_
    dsimp only [ν]; rw [integral_const_mul, ← hmap_eq,
      integral_map hπ_meas.aemeasurable hh_cont.aestronglyMeasurable]; rfl
  have hcs : ∫ S, h S ∂ν ≤
      Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * (α z + β z δ) ^ 2 / B z) :=
    (Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)).symm.trans_le <| Real.sqrt_le_sqrt <|
      (sq_integral_and_centered_sq_le hh_int hh_lp.integrable_sq).1.trans
        (integral_norm_batchTwoPointEstimator_sub_gradient_sq_le_two h1 hf hδ hBz z)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma rsngfStepSize_le_branches {α : E → ℝ} {β : E → ℝ → ℝ} {c δ Δ p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ} (hT : 1 ≤ T) {η : E → ℝ} {z : E}
    (hη : η z ≤ rsngfStepSize c δ Δ p T α β z) :
    let c1 := α z + β z δ; let ℓ := localSmoothness c δ α β z (Δ / ((c1 + 1) * Real.sqrt T))
    let D := Real.log (2 * (T : ℝ) / p) * Real.sqrt T
    η z ≤ (Δ / (12 * (c1 + 1))) / D ∧ η z ≤ Real.sqrt (Δ / (3 * ℓ)) / D ∧
      η z ≤ (2 * Δ / Real.sqrt ℓ) / D := by
  dsimp only; have hD : 0 ≤ Real.log (2 * (T : ℝ) / p) * Real.sqrt T :=
    mul_nonneg (log_two_mul_div_pos hp hT).le (Real.sqrt_nonneg _)
  have h0 : η z ≤ _ := hη.trans_eq (rsngfStepSize_apply c δ Δ p T α β z)
  rw [rsngfStepFactor_apply] at h0
  exact ⟨h0.trans (div_le_div_of_nonneg_right (min_le_left _ _) hD),
    h0.trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hD),
    h0.trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hD)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Upper bound on `η z * (α z + β z δ)` from the first step-factor branch. -/
theorem eta_mul_c1_le {α : E → ℝ} {β : E → ℝ → ℝ} {c δ Δ p : ℝ} (hΔ : 0 < Δ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ} (hT : 1 ≤ T) {η : E → ℝ}
    (hη_le : ∀ z, η z ≤ rsngfStepSize c δ Δ p T α β z) {z : E} (hmod : 0 < α z + β z δ) :
    η z * (α z + β z δ) ≤ Δ / (12 * Real.log (2 * (T : ℝ) / p) * Real.sqrt T) := by
  have hLp := log_two_mul_div_pos hp hT
  have hsqrtT : 0 < Real.sqrt T := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have hden : 0 < α z + β z δ + 1 := by linarith
  exact (mul_le_mul (rsngfStepSize_le_branches hp hT (hη_le z)).1
    (show α z + β z δ ≤ α z + β z δ + 1 by linarith) hmod.le (by positivity)).trans_eq
    (by field_simp [hden.ne', hLp.ne', hsqrtT.ne'])

/-- One-step normalized estimator bias bound `η z * (‖∇f_δ(z)‖ - rsngfMeanInner) ≤ (7/10) Δ/T`. -/
theorem rsngf_step_bias_le (h1 : 1 ≤ Module.finrank ℝ E) {f : E → ℝ} {α : E → ℝ}
    {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β) {c δ Δ p : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ)
    (hΔ : 0 < Δ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ} (hT2 : 2 ≤ T) {η : E → ℝ}
    (hη_nn : ∀ z, 0 ≤ η z) (hη_le : ∀ z, η z ≤ rsngfStepSize c δ Δ p T α β z)
    {z : E} (hmod : 0 < α z + β z δ) :
    η z * (‖gradient (ballSmoothedFun δ f) z‖ -
        rsngfMeanInner f δ (rsngfBatchSize c δ Δ T α β) z) ≤ (7 / 10 : ℝ) * Δ / T := by
  set B := rsngfBatchSize c δ Δ T α β; set c1 := α z + β z δ
  set r := Δ / ((c1 + 1) * Real.sqrt T); set ℓ := localSmoothness c δ α β z r
  set L_p := Real.log (2 * (T : ℝ) / p)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.2 hT_pos
  have hr_nn : 0 ≤ r := div_nonneg hΔ.le (mul_nonneg (by linarith) hsqrtT_pos.le)
  have hℓ_pos : 0 < ℓ := rsngfSmooth_pos hf h1 (zero_lt_one.trans_le hc) hδ hr_nn hmod
  have hBz : 0 < B z := rsngfBatchSize_pos (T := T) hf h1 hc hδ hΔ.le (by omega) hmod
  have hLp_gt : (9 / 7 : ℝ) < L_p := by linarith [four_thirds_lt_log_two_mul_div hp hT2]
  have hσ_ge : 40 * (Module.finrank ℝ E : ℝ) * c1 ^ 2 ≤
      estimatorSigmaSq (Module.finrank ℝ E) δ α β z := by
    rw [estimatorSigmaSq_eq]
    have hsqrt2pi : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.pi_gt_d2]
    have hβ_le : c1 ≤ α z + β z (2 * δ) := add_le_add_right
      (hf.monotoneOn_beta z (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity)) (by linarith)) _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : (40 : ℝ) ≤ 16 * Real.sqrt (2 * Real.pi)) (Nat.cast_nonneg _))
      (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmod.le hβ_le 2)
      (by positivity))
  have hσ_pos := estimatorSigmaSq_pos hf h1 hδ hmod
  have hB_ge : (T : ℝ) * estimatorSigmaSq (Module.finrank ℝ E) δ α β z / ℓ ≤ (B z : ℝ) := by
    rw [show B z = rsngfBatchSize c δ Δ T α β z from rfl, rsngfBatchSize_apply]; exact Nat.le_ceil _
  have hvar_le : 2 * (Module.finrank ℝ E : ℝ) * c1 ^ 2 / (B z : ℝ) ≤
      (9 / 40 : ℝ) ^ 2 * (ℓ / T) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hB_ge).trans ?_
    rw [div_div_eq_mul_div, show (2 * (Module.finrank ℝ E : ℝ) * c1 ^ 2 * ℓ) /
        ((T : ℝ) * estimatorSigmaSq (Module.finrank ℝ E) δ α β z) =
      ((2 * (Module.finrank ℝ E : ℝ) * c1 ^ 2) /
        estimatorSigmaSq (Module.finrank ℝ E) δ α β z) * (ℓ / T) by ring]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hσ_pos).2 ?_) (by positivity)
    nlinarith [show 0 ≤ (Module.finrank ℝ E : ℝ) * c1 ^ 2 by positivity]
  have hdiff_le : ‖gradient (ballSmoothedFun δ f) z‖ - rsngfMeanInner f δ B z ≤
      (9 / 20 : ℝ) * (Real.sqrt ℓ / Real.sqrt T) := by
    have hsqrt_le := (Real.sqrt_le_sqrt hvar_le).trans_eq <| by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_div hℓ_pos.le]
    exact (norm_grad_sub_rsngfMeanInner_le h1 hf hδ hBz).trans (by linarith)
  have hη_br3 := (rsngfStepSize_le_branches hp (by omega) (hη_le z)).2.2
  calc η z * (‖gradient (ballSmoothedFun δ f) z‖ - rsngfMeanInner f δ B z)
      ≤ ((2 * Δ / Real.sqrt ℓ) / (L_p * Real.sqrt T)) *
          ((9 / 20 : ℝ) * (Real.sqrt ℓ / Real.sqrt T)) :=
        (mul_le_mul_of_nonneg_left hdiff_le (hη_nn z)).trans
          (mul_le_mul_of_nonneg_right hη_br3 (by positivity))
    _ = (9 / 10 : ℝ) * Δ / (L_p * T) := by
        field_simp [(Real.sqrt_pos.2 hℓ_pos).ne', hsqrtT_pos.ne', (by linarith : L_p ≠ 0)]
        rw [Real.sq_sqrt hT_pos.le]; ring
    _ ≤ (7 / 10 : ℝ) * Δ / T := by
        rw [div_le_div_iff₀ (by positivity) hT_pos]; nlinarith [mul_pos hΔ hT_pos]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- One-step quadratic smoothness bound
`(η z)^2 * localSmoothness c δ α β z (η z) / 2 ≤ (3 / 32) Δ / T`. -/
theorem rsngf_step_smooth_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) (h1 : 1 ≤ Module.finrank ℝ E) {c δ Δ p : ℝ} (hc : 1 ≤ c)
    (hδ : 0 < δ) (hΔ : 0 < Δ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ} (hT2 : 2 ≤ T) {η : E → ℝ}
    (hη_nn : ∀ z, 0 ≤ η z) (hη_le : ∀ z, η z ≤ rsngfStepSize c δ Δ p T α β z)
    {z : E} (hmod : 0 < α z + β z δ) :
    (η z) ^ 2 * localSmoothness c δ α β z (η z) / 2 ≤ (3 / 32 : ℝ) * Δ / T := by
  set c1 := α z + β z δ; set r := Δ / ((c1 + 1) * Real.sqrt T)
  set ℓ := localSmoothness c δ α β z r; set L_p := Real.log (2 * (T : ℝ) / p)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.2 hT_pos
  have hr_nn : 0 ≤ r := div_nonneg hΔ.le (mul_nonneg (by linarith) hsqrtT_pos.le)
  have hℓ_pos : 0 < ℓ := rsngfSmooth_pos hf h1 (zero_lt_one.trans_le hc) hδ hr_nn hmod
  have hLp_gt := four_thirds_lt_log_two_mul_div hp hT2
  obtain ⟨hbr1, hbr2, _⟩ := rsngfStepSize_le_branches hp (by omega) (hη_le z)
  have hη_le_r : η z ≤ r := hbr1.trans <| by
    rw [div_div, show 12 * (c1 + 1) * (L_p * Real.sqrt T) =
      (12 * L_p) * ((c1 + 1) * Real.sqrt T) by ring]
    exact div_le_div_of_nonneg_left hΔ.le (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith))
  have hℓ_mono := monotoneOn_localSmoothness hf (zero_le_one.trans hc) hδ z (hη_nn z) hr_nn hη_le_r
  have hη_sq : (η z) ^ 2 ≤ (Δ / (3 * ℓ)) / (L_p ^ 2 * T) :=
    (pow_le_pow_left₀ (hη_nn z) hbr2 2).trans_eq <| by
      rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hT_pos.le]
  calc (η z) ^ 2 * localSmoothness c δ α β z (η z) / 2
      ≤ ((Δ / (3 * ℓ)) / (L_p ^ 2 * T)) * ℓ / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul hη_sq hℓ_mono
          (localSmoothness_nonneg hf (zero_le_one.trans hc) hδ (hη_nn z) z) (by positivity))
          zero_le_two
    _ = Δ / (6 * L_p ^ 2 * T) := by field_simp [hℓ_pos.ne']; ring
    _ ≤ (3 / 32 : ℝ) * Δ / T := by
        rw [div_le_div_iff₀ (by positivity) hT_pos]
        have : (16 / 9 : ℝ) < L_p ^ 2 := by nlinarith
        nlinarith [mul_pos hΔ hT_pos]

end MainConvergence
end Papers.arxiv_2508_13496
end
