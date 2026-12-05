module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, "Quantum
   Mechanics and Neural Networks", arXiv:2504.05462 (v1), https://arxiv.org/abs/2504.05462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05462.DeepNNQM

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Deep NN-QM Architectures, Random Functions, Counterexamples, and Completeness Conjecture

Formalization of the random-function and multi-layer deep neural network quantum mechanics
construction in Section 4.1 (`\label{sec:deep}`, lines 798–895) and Conjecture 1 in Section 5
(`\label{conjecture}`, lines 1358–1362) of Christian Ferko and James Halverson,
*"Quantum Mechanics and Neural Networks"* (`arXiv:2504.05462v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Deterministic measurable functions preserve reflection positivity, Euclidean
  invariance (line 812), and mixing (line 889): `IsReflectionPositive.comp_measurable`,
  `IsReflectionPositive.comp_bdd_measurable`, `IsEuclideanInvariant.comp_measurable`,
  `IsMixing.comp_measurable`.
- Random measurable functions and neural networks preserve reflection positivity and Euclidean
  invariance (`\label{deep_nnqm_theorem}`, eq. 4.3): `IsReflectionPositive.random_function_prod`,
  `IsReflectionPositive.random_function_of_indepFun`, `IsReflectionPositive.neuralNetwork_prod`,
  `IsEuclideanInvariant.random_function_prod`.
- Inductive multi-layer deep NN-QM (`DeepNNQMLayer`, `DeepNNQM`, eqs. 4.4–4.6) preserving
  reflection positivity (`DeepNNQM.isReflectionPositive`) and Euclidean invariance
  (`DeepNNQM.isEuclideanInvariant`).
- Counterexamples for mixing under random shifts (`not_isMixing_random_rademacher_shift`, line 889
  & eq. 4.40) and Markov closure under sums (`exists_markov_sum_not_isMarkovProcess`, line 798).
- Conjecture 1 (`\label{conjecture}`, lines 1358–1362): `IsDeepNNQMFromSymmetricMarkov`,
  `IsDeepNNQMFromSymmetricMarkov.isReflectionPositive`, `DeepNNQMCompletenessConjecture`, and
  conditional equivalence `isReflectionPositive_iff_isDeepNNQMFromSymmetricMarkov_of_conjecture`.

## Source correspondence & errata
- `main.tex` (`arXiv:2504.05462v1`), Section 4.1 (lines 798–895)
  and Section 5 (lines 1358–1362). Errata: None in this module (Proposition `\label{lincomb}` is
  documented in `Papers/arxiv_2504_05462/DeepNNQM.lean`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ComplexOrder

namespace Papers.arxiv_2504_05462

section Helpers

private lemma integrable_of_bdd_arch {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {f : Ω → E} (hf : Measurable f) {C : ℝ}
    (hC : ∀ ω, ‖f ω‖ ≤ C) : Integrable f P :=
  Integrable.mono' (integrable_const (max C 0)) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ (hC ω).trans (le_max_left C 0))

private lemma indepFun_prod_fst_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) (ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) (Prod.snd : Ω₁ × Ω₂ → Ω₂) (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    (measurePreserving_fst (μ := μ) (ν := ν)).map_eq,
    (measurePreserving_snd (μ := μ) (ν := ν)).map_eq]
  simp

end Helpers

/-! ### 1. Deterministic Measurable Functions of Processes (Proposition `\label{detfun}`) -/

section DeterministicFunctions

/-- Any measurable deterministic function $f : \mathbb{R} \to \mathbb{R}$ preserves reflection
positivity (generalizing Proposition `\label{detfun}`). -/
theorem IsReflectionPositive.comp_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsReflectionPositive X P) {f : ℝ → ℝ} (hf : Measurable f) :
    IsReflectionPositive (fun t ω ↦ f (X t ω)) P := by
  intro n t ht F hF ⟨C, hC⟩
  let F' : (Fin n → ℝ) → ℂ := fun x ↦ F (fun i ↦ f (x i))
  have hF' : Measurable F' :=
    hF.comp (Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i))
  exact hX n t ht F' hF' ⟨C, fun x ↦ hC _⟩

/-- **Proposition `\label{detfun}`**: if $x_t$ is reflection positive and $f : \mathbb{R} \to
\mathbb{R}$ is a bounded measurable deterministic function, then $z_t = f(x_t)$ is reflection
positive. -/
theorem IsReflectionPositive.comp_bdd_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsReflectionPositive X P) {f : ℝ → ℝ} (hf : Measurable f)
    (_hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    IsReflectionPositive (fun t ω ↦ f (X t ω)) P :=
  hX.comp_measurable hf

/-- Applying a measurable deterministic function preserves stationarity (line 812). -/
theorem IsStationary.comp_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : ∀ t, Measurable (X t)) (hS : IsStationary X P) {f : ℝ → ℝ}
    (hf : Measurable f) : IsStationary (fun t ω ↦ f (X t ω)) P := by
  intro τ n t
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ f (x i)
  have hφ : Measurable φ := Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hm1 : Measurable (fun ω (i : Fin n) ↦ X (t i) ω) :=
    Measurable.of_eval fun i ↦ hX (t i)
  have hm2 : Measurable (fun ω (i : Fin n) ↦ X (t i + τ) ω) :=
    Measurable.of_eval fun i ↦ hX (t i + τ)
  change P.map (φ ∘ fun ω i ↦ X (t i) ω) = P.map (φ ∘ fun ω i ↦ X (t i + τ) ω)
  rw [← Measure.map_map hφ hm1, ← Measure.map_map hφ hm2]
  exact congrArg (Measure.map φ) (hS τ n t)

/-- Applying a measurable deterministic function preserves time-reflection symmetry (line 812). -/
theorem IsTimeSymmetric.comp_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : ∀ t, Measurable (X t)) (hT : IsTimeSymmetric X P) {f : ℝ → ℝ}
    (hf : Measurable f) : IsTimeSymmetric (fun t ω ↦ f (X t ω)) P := by
  intro n t
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ f (x i)
  have hφ : Measurable φ := Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hm1 : Measurable (fun ω (i : Fin n) ↦ X (t i) ω) :=
    Measurable.of_eval fun i ↦ hX (t i)
  have hm2 : Measurable (fun ω (i : Fin n) ↦ X (-t i) ω) :=
    Measurable.of_eval fun i ↦ hX (-t i)
  change P.map (φ ∘ fun ω i ↦ X (t i) ω) = P.map (φ ∘ fun ω i ↦ X (-t i) ω)
  rw [← Measure.map_map hφ hm1, ← Measure.map_map hφ hm2]
  exact congrArg (Measure.map φ) (hT n t)

/-- Applying a measurable deterministic function preserves Euclidean invariance `(E1)`
(line 812). -/
theorem IsEuclideanInvariant.comp_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : ∀ t, Measurable (X t)) (hE : IsEuclideanInvariant X P) {f : ℝ → ℝ}
    (hf : Measurable f) : IsEuclideanInvariant (fun t ω ↦ f (X t ω)) P :=
  isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr
    ⟨hE.isStationary.comp_measurable hX hf, hE.isTimeSymmetric.comp_measurable hX hf⟩

/-- Applying a measurable deterministic function preserves cylindrical mixing `(E3)` (line 889). -/
theorem IsMixing.comp_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hM : IsMixing X P) {f : ℝ → ℝ} (hf : Measurable f) :
    IsMixing (fun t ω ↦ f (X t ω)) P := by
  intro p q t s F G hF ⟨C, hC⟩ hG ⟨D, hD⟩
  let F' : (Fin p → ℝ) → ℝ := fun x ↦ F (fun i ↦ f (x i))
  let G' : (Fin q → ℝ) → ℝ := fun y ↦ G (fun j ↦ f (y j))
  have hF' : Measurable F' :=
    hF.comp (Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i))
  have hG' : Measurable G' :=
    hG.comp (Measurable.of_eval fun j ↦ hf.comp (measurable_pi_apply j))
  exact hM p q t s F' G' hF' ⟨C, fun _ ↦ hC _⟩ hG' ⟨D, fun _ ↦ hD _⟩

end DeterministicFunctions

/-! ### 2. Random Functions & Neural Networks -/

section RandomFunctions

/-- **Theorem `\label{deep_nnqm_theorem}`** (product-space form): if $x_t$ is reflection positive on
$(\Omega, P)$ and $\phi_\theta : \mathbb{R} \to \mathbb{R}$ is a jointly measurable family of
random functions indexed by $(\Theta, P_\theta)$, then
$y_t(\omega, \theta) = \phi_\theta(x_t(\omega))$ is reflection positive on $P \otimes P_\theta$. -/
theorem IsReflectionPositive.random_function_prod {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Pθ : Measure Θ} [IsProbabilityMeasure Pθ] (hX_meas : ∀ t, Measurable (X t))
    (hX : IsReflectionPositive X P) {φ : Θ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ)) :
    IsReflectionPositive (fun t (ωθ : Ω × Θ) ↦ φ ωθ.2 (X t ωθ.1)) (P.prod Pθ) := by
  intro n t ht F hF ⟨C, hC⟩
  let H : Ω × Θ → ℂ := fun ωθ ↦
    F (fun i ↦ φ ωθ.2 (X (t i) ωθ.1)) *
      starRingEnd ℂ (F (fun i ↦ φ ωθ.2 (X (-t i) ωθ.1)))
  have hH_meas : Measurable H :=
    (hF.comp (Measurable.of_eval fun i ↦
      hφ.comp (measurable_snd.prodMk ((hX_meas (t i)).comp measurable_fst)))).mul
      (continuous_star.measurable.comp (hF.comp (Measurable.of_eval fun i ↦
        hφ.comp (measurable_snd.prodMk ((hX_meas (-t i)).comp measurable_fst)))))
  have hH_bdd : ∀ ωθ, ‖H ωθ‖ ≤ max C 0 ^ 2 := fun ωθ ↦ by
    dsimp [H]; rw [norm_mul, Complex.norm_conj, pow_two]
    exact mul_le_mul ((hC _).trans (le_max_left C 0)) ((hC _).trans (le_max_left C 0))
      (norm_nonneg _) (le_max_right C 0)
  have hH_int : Integrable H (P.prod Pθ) := integrable_of_bdd_arch hH_meas hH_bdd
  have hslice (θ : Θ) : ∃ r : ℝ, 0 ≤ r ∧ (∫ ω, H (ω, θ) ∂P) = (r : ℂ) := by
    let Fθ : (Fin n → ℝ) → ℂ := fun x ↦ F (fun i ↦ φ θ (x i))
    have hFθ : Measurable Fθ :=
      hF.comp (Measurable.of_eval fun i ↦
        hφ.comp (measurable_const.prodMk (measurable_pi_apply i)))
    exact hX n t ht Fθ hFθ ⟨C, fun _ ↦ hC _⟩
  let g : Θ → ℂ := fun θ ↦ ∫ ω, H (ω, θ) ∂P
  have hg_int : Integrable g Pθ := hH_int.integral_prod_right
  have hg_re_nonneg : ∀ θ, 0 ≤ (g θ).re := fun θ ↦ by
    obtain ⟨r, hr, hrg⟩ := hslice θ; dsimp [g]; rw [hrg]; simpa using hr
  have hg_im_zero : ∀ θ, (g θ).im = 0 := fun θ ↦ by
    obtain ⟨r, _, hrg⟩ := hslice θ; dsimp [g]; rw [hrg]; simp
  refine ⟨(∫ θ, g θ ∂Pθ).re, ?_, ?_⟩
  · change 0 ≤ RCLike.re (∫ θ, g θ ∂Pθ)
    rw [← integral_re hg_int]; exact integral_nonneg hg_re_nonneg
  · rw [integral_prod_symm H hH_int]
    refine Complex.ext rfl ?_
    change RCLike.im (∫ θ, g θ ∂Pθ) = 0
    rw [← integral_im hg_int]; simp [hg_im_zero]

/-- **Theorem `\label{deep_nnqm_theorem}`** (bounded random function form): for a
reflection-positive process $x_t$ and a uniformly bounded jointly measurable random function family
$\phi_\theta$, $y_t = \phi_\theta(x_t)$ is reflection positive. -/
theorem IsReflectionPositive.random_function_bdd_prod {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Pθ : Measure Θ} [IsProbabilityMeasure Pθ] (hX_meas : ∀ t, Measurable (X t))
    (hX : IsReflectionPositive X P) {φ : Θ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ))
    (_hφ_bdd : ∃ M : ℝ, ∀ θ x, |φ θ x| ≤ M) :
    IsReflectionPositive (fun t (ωθ : Ω × Θ) ↦ φ ωθ.2 (X t ωθ.1)) (P.prod Pθ) :=
  hX.random_function_prod hX_meas hφ

/-- **Theorem `\label{deep_nnqm_theorem}`** (single-space `IndepFun` form): if $x_t$ is reflection
positive on $(\Omega, P)$ and $\theta : \Omega \to \Theta$ is independent of $x$, then
$y_t(\omega) = \phi_{\theta(\omega)}(x_t(\omega))$ is reflection positive on $(\Omega, P)$. -/
theorem IsReflectionPositive.random_function_of_indepFun {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {X : ℝ → Ω → ℝ} {θ : Ω → Θ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX_meas : ∀ t, Measurable (X t)) (hθ : Measurable θ)
    (hInd : IndepFun (fun ω t ↦ X t ω) θ P) (hX : IsReflectionPositive X P)
    {φ : Θ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ)) :
    IsReflectionPositive (fun t ω ↦ φ (θ ω) (X t ω)) P := by
  let Ω₀ := ℝ → ℝ
  let Φ : Ω → Ω₀ := fun ω t ↦ X t ω
  have hΦ : Measurable Φ := Measurable.of_eval hX_meas
  let P₀ : Measure Ω₀ := P.map Φ
  let Pθ : Measure Θ := P.map θ
  let X₀ : ℝ → Ω₀ → ℝ := fun t η ↦ η t
  have hX₀_meas : ∀ t, Measurable (X₀ t) := fun t ↦ measurable_pi_apply t
  have hlaw₀ : HasSameFiniteDimLaws X P X₀ P₀ := fun n t ↦ by
    rw [Measure.map_map (Measurable.of_eval fun i ↦ hX₀_meas (t i)) hΦ]; rfl
  have hprod := ((hlaw₀.isReflectionPositive_congr hX_meas hX₀_meas).mp hX).random_function_prod
    hX₀_meas (Pθ := Pθ) hφ
  have hmap_prod : P.map (fun ω ↦ (Φ ω, θ ω)) = P₀.prod Pθ :=
    hInd.map_prod_eq_prod_map_map hΦ.aemeasurable hθ.aemeasurable
  have hlaw_y : HasSameFiniteDimLaws (fun t (p : Ω₀ × Θ) ↦ φ p.2 (X₀ t p.1)) (P₀.prod Pθ)
      (fun t ω ↦ φ (θ ω) (X t ω)) P := fun n t ↦ by
    let Ψ : Ω₀ × Θ → Fin n → ℝ := fun p i ↦ φ p.2 (X₀ (t i) p.1)
    have hΨ : Measurable Ψ := Measurable.of_eval fun i ↦
      hφ.comp (measurable_snd.prodMk ((hX₀_meas (t i)).comp measurable_fst))
    rw [← hmap_prod, Measure.map_map hΨ (hΦ.prodMk hθ)]; rfl
  exact (hlaw_y.isReflectionPositive_congr
    (fun t ↦ hφ.comp (measurable_snd.prodMk ((hX₀_meas t).comp measurable_fst)))
    (fun t ↦ hφ.comp (hθ.prodMk (hX_meas t)))).mp hprod

/-- **Theorem `\label{deep_nnqm_theorem}`** for a `NeuralNetwork`: applying a neural network
$\phi_\theta$ with independent parameter law $P_\theta$ to a reflection-positive process $x_t$
yields a reflection-positive process. -/
theorem IsReflectionPositive.neuralNetwork_prod {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX_meas : ∀ t, Measurable (X t)) (hX : IsReflectionPositive X P) (nn : NeuralNetwork Θ)
    (harch : Measurable (Function.uncurry nn.arch)) :
    IsReflectionPositive (fun t (ωθ : Ω × Θ) ↦ nn.arch ωθ.2 (X t ωθ.1))
      (P.prod nn.paramMeasure) :=
  @IsReflectionPositive.random_function_prod Ω Θ _ _ X P _ nn.paramMeasure
    nn.isProbabilityMeasure hX_meas hX nn.arch harch

/-- Applying an independent random function preserves stationarity (line 886). -/
theorem IsStationary.random_function_prod {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {X : ℝ → Ω → ℝ} {P : Measure Ω} {Pθ : Measure Θ}
    [IsProbabilityMeasure Pθ] (hX_meas : ∀ t, Measurable (X t)) (hS : IsStationary X P)
    {φ : Θ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ)) :
    IsStationary (fun t (ωθ : Ω × Θ) ↦ φ ωθ.2 (X t ωθ.1)) (P.prod Pθ) := by
  intro τ n t
  let Ψ : (Fin n → ℝ) × Θ → Fin n → ℝ := fun p i ↦ φ p.2 (p.1 i)
  have hΨ : Measurable Ψ := Measurable.of_eval fun i ↦
    hφ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  let F₁ : Ω → Fin n → ℝ := fun ω i ↦ X (t i) ω
  let F₂ : Ω → Fin n → ℝ := fun ω i ↦ X (t i + τ) ω
  have hF₁ : Measurable F₁ := Measurable.of_eval fun i ↦ hX_meas (t i)
  have hF₂ : Measurable F₂ := Measurable.of_eval fun i ↦ hX_meas (t i + τ)
  have heq1 : (P.prod Pθ).map (fun ωθ (i : Fin n) ↦ φ ωθ.2 (X (t i) ωθ.1)) =
      ((P.map F₁).prod (Pθ.map id)).map Ψ := by
    change (P.prod Pθ).map (Ψ ∘ Prod.map F₁ id) = _
    rw [← Measure.map_map hΨ (hF₁.prodMap measurable_id),
      ← Measure.map_prod_map P Pθ hF₁ measurable_id]
  have heq2 : (P.prod Pθ).map (fun ωθ (i : Fin n) ↦ φ ωθ.2 (X (t i + τ) ωθ.1)) =
      ((P.map F₂).prod (Pθ.map id)).map Ψ := by
    change (P.prod Pθ).map (Ψ ∘ Prod.map F₂ id) = _
    rw [← Measure.map_map hΨ (hF₂.prodMap measurable_id),
      ← Measure.map_prod_map P Pθ hF₂ measurable_id]
  rw [heq1, heq2, hS τ n t]

/-- Applying an independent random function preserves time-reflection symmetry (line 886). -/
theorem IsTimeSymmetric.random_function_prod {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {X : ℝ → Ω → ℝ} {P : Measure Ω} {Pθ : Measure Θ}
    [IsProbabilityMeasure Pθ] (hX_meas : ∀ t, Measurable (X t)) (hT : IsTimeSymmetric X P)
    {φ : Θ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ)) :
    IsTimeSymmetric (fun t (ωθ : Ω × Θ) ↦ φ ωθ.2 (X t ωθ.1)) (P.prod Pθ) := by
  intro n t
  let Ψ : (Fin n → ℝ) × Θ → Fin n → ℝ := fun p i ↦ φ p.2 (p.1 i)
  have hΨ : Measurable Ψ := Measurable.of_eval fun i ↦
    hφ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  let F₁ : Ω → Fin n → ℝ := fun ω i ↦ X (t i) ω
  let F₂ : Ω → Fin n → ℝ := fun ω i ↦ X (-t i) ω
  have hF₁ : Measurable F₁ := Measurable.of_eval fun i ↦ hX_meas (t i)
  have hF₂ : Measurable F₂ := Measurable.of_eval fun i ↦ hX_meas (-t i)
  have heq1 : (P.prod Pθ).map (fun ωθ (i : Fin n) ↦ φ ωθ.2 (X (t i) ωθ.1)) =
      ((P.map F₁).prod (Pθ.map id)).map Ψ := by
    change (P.prod Pθ).map (Ψ ∘ Prod.map F₁ id) = _
    rw [← Measure.map_map hΨ (hF₁.prodMap measurable_id),
      ← Measure.map_prod_map P Pθ hF₁ measurable_id]
  have heq2 : (P.prod Pθ).map (fun ωθ (i : Fin n) ↦ φ ωθ.2 (X (-t i) ωθ.1)) =
      ((P.map F₂).prod (Pθ.map id)).map Ψ := by
    change (P.prod Pθ).map (Ψ ∘ Prod.map F₂ id) = _
    rw [← Measure.map_map hΨ (hF₂.prodMap measurable_id),
      ← Measure.map_prod_map P Pθ hF₂ measurable_id]
  rw [heq1, heq2, hT n t]

/-- Applying an independent random function preserves Euclidean invariance `(E1)` (line 886). -/
theorem IsEuclideanInvariant.random_function_prod {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {X : ℝ → Ω → ℝ} {P : Measure Ω} {Pθ : Measure Θ}
    [IsProbabilityMeasure Pθ] (hX_meas : ∀ t, Measurable (X t)) (hE : IsEuclideanInvariant X P)
    {φ : Θ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ)) :
    IsEuclideanInvariant (fun t (ωθ : Ω × Θ) ↦ φ ωθ.2 (X t ωθ.1)) (P.prod Pθ) :=
  isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr
    ⟨hE.isStationary.random_function_prod hX_meas hφ,
      hE.isTimeSymmetric.random_function_prod hX_meas hφ⟩

end RandomFunctions

/-! ### 3. Multi-Layer Deep NN-QM Architectures (Section 4.1, eqs. 4.4–4.6) -/

section DeepNNQMArchitecture

/-- A single layer of a deep neural network quantum mechanics (eqs. 4.4–4.5): maps $d_{\mathrm{in}}$
input processes $y^{(1)}, \ldots, y^{(d_{\mathrm{in}})}$ to $d_{\mathrm{out}}$ output processes
$z^{(i)}_t = \phi_\theta^{(i)}(\sum_{j=1}^{d_{\mathrm{in}}} c_j^{(i)}(\theta)\, y_t^{(j)})$
with parameter space $(\Theta, P_\theta)$. -/
structure DeepNNQMLayer (d_in d_out : ℕ) where
  /-- Layer parameter space. -/
  Θ : Type
  /-- Measurable space structure on `Θ`. -/
  instMeasurableSpace : MeasurableSpace Θ
  /-- Probability law on layer parameters. -/
  Pθ : Measure Θ
  /-- `Pθ` is a probability measure. -/
  instIsProbabilityMeasure : IsProbabilityMeasure Pθ
  /-- Linear combination weights $c_j^{(i)}(\theta)$. -/
  c : Θ → Fin d_out → Fin d_in → ℝ
  /-- Measurability of the linear combination weights. -/
  hc : Measurable c
  /-- Node-wise random functions $\phi_\theta^{(i)}$. -/
  φ : Θ → Fin d_out → ℝ → ℝ
  /-- Joint measurability of $\phi_\theta^{(i)}(z)$. -/
  hφ : Measurable (fun p : Θ × Fin d_out × ℝ ↦ φ p.1 p.2.1 p.2.2)

attribute [instance] DeepNNQMLayer.instMeasurableSpace DeepNNQMLayer.instIsProbabilityMeasure

/-- Evaluation of a `DeepNNQMLayer` at parameter `θ` and input vector `y : Fin d_in → ℝ`. -/
def DeepNNQMLayer.eval {d_in d_out : ℕ} (L : DeepNNQMLayer d_in d_out) (θ : L.Θ)
    (y : Fin d_in → ℝ) (i : Fin d_out) : ℝ :=
  L.φ θ i (∑ j : Fin d_in, L.c θ i j * y j)

/-- Joint measurability of `DeepNNQMLayer.eval`. -/
theorem DeepNNQMLayer.measurable_eval {d_in d_out : ℕ} (L : DeepNNQMLayer d_in d_out) :
    Measurable (fun p : L.Θ × (Fin d_in → ℝ) ↦ L.eval p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hsum : Measurable (fun p : L.Θ × (Fin d_in → ℝ) ↦ ∑ j : Fin d_in, L.c p.1 i j * p.2 j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp L.hc)).comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd)
  exact L.hφ.comp (measurable_fst.prodMk (measurable_const.prodMk hsum))

/-- A `DeepNNQMLayer` preserves joint reflection positivity (eq. 4.4 / line 886). -/
theorem DeepNNQMLayer.isJointReflectionPositive {d_in d_out : ℕ} (L : DeepNNQMLayer d_in d_out)
    {Ω : Type*} [MeasurableSpace Ω] {Y : Fin d_in → ℝ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : ∀ j t, Measurable (Y j t))
    (hJ : IsJointReflectionPositive Y P) :
    IsJointReflectionPositive
      (fun i t (ωθ : Ω × L.Θ) ↦ L.eval ωθ.2 (fun j ↦ Y j t ωθ.1) i) (P.prod L.Pθ) := by
  intro n t ht F hF ⟨C, hC⟩
  let H : Ω × L.Θ → ℂ := fun ωθ ↦
    F (fun k i ↦ L.eval ωθ.2 (fun j ↦ Y j (t k) ωθ.1) i) *
      starRingEnd ℂ (F (fun k i ↦ L.eval ωθ.2 (fun j ↦ Y j (-t k) ωθ.1) i))
  have hH_meas : Measurable H := by
    have heval_pos :
        Measurable (fun ωθ : Ω × L.Θ ↦ fun k i ↦ L.eval ωθ.2 (fun j ↦ Y j (t k) ωθ.1) i) :=
      Measurable.of_eval fun k ↦ L.measurable_eval.comp
        (measurable_snd.prodMk (Measurable.of_eval fun j ↦ (hY j (t k)).comp measurable_fst))
    have heval_neg :
        Measurable (fun ωθ : Ω × L.Θ ↦ fun k i ↦ L.eval ωθ.2 (fun j ↦ Y j (-t k) ωθ.1) i) :=
      Measurable.of_eval fun k ↦ L.measurable_eval.comp
        (measurable_snd.prodMk (Measurable.of_eval fun j ↦ (hY j (-t k)).comp measurable_fst))
    exact (hF.comp heval_pos).mul (continuous_star.measurable.comp (hF.comp heval_neg))
  have hH_bdd : ∀ ωθ, ‖H ωθ‖ ≤ max C 0 ^ 2 := fun ωθ ↦ by
    dsimp [H]; rw [norm_mul, Complex.norm_conj, pow_two]
    exact mul_le_mul ((hC _).trans (le_max_left C 0)) ((hC _).trans (le_max_left C 0))
      (norm_nonneg _) (le_max_right C 0)
  have hH_int : Integrable H (P.prod L.Pθ) := integrable_of_bdd_arch hH_meas hH_bdd
  have hslice (θ : L.Θ) : ∃ r : ℝ, 0 ≤ r ∧ (∫ ω, H (ω, θ) ∂P) = (r : ℂ) := by
    let Fθ : (Fin n → Fin d_in → ℝ) → ℂ := fun x ↦ F (fun k i ↦ L.eval θ (x k) i)
    have hFθ : Measurable Fθ := hF.comp (Measurable.of_eval fun k ↦
      L.measurable_eval.comp (measurable_const.prodMk (measurable_pi_apply k)))
    exact hJ n t ht Fθ hFθ ⟨C, fun _ ↦ hC _⟩
  let g : L.Θ → ℂ := fun θ ↦ ∫ ω, H (ω, θ) ∂P
  have hg_int : Integrable g L.Pθ := hH_int.integral_prod_right
  have hre : (∫ θ, g θ ∂L.Pθ).re = ∫ θ, (g θ).re ∂L.Pθ := (integral_re hg_int).symm
  have him : (∫ θ, g θ ∂L.Pθ).im = ∫ θ, (g θ).im ∂L.Pθ := (integral_im hg_int).symm
  refine ⟨(∫ θ, g θ ∂L.Pθ).re, ?_, ?_⟩
  · rw [hre]
    refine integral_nonneg fun θ ↦ ?_
    obtain ⟨r, hr, hrg⟩ := hslice θ; dsimp [g]; rw [hrg]; simpa using hr
  · rw [integral_prod_symm H hH_int]
    refine Complex.ext rfl ?_
    change (∫ θ, g θ ∂L.Pθ).im = 0
    rw [him]
    have him0 : (fun θ ↦ (g θ).im) = fun _ ↦ (0 : ℝ) := funext fun θ ↦ by
      obtain ⟨r, _, hrg⟩ := hslice θ; dsimp [g]; rw [hrg]; simp
    simp [him0]

/-- A `DeepNNQMLayer` preserves joint Euclidean invariance (line 886). -/
theorem DeepNNQMLayer.isJointEuclideanInvariant {d_in d_out : ℕ} (L : DeepNNQMLayer d_in d_out)
    {Ω : Type*} [MeasurableSpace Ω] {Y : Fin d_in → ℝ → Ω → ℝ} {P : Measure Ω}
    (hY : ∀ j t, Measurable (Y j t)) (hE : IsJointEuclideanInvariant Y P) :
    IsJointEuclideanInvariant
      (fun i t (ωθ : Ω × L.Θ) ↦ L.eval ωθ.2 (fun j ↦ Y j t ωθ.1) i) (P.prod L.Pθ) := by
  refine ⟨fun τ n t ↦ ?_, fun n t ↦ ?_⟩
  · let Ψ : (Fin n → Fin d_in → ℝ) × L.Θ → Fin n → Fin d_out → ℝ :=
      fun p k i ↦ L.eval p.2 (p.1 k) i
    have hΨ : Measurable Ψ := Measurable.of_eval fun k ↦
      L.measurable_eval.comp (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))
    let F₁ : Ω → Fin n → Fin d_in → ℝ := fun ω k j ↦ Y j (t k) ω
    let F₂ : Ω → Fin n → Fin d_in → ℝ := fun ω k j ↦ Y j (t k + τ) ω
    have hF₁ : Measurable F₁ := Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦ hY j (t k)
    have hF₂ : Measurable F₂ :=
      Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦ hY j (t k + τ)
    have heq1 : (P.prod L.Pθ).map (fun ωθ (k : Fin n) (i : Fin d_out) ↦
          L.eval ωθ.2 (fun j ↦ Y j (t k) ωθ.1) i) =
        ((P.map F₁).prod (L.Pθ.map id)).map Ψ := by
      change (P.prod L.Pθ).map (Ψ ∘ Prod.map F₁ id) = _
      rw [← Measure.map_map hΨ (hF₁.prodMap measurable_id),
        ← Measure.map_prod_map P L.Pθ hF₁ measurable_id]
    have heq2 : (P.prod L.Pθ).map (fun ωθ (k : Fin n) (i : Fin d_out) ↦
          L.eval ωθ.2 (fun j ↦ Y j (t k + τ) ωθ.1) i) =
        ((P.map F₂).prod (L.Pθ.map id)).map Ψ := by
      change (P.prod L.Pθ).map (Ψ ∘ Prod.map F₂ id) = _
      rw [← Measure.map_map hΨ (hF₂.prodMap measurable_id),
        ← Measure.map_prod_map P L.Pθ hF₂ measurable_id]
    rw [heq1, heq2, hE.1 τ n t]
  · let Ψ : (Fin n → Fin d_in → ℝ) × L.Θ → Fin n → Fin d_out → ℝ :=
      fun p k i ↦ L.eval p.2 (p.1 k) i
    have hΨ : Measurable Ψ := Measurable.of_eval fun k ↦
      L.measurable_eval.comp (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))
    let F₁ : Ω → Fin n → Fin d_in → ℝ := fun ω k j ↦ Y j (t k) ω
    let F₂ : Ω → Fin n → Fin d_in → ℝ := fun ω k j ↦ Y j (-t k) ω
    have hF₁ : Measurable F₁ := Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦ hY j (t k)
    have hF₂ : Measurable F₂ :=
      Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦ hY j (-t k)
    have heq1 : (P.prod L.Pθ).map (fun ωθ (k : Fin n) (i : Fin d_out) ↦
          L.eval ωθ.2 (fun j ↦ Y j (t k) ωθ.1) i) =
        ((P.map F₁).prod (L.Pθ.map id)).map Ψ := by
      change (P.prod L.Pθ).map (Ψ ∘ Prod.map F₁ id) = _
      rw [← Measure.map_map hΨ (hF₁.prodMap measurable_id),
        ← Measure.map_prod_map P L.Pθ hF₁ measurable_id]
    have heq2 : (P.prod L.Pθ).map (fun ωθ (k : Fin n) (i : Fin d_out) ↦
          L.eval ωθ.2 (fun j ↦ Y j (-t k) ωθ.1) i) =
        ((P.map F₂).prod (L.Pθ.map id)).map Ψ := by
      change (P.prod L.Pθ).map (Ψ ∘ Prod.map F₂ id) = _
      rw [← Measure.map_map hΨ (hF₂.prodMap measurable_id),
        ← Measure.map_prod_map P L.Pθ hF₂ measurable_id]
    rw [heq1, heq2, hE.2 n t]

/-- Inductive multi-layer Deep Neural Network Quantum Mechanics architecture (Section 4.1,
eqs. 4.4–4.6), composing $N \ge 1$ `DeepNNQMLayer` blocks down to a scalar output process. -/
inductive DeepNNQM : ℕ → Type 1
  | single {d_in : ℕ} (L : DeepNNQMLayer d_in 1) : DeepNNQM d_in
  | cons {d_in d_mid : ℕ} (L : DeepNNQMLayer d_in d_mid) (rest : DeepNNQM d_mid) :
      DeepNNQM d_in

/-- Joint parameter space of a multi-layer `DeepNNQM`. -/
def DeepNNQM.ParamSpace : {d : ℕ} → DeepNNQM d → Type
  | _, .single L => L.Θ
  | _, .cons L rest => L.Θ × rest.ParamSpace

/-- Measurable space on `DeepNNQM.ParamSpace`. -/
instance DeepNNQM.paramMeasurableSpace :
    {d : ℕ} → (net : DeepNNQM d) → MeasurableSpace net.ParamSpace
  | _, .single L => L.instMeasurableSpace
  | _, .cons L rest =>
      @Prod.instMeasurableSpace L.Θ rest.ParamSpace L.instMeasurableSpace rest.paramMeasurableSpace

/-- Product probability law on `DeepNNQM.ParamSpace`. -/
noncomputable def DeepNNQM.paramLaw : {d : ℕ} → (net : DeepNNQM d) → Measure net.ParamSpace
  | _, .single L => L.Pθ
  | _, .cons L rest =>
      @Measure.prod L.Θ rest.ParamSpace L.instMeasurableSpace rest.paramMeasurableSpace
        L.Pθ rest.paramLaw

/-- `DeepNNQM.paramLaw` is a probability measure. -/
instance DeepNNQM.isProbabilityMeasure_paramLaw :
    {d : ℕ} → (net : DeepNNQM d) → IsProbabilityMeasure net.paramLaw
  | _, .single L => L.instIsProbabilityMeasure
  | _, .cons L rest =>
      @Measure.prod.instIsProbabilityMeasure L.Θ rest.ParamSpace
        L.instMeasurableSpace rest.paramMeasurableSpace
        L.Pθ rest.paramLaw L.instIsProbabilityMeasure rest.isProbabilityMeasure_paramLaw

/-- Forward evaluation of a multi-layer `DeepNNQM` from `Fin d → ℝ` to `ℝ`. -/
def DeepNNQM.eval : {d : ℕ} → (net : DeepNNQM d) → net.ParamSpace → (Fin d → ℝ) → ℝ
  | _, .single L, θ, y => L.eval θ y 0
  | _, .cons L rest, θ, y => rest.eval θ.2 (L.eval θ.1 y)

/-- Joint measurability of `DeepNNQM.eval`. -/
theorem DeepNNQM.measurable_eval :
    ∀ {d : ℕ} (net : DeepNNQM d),
      Measurable (fun p : net.ParamSpace × (Fin d → ℝ) ↦ net.eval p.1 p.2)
  | _, .single L => (measurable_pi_apply 0).comp L.measurable_eval
  | _, .cons L rest => by
      let : MeasurableSpace rest.ParamSpace := rest.paramMeasurableSpace
      have h1 : Measurable (fun p : (L.Θ × rest.ParamSpace) × (Fin _ → ℝ) ↦
          (p.1.2, L.eval p.1.1 p.2)) :=
        (measurable_snd.comp measurable_fst).prodMk
          (L.measurable_eval.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact (DeepNNQM.measurable_eval rest).comp h1

/-- Output stochastic process `net.process Y` obtained by feeding `Y : Fin d → ℝ → Ω → ℝ` into
`net : DeepNNQM d` with independent network parameters drawn from `net.paramLaw`. -/
def DeepNNQM.process {d : ℕ} {Ω : Type*} (net : DeepNNQM d) (Y : Fin d → ℝ → Ω → ℝ)
    (t : ℝ) (ωθ : Ω × net.ParamSpace) : ℝ :=
  net.eval ωθ.2 (fun j ↦ Y j t ωθ.1)

/-- Measurability of `net.process Y t` at every time `t`. -/
theorem DeepNNQM.measurable_process {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (net : DeepNNQM d)
    {Y : Fin d → ℝ → Ω → ℝ} (hY : ∀ j t, Measurable (Y j t)) (t : ℝ) :
    Measurable (net.process Y t) :=
  (DeepNNQM.measurable_eval net).comp
    (measurable_snd.prodMk (Measurable.of_eval fun j ↦ (hY j t).comp measurable_fst))

/-- **Multi-layer Deep NN-QM preserves reflection positivity** (Section 4.1, lines 868–886):
if the input processes `Y` are jointly reflection positive, then the output process `net.process Y`
of any deep NN-QM architecture is reflection positive. -/
theorem DeepNNQM.isReflectionPositive :
    ∀ {d : ℕ} (net : DeepNNQM d) {Ω : Type*} [MeasurableSpace Ω] {Y : Fin d → ℝ → Ω → ℝ}
      {P : Measure Ω} [IsProbabilityMeasure P],
      (∀ j t, Measurable (Y j t)) → IsJointReflectionPositive Y P →
      IsReflectionPositive (net.process Y) (P.prod net.paramLaw)
  | _, .single L, _, _, Y, P, _, hY, hJ => by
      have h1 := L.isJointReflectionPositive hY hJ
      have hfn : (fun (_ : Fin 1) t (ωθ : _ × L.Θ) ↦ L.eval ωθ.2 (fun j ↦ Y j t ωθ.1) 0) =
          (fun i t (ωθ : _ × L.Θ) ↦ L.eval ωθ.2 (fun j ↦ Y j t ωθ.1) i) :=
        funext fun i ↦ by rw [Fin.eq_zero i]
      exact (isJointReflectionPositive_one_iff
        (fun t (ωθ : _ × L.Θ) ↦ L.eval ωθ.2 (fun j ↦ Y j t ωθ.1) 0) (P.prod L.Pθ)).mp
        (by rw [hfn]; exact h1)
  | _, .cons L rest, Ω, _, Y, P, _, hY, hJ => by
      let : MeasurableSpace rest.ParamSpace := rest.paramMeasurableSpace
      let Z₁ : Fin _ → ℝ → (Ω × L.Θ) → ℝ :=
        fun i t ωθ₁ ↦ L.eval ωθ₁.2 (fun j ↦ Y j t ωθ₁.1) i
      have hZ₁_meas : ∀ i t, Measurable (Z₁ i t) := fun i t ↦
        (measurable_pi_apply i).comp (L.measurable_eval.comp
          (measurable_snd.prodMk (Measurable.of_eval fun j ↦ (hY j t).comp measurable_fst)))
      have hIH := DeepNNQM.isReflectionPositive rest hZ₁_meas (L.isJointReflectionPositive hY hJ)
      have hlaw : HasSameFiniteDimLaws (rest.process Z₁) ((P.prod L.Pθ).prod rest.paramLaw)
          ((DeepNNQM.cons L rest).process Y) (P.prod (DeepNNQM.cons L rest).paramLaw) := by
        intro n t
        have hmp : MeasurePreserving MeasurableEquiv.prodAssoc
            ((P.prod L.Pθ).prod rest.paramLaw) (P.prod (DeepNNQM.cons L rest).paramLaw) :=
          MeasureTheory.measurePreserving_prodAssoc P L.Pθ rest.paramLaw
        have hΨ : Measurable (fun ω' i ↦ (DeepNNQM.cons L rest).process Y (t i) ω') :=
          Measurable.of_eval fun k ↦ (DeepNNQM.cons L rest).measurable_process hY (t k)
        have hcomp : (fun ω i ↦ rest.process Z₁ (t i) ω) =
            (fun ω' i ↦ (DeepNNQM.cons L rest).process Y (t i) ω') ∘
              MeasurableEquiv.prodAssoc := rfl
        rw [hcomp]
        exact (Measure.map_map hΨ MeasurableEquiv.prodAssoc.measurable).symm.trans
          (congrArg (Measure.map (fun ω' i ↦ (DeepNNQM.cons L rest).process Y (t i) ω'))
            hmp.map_eq)
      exact (hlaw.isReflectionPositive_congr (rest.measurable_process hZ₁_meas)
        ((DeepNNQM.cons L rest).measurable_process hY)).mp hIH

/-- Multi-layer Deep NN-QM applied to any mutually independent collection of reflection-positive
processes yields a reflection-positive output process. -/
theorem DeepNNQM.isReflectionPositive_of_iIndepFun {d : ℕ} (net : DeepNNQM d) {Ω : Type*}
    [MeasurableSpace Ω] {Y : Fin d → ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ j t, Measurable (Y j t)) (hInd : iIndepFun (fun j ω t ↦ Y j t ω) P)
    (hRP : ∀ j, IsReflectionPositive (Y j) P) :
    IsReflectionPositive (net.process Y) (P.prod net.paramLaw) :=
  net.isReflectionPositive hY (IsJointReflectionPositive.of_iIndepFun hY hInd hRP)

/-- **Multi-layer Deep NN-QM preserves Euclidean invariance `(E1)`** (Section 4.1, line 886):
if the input processes `Y` are jointly stationary and time-reflection symmetric, then the output
process `net.process Y` is Euclidean invariant. -/
theorem DeepNNQM.isEuclideanInvariant :
    ∀ {d : ℕ} (net : DeepNNQM d) {Ω : Type*} [MeasurableSpace Ω] {Y : Fin d → ℝ → Ω → ℝ}
      {P : Measure Ω} [IsProbabilityMeasure P],
      (∀ j t, Measurable (Y j t)) → IsJointEuclideanInvariant Y P →
      IsEuclideanInvariant (net.process Y) (P.prod net.paramLaw)
  | _, .single L, _, _, Y, P, _, hY, hE => by
      have h1 := L.isJointEuclideanInvariant hY hE
      refine isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr
        ⟨fun τ n t ↦ ?_, fun n t ↦ ?_⟩
      · let proj : (Fin n → Fin 1 → ℝ) → (Fin n → ℝ) := fun x i ↦ x i 0
        have hproj : Measurable proj :=
          Measurable.of_eval fun i ↦ (measurable_pi_apply 0).comp (measurable_pi_apply i)
        have hm1 : Measurable (fun (ωθ : _ × L.Θ) (i : Fin n) (j : Fin 1) ↦
            L.eval ωθ.2 (fun k ↦ Y k (t i) ωθ.1) j) :=
          Measurable.of_eval fun i ↦ L.measurable_eval.comp
            (measurable_snd.prodMk (Measurable.of_eval fun k ↦ (hY k (t i)).comp measurable_fst))
        have hm2 : Measurable (fun (ωθ : _ × L.Θ) (i : Fin n) (j : Fin 1) ↦
            L.eval ωθ.2 (fun k ↦ Y k (t i + τ) ωθ.1) j) :=
          Measurable.of_eval fun i ↦ L.measurable_eval.comp (measurable_snd.prodMk
            (Measurable.of_eval fun k ↦ (hY k (t i + τ)).comp measurable_fst))
        have hcongr := congrArg (Measure.map proj) (h1.1 τ n t)
        rw [Measure.map_map hproj hm1, Measure.map_map hproj hm2] at hcongr
        exact hcongr
      · let proj : (Fin n → Fin 1 → ℝ) → (Fin n → ℝ) := fun x i ↦ x i 0
        have hproj : Measurable proj :=
          Measurable.of_eval fun i ↦ (measurable_pi_apply 0).comp (measurable_pi_apply i)
        have hm1 : Measurable (fun (ωθ : _ × L.Θ) (i : Fin n) (j : Fin 1) ↦
            L.eval ωθ.2 (fun k ↦ Y k (t i) ωθ.1) j) :=
          Measurable.of_eval fun i ↦ L.measurable_eval.comp
            (measurable_snd.prodMk (Measurable.of_eval fun k ↦ (hY k (t i)).comp measurable_fst))
        have hm2 : Measurable (fun (ωθ : _ × L.Θ) (i : Fin n) (j : Fin 1) ↦
            L.eval ωθ.2 (fun k ↦ Y k (-t i) ωθ.1) j) :=
          Measurable.of_eval fun i ↦ L.measurable_eval.comp
            (measurable_snd.prodMk (Measurable.of_eval fun k ↦ (hY k (-t i)).comp measurable_fst))
        have hcongr := congrArg (Measure.map proj) (h1.2 n t)
        rw [Measure.map_map hproj hm1, Measure.map_map hproj hm2] at hcongr
        exact hcongr
  | _, .cons L rest, Ω, _, Y, P, _, hY, hE => by
      let : MeasurableSpace rest.ParamSpace := rest.paramMeasurableSpace
      let Z₁ : Fin _ → ℝ → (Ω × L.Θ) → ℝ :=
        fun i t ωθ₁ ↦ L.eval ωθ₁.2 (fun j ↦ Y j t ωθ₁.1) i
      have hZ₁_meas : ∀ i t, Measurable (Z₁ i t) := fun i t ↦
        (measurable_pi_apply i).comp (L.measurable_eval.comp
          (measurable_snd.prodMk (Measurable.of_eval fun j ↦ (hY j t).comp measurable_fst)))
      have hIH := DeepNNQM.isEuclideanInvariant rest hZ₁_meas (L.isJointEuclideanInvariant hY hE)
      have hlaw : HasSameFiniteDimLaws (rest.process Z₁) ((P.prod L.Pθ).prod rest.paramLaw)
          ((DeepNNQM.cons L rest).process Y) (P.prod (DeepNNQM.cons L rest).paramLaw) := by
        intro n t
        have hmp : MeasurePreserving MeasurableEquiv.prodAssoc
            ((P.prod L.Pθ).prod rest.paramLaw) (P.prod (DeepNNQM.cons L rest).paramLaw) :=
          MeasureTheory.measurePreserving_prodAssoc P L.Pθ rest.paramLaw
        have hΨ : Measurable (fun ω' (i : Fin n) ↦ (DeepNNQM.cons L rest).process Y (t i) ω') :=
          Measurable.of_eval fun k ↦ (DeepNNQM.cons L rest).measurable_process hY (t k)
        have hcomp : (fun ω i ↦ rest.process Z₁ (t i) ω) =
            (fun ω' i ↦ (DeepNNQM.cons L rest).process Y (t i) ω') ∘
              MeasurableEquiv.prodAssoc := rfl
        rw [hcomp]
        exact (Measure.map_map hΨ MeasurableEquiv.prodAssoc.measurable).symm.trans
          (congrArg (Measure.map (fun ω' i ↦ (DeepNNQM.cons L rest).process Y (t i) ω'))
            hmp.map_eq)
      exact isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr
        ⟨hlaw.isStationary_congr.mp hIH.isStationary,
          hlaw.isTimeSymmetric_congr.mp hIH.isTimeSymmetric⟩

end DeepNNQMArchitecture

/-! ### 4. Counterexamples for Mixing Under Random Shifts and Markov Sums -/

section Counterexamples

private noncomputable def rademacherSignArch (b : Bool) : ℝ := if b then 1 else -1

private lemma measurable_rademacherSignArch : Measurable rademacherSignArch :=
  measurable_of_countable rademacherSignArch

private lemma integral_rademacherSignArch :
    ∫ b, rademacherSignArch b ∂rademacherBoolMeasure = 0 := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have ht : Integrable rademacherSignArch ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    integrable_of_bdd_arch measurable_rademacherSignArch (C := 1) fun b ↦ by
      cases b <;> simp [rademacherSignArch]
  have hf : Integrable rademacherSignArch ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    integrable_of_bdd_arch measurable_rademacherSignArch (C := 1) fun b ↦ by
      cases b <;> simp [rademacherSignArch]
  rw [rademacherBoolMeasure_def, integral_add_measure ht hf, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [rademacherSignArch]

private lemma integral_rademacherSignArch_sq :
    ∫ b, rademacherSignArch b ^ 2 ∂rademacherBoolMeasure = 1 := by
  have hpt : (fun b ↦ rademacherSignArch b ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext b; cases b <;> simp [rademacherSignArch]
  rw [hpt, integral_const, probReal_univ, one_smul]

/-- **Random-shift non-mixing counterexample** (Section 4.1 line 889 & Section 4.2.2 eq. 4.40):
adding an independent random bias $\theta \in \{-1, +1\}$ (`rademacherBoolMeasure`) to a mixing
process (here $x_t = 0$) produces a stationary, time-symmetric, reflection-positive `IsMQM` process
$y_t = x_t + \theta$ that **fails** cylindrical mixing (`¬ IsMixing`) and two-point cluster
decomposition (`¬ HasTwoPointClusterDecomposition`). -/
theorem not_isMixing_random_rademacher_shift :
    let Y : ℝ → PUnit.{1} × Bool → ℝ := fun _ p ↦ (0 : ℝ) + (if p.2 then 1 else -1)
    let P : Measure (PUnit.{1} × Bool) := (Measure.dirac PUnit.unit).prod rademacherBoolMeasure
    IsMQM Y P ∧ IsEuclideanInvariant Y P ∧ IsReflectionPositive Y P ∧
      ¬ IsMixing Y P ∧ ¬ HasTwoPointClusterDecomposition Y P := by
  intro Y P
  have hP : IsProbabilityMeasure P := inferInstance
  have hY_meas : ∀ t, Measurable (Y t) := fun _ ↦
    measurable_const.add (measurable_rademacherSignArch.comp measurable_snd)
  have hY_bdd : ∀ t p, |Y t p| ≤ 1 := fun _ p ↦ by
    dsimp [Y]; cases p.2 <;> norm_num
  have hMQM : IsMQM Y P :=
    ⟨hP, hY_meas, fun t ↦ MemLp.of_bound (hY_meas t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ hY_bdd t p),
      fun s ↦ by
        have hzero : (fun t : ℝ ↦ ∫ p, (Y t p - Y s p) ^ 2 ∂P) = fun _ ↦ 0 := by
          ext t; simp [Y]
        rw [hzero]; exact tendsto_const_nhds⟩
  have hEuc : IsEuclideanInvariant Y P := fun ε τ _ n t ↦ rfl
  have hRP : IsReflectionPositive Y P := by
    have h0 : IsReflectionPositive (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))
        (Measure.dirac PUnit.unit) :=
      (isOSQuantumModel_const.{0, 0} 0).1.isReflectionPositive
    exact h0.random_function_prod (fun _ ↦ measurable_const)
      (Pθ := rademacherBoolMeasure) (φ := fun (b : Bool) (x : ℝ) ↦ x + rademacherSignArch b)
      (measurable_snd.add (measurable_rademacherSignArch.comp measurable_fst))
  have hmp2 : MeasurePreserving Prod.snd P rademacherBoolMeasure := measurePreserving_snd
  have hmean (t : ℝ) : ∫ p, Y t p ∂P = 0 := by
    have hpt : (fun p : PUnit × Bool ↦ Y t p) = rademacherSignArch ∘ Prod.snd := by
      ext p; simp [Y, rademacherSignArch]
    rw [hpt, Function.comp_def, ← integral_map measurable_snd.aemeasurable
      measurable_rademacherSignArch.aestronglyMeasurable, hmp2.map_eq, integral_rademacherSignArch]
  have htwo (t s : ℝ) : schwinger Y P ![t, s] = 1 := by
    rw [schwinger_two_eq]
    have hpt : (fun p : PUnit × Bool ↦ Y t p * Y s p) = fun p ↦ rademacherSignArch p.2 ^ 2 := by
      ext p; dsimp [Y, rademacherSignArch]; cases p.2 <;> norm_num
    rw [hpt]
    rw [← integral_map measurable_snd.aemeasurable
      (measurable_rademacherSignArch.pow_const 2).aestronglyMeasurable,
      hmp2.map_eq, integral_rademacherSignArch_sq]
  have hnot_clust : ¬ HasTwoPointClusterDecomposition Y P := by
    intro hC
    have h0 := hC 0 0
    simp_rw [htwo, hmean, mul_zero, sub_zero] at h0
    exact zero_ne_one (tendsto_nhds_unique h0 (tendsto_const_nhds (x := (1 : ℝ))))
  have hnot_mix : ¬ IsMixing Y P := fun hM ↦
    hnot_clust (hM.hasTwoPointClusterDecomposition_of_bdd ⟨1, hY_bdd⟩)
  exact ⟨hMQM, hEuc, hRP, hnot_mix, hnot_clust⟩

/-- **Non-Markov sum witness** (Section 4.1, line 798): there exist two independent, symmetric,
stationary Markov processes $X_t$ and $Y_t$ on a probability space whose sum $Z_t = X_t + Y_t$
is **not** a Markov process. -/
theorem exists_markov_sum_not_isMarkovProcess :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : ℝ → Ω → ℝ),
      (∀ t, Measurable (X t)) ∧ (∀ t, Measurable (Y t)) ∧
      IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P ∧
      IsEuclideanInvariant X P ∧ IsMarkovProcess X P ∧
      IsEuclideanInvariant Y P ∧ IsMarkovProcess Y P ∧
      ¬ IsMarkovProcess (fun t ω ↦ X t ω + Y t ω) P := by
  let Ω := Bool × (ℝ → Bool)
  let P : Measure Ω := rademacherBoolMeasure.prod rademacherPathMeasure
  let X : ℝ → Ω → ℝ := fun _ p ↦ rademacherSignArch p.1
  let Y : ℝ → Ω → ℝ := fun t p ↦ rademacherProcess t p.2
  have hP : IsProbabilityMeasure P := inferInstance
  have hX_meas : ∀ t, Measurable (X t) := fun _ ↦
    measurable_rademacherSignArch.comp measurable_fst
  have hY_meas : ∀ t, Measurable (Y t) :=
    fun t ↦ (measurable_rademacherProcess t).comp measurable_snd
  have hInd : IndepFun (fun p t ↦ X t p) (fun p t ↦ Y t p) P :=
    (indepFun_prod_fst_snd rademacherBoolMeasure rademacherPathMeasure).comp
      (Measurable.of_eval fun _ ↦ measurable_rademacherSignArch)
      (Measurable.of_eval fun t ↦ measurable_rademacherProcess t)
  have hX_euc : IsEuclideanInvariant X P := fun _ _ _ _ _ ↦ rfl
  have hX_markov : IsMarkovProcess X P := by
    intro n t _ u _ g hg _
    have hsig : tupleSigma X t = timeSigma X (t (Fin.last n)) := by
      refine le_antisymm ?_ (timeSigma_le_tupleSigma X t (Fin.last n))
      rw [tupleSigma_def, timeSigma_def]
      let ψ : ℝ → Fin (n + 1) → ℝ := fun x _ ↦ x
      have hψ : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_id
      have hcomp : (fun p : Ω ↦ fun _ : Fin (n + 1) ↦ rademacherSignArch p.1) =
          ψ ∘ fun p : Ω ↦ rademacherSignArch p.1 := rfl
      change MeasurableSpace.comap (fun p : Ω ↦ fun _ : Fin (n + 1) ↦ rademacherSignArch p.1) _ ≤
        MeasurableSpace.comap (fun p : Ω ↦ rademacherSignArch p.1) _
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hψ.comap_le
    rw [hsig]
  have hlawY : HasSameFiniteDimLaws rademacherProcess rademacherPathMeasure Y P := fun n t ↦ by
    have hm : Measurable (fun ω : ℝ → Bool ↦ fun i : Fin n ↦ rademacherProcess (t i) ω) :=
      Measurable.of_eval fun i ↦ measurable_rademacherProcess (t i)
    have hmp : MeasurePreserving Prod.snd P rademacherPathMeasure := measurePreserving_snd
    change rademacherPathMeasure.map (fun ω i ↦ rademacherProcess (t i) ω) =
      P.map ((fun ω i ↦ rademacherProcess (t i) ω) ∘ Prod.snd)
    rw [← Measure.map_map hm measurable_snd, hmp.map_eq]
  have hY_euc : IsEuclideanInvariant Y P :=
    isEuclideanInvariant_iff_stationary_and_timeSymmetric.mpr
      ⟨hlawY.isStationary_congr.mp isStationary_rademacherProcess,
        hlawY.isTimeSymmetric_congr.mp isTimeSymmetric_rademacherProcess⟩
  have hY_markov : IsMarkovProcess Y P :=
    (hlawY.isMarkovProcess_congr measurable_rademacherProcess hY_meas).mp
      isMarkovProcess_rademacherProcess
  refine ⟨Ω, inferInstance, P, hP, X, Y, hX_meas, hY_meas, hInd,
    hX_euc, hX_markov, hY_euc, hY_markov, ?_⟩
  intro hZ_markov
  let Z : ℝ → Ω → ℝ := fun t p ↦ X t p + Y t p
  let t : Fin 2 → ℝ := ![0, 1]
  have ht : StrictMono t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [t]
  let clamp2 : ℝ → ℝ := fun x ↦ max (-2) (min 2 x)
  have hclamp2_meas : Measurable clamp2 := by unfold clamp2; fun_prop
  have hclamp2_bdd : ∀ x, |clamp2 x| ≤ 2 := fun x ↦ by
    dsimp [clamp2]; rw [abs_le]; constructor <;> simp
  have hmark := hZ_markov 1 t ht 2 (by simp [t]) clamp2 hclamp2_meas ⟨2, hclamp2_bdd⟩
  have hlast : t (Fin.last 1) = 1 := rfl
  have hclamp_Z2 : (fun p : Ω ↦ clamp2 (Z 2 p)) = Z 2 := by
    ext p
    have hZ2_bdd : |Z 2 p| ≤ 2 := by
      rcases rademacherProcess_eq_one_or_neg_one 2 p.2 with h | h
      · dsimp [Z, X, Y, rademacherSignArch]; cases p.1 <;> simp [h]; norm_num
      · dsimp [Z, X, Y, rademacherSignArch]; cases p.1 <;> simp [h]; norm_num
    rw [abs_le] at hZ2_bdd
    dsimp [clamp2]; rw [min_eq_right hZ2_bdd.2, max_eq_right hZ2_bdd.1]
  rw [hclamp_Z2, hlast] at hmark
  let A : Set Ω := {p | p.1 = true ∧ p.2 0 = true ∧ p.2 1 = false}
  have hA_tup : MeasurableSet[tupleSigma Z t] A := by
    have hA_eq : A = (fun p : Ω ↦ fun i : Fin 2 ↦ Z (t i) p) ⁻¹' {v | v 0 = 2 ∧ v 1 = 0} := by
      ext p; simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, t, Matrix.cons_val_zero,
        Matrix.cons_val_one, Z, X, Y, rademacherSignArch]
      cases h0 : p.2 0 <;> cases h1 : p.2 1 <;> cases p.1 <;>
        simp [rademacherProcess_apply, h0, h1] <;> norm_num
    rw [hA_eq, tupleSigma_def]
    refine ⟨{v | v 0 = 2 ∧ v 1 = 0}, ?_, rfl⟩
    exact (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
  have hA_amb : MeasurableSet A :=
    tupleSigma_le_ambient (X := Z) (fun s ↦ (hX_meas s).add (hY_meas s)) t A hA_tup
  have hZ2_int : Integrable (Z 2) P :=
    integrable_of_bdd_arch ((hX_meas 2).add (hY_meas 2)) (C := 2) fun (p : Ω) ↦ by
      rcases rademacherProcess_eq_one_or_neg_one 2 p.2 with h | h
      · dsimp [Z, X, Y, rademacherSignArch]; cases p.1 <;> simp [h]; norm_num
      · dsimp [Z, X, Y, rademacherSignArch]; cases p.1 <;> simp [h]; norm_num
  have h_lhs : ∫ p in A, P[Z 2 | tupleSigma Z t] p ∂P = 1 / 8 := by
    rw [setIntegral_condExp (tupleSigma_le_ambient (X := Z) (fun s ↦ (hX_meas s).add (hY_meas s)) t)
      hZ2_int hA_tup]
    have hA_prod : A = ({true} : Set Bool) ×ˢ {ω : ℝ → Bool | ω 0 = true ∧ ω 1 = false} := by
      ext ⟨b, ω⟩; exact Iff.rfl
    have hZ2_on_A : Set.EqOn (Z 2) (fun p ↦ 1 + rademacherProcess 2 p.2) A := fun p hp ↦ by
      simp [Z, X, Y, rademacherSignArch, hp.1]
    rw [setIntegral_congr_fun hA_amb hZ2_on_A, hA_prod]
    let B : Set (ℝ → Bool) := {ω : ℝ → Bool | ω 0 = true ∧ ω 1 = false}
    have hB_meas : MeasurableSet B :=
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
    have hB_val : rademacherPathMeasure.real B = 1 / 4 := by
      have hindep : iIndepFun (fun (s : ℝ) (ω : ℝ → Bool) ↦ ω s) rademacherPathMeasure := by
        rw [rademacherPathMeasure_def]
        exact iIndepFun_infinitePi (P := fun _ : ℝ ↦ rademacherBoolMeasure)
          (X := fun (_ : ℝ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
      have h01 : IndepFun (fun ω : ℝ → Bool ↦ ω 0) (fun ω : ℝ → Bool ↦ ω 1) rademacherPathMeasure :=
        hindep.indepFun zero_ne_one
      have hB_inter : B = ((fun ω : ℝ → Bool ↦ ω 0) ⁻¹' {true}) ∩
          ((fun ω : ℝ → Bool ↦ ω 1) ⁻¹' {false}) := rfl
      rw [hB_inter, measureReal_def,
        h01.measure_inter_preimage_eq_mul {true} {false}
          (measurableSet_singleton true) (measurableSet_singleton false)]
      have hm0 : rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 0) = rademacherBoolMeasure := by
        rw [rademacherPathMeasure_def]; exact Measure.infinitePi_map_eval _ 0
      have hm1 : rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 1) = rademacherBoolMeasure := by
        rw [rademacherPathMeasure_def]; exact Measure.infinitePi_map_eval _ 1
      have h_t : rademacherPathMeasure ((fun ω : ℝ → Bool ↦ ω 0) ⁻¹' {true}) = 1 / 2 := by
        rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true), hm0,
          rademacherBoolMeasure_def]; simp
      have h_f : rademacherPathMeasure ((fun ω : ℝ → Bool ↦ ω 1) ⁻¹' {false}) = 1 / 2 := by
        rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton false), hm1,
          rademacherBoolMeasure_def]; simp
      rw [h_t, h_f]; norm_num
    have hrad0 : rademacherBoolMeasure.real ({true} : Set Bool) = 1 / 2 := by
      rw [measureReal_def, rademacherBoolMeasure_def]; simp
    have hintR2 : Integrable (rademacherProcess 2) rademacherPathMeasure :=
      integrable_of_bdd_arch (measurable_rademacherProcess 2) (C := 1) fun ω ↦ by
        rcases rademacherProcess_eq_one_or_neg_one 2 ω with h | h <;> rw [h] <;> norm_num
    have h_intB : ∫ ω in B, (1 + rademacherProcess 2 ω) ∂rademacherPathMeasure = 1 / 4 := by
      have hindep : iIndepFun (fun (s : ℝ) (ω : ℝ → Bool) ↦ ω s) rademacherPathMeasure := by
        rw [rademacherPathMeasure_def]
        exact iIndepFun_infinitePi (P := fun _ : ℝ ↦ rademacherBoolMeasure)
          (X := fun (_ : ℝ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
      have hfin := hindep.indepFun_finset {0, 1} {2} (by simp) (fun _ ↦ measurable_pi_apply _)
      have hB_ind : IndepFun (B.indicator (fun _ ↦ (1 : ℝ))) (rademacherProcess 2)
          rademacherPathMeasure := by
        let φ₀ : (↥({0, 1} : Finset ℝ) → Bool) → ℝ := fun y ↦
          if y ⟨0, by simp⟩ = true ∧ y ⟨1, by simp⟩ = false then 1 else 0
        have hφ₀ : Measurable φ₀ := measurable_of_countable φ₀
        have hcompB : B.indicator (fun _ ↦ (1 : ℝ)) =
            φ₀ ∘ fun (ω : ℝ → Bool) (s : ({0, 1} : Finset ℝ)) ↦ ω s := by
          ext ω; simp [B, φ₀, Set.indicator]
        rw [hcompB]
        exact hfin.comp hφ₀
          ((measurable_of_countable rademacherSignArch).comp (measurable_pi_apply ⟨2, by simp⟩))
      have hintB1 : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) rademacherPathMeasure :=
        (integrable_const (1 : ℝ)).indicator hB_meas
      have hint_prod : Integrable (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) ω * rademacherProcess 2 ω)
          rademacherPathMeasure :=
        hintR2.bdd_mul (c := 1) hintB1.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            by_cases hω : ω ∈ B <;> simp [hω])
      rw [← integral_indicator hB_meas]
      have hrew : (fun ω ↦ B.indicator (fun ω ↦ 1 + rademacherProcess 2 ω) ω) =
          fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) ω +
            B.indicator (fun _ ↦ (1 : ℝ)) ω * rademacherProcess 2 ω := by
        ext ω; by_cases hω : ω ∈ B <;> simp [hω]
      rw [hrew, integral_add hintB1 hint_prod,
        hB_ind.integral_fun_mul_eq_mul_integral
          hintB1.aestronglyMeasurable hintR2.aestronglyMeasurable,
        integral_indicator_const 1 hB_meas, smul_eq_mul, mul_one, hB_val]
      have hmean2 : ∫ ω, rademacherProcess 2 ω ∂rademacherPathMeasure = 0 := by
        have hm2 : rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 2) = rademacherBoolMeasure := by
          rw [rademacherPathMeasure_def]; exact Measure.infinitePi_map_eval _ 2
        change ∫ ω, rademacherSignArch (ω 2) ∂rademacherPathMeasure = 0
        rw [← integral_map (measurable_pi_apply 2).aemeasurable
          measurable_rademacherSignArch.aestronglyMeasurable, hm2, integral_rademacherSignArch]
      rw [hmean2, mul_zero, add_zero]
    rw [setIntegral_prod (fun p : Bool × (ℝ → Bool) ↦ 1 + rademacherProcess 2 p.2)
      (integrable_of_bdd_arch
        (measurable_const.add ((measurable_rademacherProcess 2).comp measurable_snd)) (C := 2)
        fun p ↦ by
          rcases rademacherProcess_eq_one_or_neg_one 2 p.2 with h | h <;> simp [h]; norm_num
        ).integrableOn]
    change ∫ _x in ({true} : Set Bool),
      ∫ y in B, 1 + rademacherProcess 2 y ∂rademacherPathMeasure ∂rademacherBoolMeasure = 1 / 8
    rw [h_intB, setIntegral_const, smul_eq_mul, hrad0]
    norm_num
  have h_rhs : ∫ p in A, P[Z 2 | timeSigma Z 1] p ∂P = 0 := by
    have hZ1_amb : timeSigma Z 1 ≤ (inferInstance : MeasurableSpace Ω) :=
      timeSigma_le_ambient (X := Z) (fun s ↦ (hX_meas s).add (hY_meas s)) 1
    have : SigmaFinite (P.trim hZ1_amb) :=
      (isFiniteMeasure_trim (μ := P) (hm := hZ1_amb)).toSigmaFinite
    have hZ2_split : P[Z 2 | timeSigma Z 1] =ᵐ[P] P[X 2 | timeSigma Z 1] + P[Y 2 | timeSigma Z 1] :=
      condExp_add (integrable_of_bdd_arch (hX_meas 2) (C := 1) fun (p : Ω) ↦ by
          dsimp [X, rademacherSignArch]; cases p.1 <;> norm_num)
        (integrable_of_bdd_arch (hY_meas 2) (C := 1) fun (p : Ω) ↦ by
          dsimp [Y]; rcases rademacherProcess_eq_one_or_neg_one 2 p.2 with h | h <;>
            rw [h] <;> norm_num) _
    have hY2_ind : Indep (MeasurableSpace.comap (Y 2) inferInstance) (timeSigma Z 1) P := by
      have hindep : iIndepFun (fun (s : ℝ) (ω : ℝ → Bool) ↦ ω s) rademacherPathMeasure := by
        rw [rademacherPathMeasure_def]
        exact iIndepFun_infinitePi (P := fun _ : ℝ ↦ rademacherBoolMeasure)
          (X := fun (_ : ℝ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
      have h12 : IndepFun (fun ω : ℝ → Bool ↦ ω 2) (fun ω : ℝ → Bool ↦ ω 1) rademacherPathMeasure :=
        hindep.indepFun (by norm_num)
      have h_pair : IndepFun (fun p : Ω ↦ p.2 2) (fun p : Ω ↦ (p.1, p.2 1)) P := by
        have h_pair' : IndepFun ((fun ω : ℝ → Bool ↦ ω 2) ∘ Prod.snd)
            (fun p : Ω ↦ (p.1, ((fun ω : ℝ → Bool ↦ ω 1) ∘ Prod.snd) p)) P := by
          rw [indepFun_iff_map_prod_eq_prod_map_map
            ((measurable_pi_apply 2).comp measurable_snd).aemeasurable
            (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd)).aemeasurable]
          let sw : Bool × (Bool × Bool) ≃ᵐ Bool × (Bool × Bool) :=
            { toFun := fun q ↦ (q.2.1, (q.1, q.2.2))
              invFun := fun q ↦ (q.2.1, (q.1, q.2.2))
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              measurable_toFun := (measurable_fst.comp measurable_snd).prodMk
                (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
              measurable_invFun := (measurable_fst.comp measurable_snd).prodMk
                (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) }
          have hcomp1 : (fun p : Ω ↦ (p.2 2, (p.1, p.2 1))) =
              sw ∘ fun p : Ω ↦ (p.1, (p.2 2, p.2 1)) := rfl
          have hmp_21 : rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ (ω 2, ω 1)) =
              (rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 2)).prod
                (rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 1)) :=
            h12.map_prod_eq_prod_map_map (measurable_pi_apply 2).aemeasurable
              (measurable_pi_apply 1).aemeasurable
          have hmap_l : P.map (fun p : Ω ↦ (p.2 2, (p.1, p.2 1))) =
              (rademacherBoolMeasure.prod ((rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 2)).prod
                (rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 1)))).map sw := by
            rw [hcomp1, ← Measure.map_map sw.measurable
              (measurable_fst.prodMk (((measurable_pi_apply 2).comp measurable_snd).prodMk
                ((measurable_pi_apply 1).comp measurable_snd)))]
            change ((rademacherBoolMeasure.prod rademacherPathMeasure).map
              (Prod.map id (fun ω : ℝ → Bool ↦ (ω 2, ω 1)))).map sw = _
            rw [← Measure.map_prod_map rademacherBoolMeasure rademacherPathMeasure measurable_id
              ((measurable_pi_apply 2).prodMk (measurable_pi_apply 1)), Measure.map_id, hmp_21]
          have hm2_p :
              P.map (fun p : Ω ↦ p.2 2) = rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 2) := by
            change (rademacherBoolMeasure.prod rademacherPathMeasure).map
              ((fun ω : ℝ → Bool ↦ ω 2) ∘ Prod.snd) = _
            rw [← Measure.map_map (measurable_pi_apply 2) measurable_snd,
              (measurePreserving_snd (μ := rademacherBoolMeasure)
                (ν := rademacherPathMeasure)).map_eq]
          have hm1_p : P.map (fun p : Ω ↦ (p.1, p.2 1)) =
              rademacherBoolMeasure.prod (rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 1)) := by
            change (rademacherBoolMeasure.prod rademacherPathMeasure).map
              (Prod.map id (fun ω : ℝ → Bool ↦ ω 1)) = _
            rw [← Measure.map_prod_map rademacherBoolMeasure rademacherPathMeasure measurable_id
              (measurable_pi_apply 1), Measure.map_id]
          change P.map (fun p : Ω ↦ (p.2 2, (p.1, p.2 1))) =
            (P.map (fun p : Ω ↦ p.2 2)).prod (P.map (fun p : Ω ↦ (p.1, p.2 1)))
          rw [hmap_l, hm2_p, hm1_p]
          set μ₂ := rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 2)
          set μ₁ := rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 1)
          refine Measure.ext_of_singleton fun ⟨b, a, c⟩ ↦ ?_
          rw [Measure.map_apply sw.measurable (measurableSet_singleton _)]
          have hpre : sw ⁻¹' {(b, (a, c))} = {(a, (b, c))} := by
            ext ⟨a', b', c'⟩
            simp only [sw, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_preimage,
              Set.mem_singleton_iff, Prod.mk.injEq]
            tauto
          rw [hpre, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
            ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
            Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
          ring
        exact h_pair'
      have hmY2 : MeasurableSpace.comap (Y 2) inferInstance ≤
          MeasurableSpace.comap (fun p : Ω ↦ p.2 2) inferInstance := by
        change MeasurableSpace.comap (rademacherSignArch ∘ fun p : Ω ↦ p.2 2) _ ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_rademacherSignArch.comap_le
      have hmZ1 : timeSigma Z 1 ≤
          MeasurableSpace.comap (fun p : Ω ↦ (p.1, p.2 1)) inferInstance := by
        rw [timeSigma_def]
        let g₁ : Bool × Bool → ℝ := fun q ↦ rademacherSignArch q.1 + rademacherSignArch q.2
        have hg₁ : Measurable g₁ := measurable_of_countable g₁
        have hcomp : Z 1 = g₁ ∘ fun p : Ω ↦ (p.1, p.2 1) := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hg₁.comap_le
      exact indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).mp h_pair) hmY2 hmZ1
    have hY2_ce : P[Y 2 | timeSigma Z 1] =ᵐ[P] 0 := by
      have hmean : ∫ p, Y 2 p ∂P = 0 := by
        have hm2 : rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 2) = rademacherBoolMeasure := by
          rw [rademacherPathMeasure_def]; exact Measure.infinitePi_map_eval _ 2
        have hm_snd2 : Measurable (fun p : Ω ↦ p.2 2) :=
          (measurable_pi_apply 2).comp measurable_snd
        have hmp : P.map (fun p : Ω ↦ p.2 2) = rademacherBoolMeasure := by
          change (rademacherBoolMeasure.prod rademacherPathMeasure).map
            ((fun ω : ℝ → Bool ↦ ω 2) ∘ Prod.snd) = _
          rw [← Measure.map_map (measurable_pi_apply 2) measurable_snd,
            (measurePreserving_snd (μ := rademacherBoolMeasure)
              (ν := rademacherPathMeasure)).map_eq, hm2]
        have hY2_eq : Y 2 = rademacherSignArch ∘ fun p : Ω ↦ p.2 2 := rfl
        rw [hY2_eq, Function.comp_def, ← integral_map (f := rademacherSignArch)
          hm_snd2.aemeasurable
          (measurable_rademacherSignArch.aestronglyMeasurable :
            AEStronglyMeasurable rademacherSignArch _),
          hmp, integral_rademacherSignArch]
      have hY2_int : Integrable (Y 2) P :=
        integrable_of_bdd_arch (hY_meas 2) (C := 1) fun p ↦ by
          dsimp [Y]; rcases rademacherProcess_eq_one_or_neg_one 2 p.2 with h | h <;>
            rw [h] <;> norm_num
      refine (ae_eq_condExp_of_forall_setIntegral_eq hZ1_amb hY2_int
        (fun s _ _ ↦ (integrable_const (0 : ℝ)).integrableOn) (fun s hs _ ↦ ?_)
        aestronglyMeasurable_const).symm
      have hind_meas : Measurable[timeSigma Z 1] (s.indicator (fun _ : Ω ↦ (1 : ℝ))) :=
        measurable_const.indicator hs
      have hind_indep : IndepFun (s.indicator (fun _ : Ω ↦ (1 : ℝ))) (Y 2) P := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le hY2_ind.symm hind_meas.comap_le le_rfl
      have hind_int : Integrable (s.indicator (fun _ : Ω ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator (hZ1_amb s hs)
      rw [setIntegral_const, smul_eq_mul, mul_zero, ← integral_indicator (hZ1_amb s hs)]
      have hrew_s : (fun p : Ω ↦ s.indicator (Y 2) p) =
          fun p : Ω ↦ s.indicator (fun _ : Ω ↦ (1 : ℝ)) p * Y 2 p := by
        ext p; by_cases hp : p ∈ s <;> simp [hp]
      rw [hrew_s, hind_indep.integral_fun_mul_eq_mul_integral
        hind_int.aestronglyMeasurable hY2_int.aestronglyMeasurable, hmean, mul_zero]
    have hX2_ce : ∀ᵐ p ∂P, Z 1 p = 0 → P[X 2 | timeSigma Z 1] p = 0 := by
      obtain ⟨φ, hφ_meas, hφ_eq⟩ :=
        (stronglyMeasurable_condExp (μ := P) (m := timeSigma Z 1)
          (f := X 2)).measurable.exists_eq_measurable_comp
      let flip : Ω ≃ᵐ Ω :=
        { toFun := fun p ↦ (!p.1, fun s ↦ !p.2 s)
          invFun := fun p ↦ (!p.1, fun s ↦ !p.2 s)
          left_inv := fun ⟨b, ω⟩ ↦ Prod.ext (Bool.not_not b) (funext fun s ↦ Bool.not_not (ω s))
          right_inv := fun ⟨b, ω⟩ ↦ Prod.ext (Bool.not_not b) (funext fun s ↦ Bool.not_not (ω s))
          measurable_toFun := (measurable_of_countable Bool.not).comp measurable_fst |>.prodMk
            (Measurable.of_eval fun s ↦ (measurable_of_countable Bool.not).comp
              ((measurable_pi_apply s).comp measurable_snd))
          measurable_invFun := (measurable_of_countable Bool.not).comp measurable_fst |>.prodMk
            (Measurable.of_eval fun s ↦ (measurable_of_countable Bool.not).comp
              ((measurable_pi_apply s).comp measurable_snd)) }
      have hflip_bool : rademacherBoolMeasure.map Bool.not = rademacherBoolMeasure := by
        refine Measure.ext_of_singleton fun b ↦ ?_
        rw [Measure.map_apply (measurable_of_countable Bool.not) (measurableSet_singleton b)]
        cases b <;> simp [rademacherBoolMeasure_def, add_comm]
      have hflip_path : rademacherPathMeasure.map (fun (ω : ℝ → Bool) s ↦ !ω s) =
          rademacherPathMeasure := by
        rw [rademacherPathMeasure_def,
          Measure.infinitePi_map_pi (fun _ : ℝ ↦ rademacherBoolMeasure)
            (fun _ ↦ measurable_of_countable Bool.not)]
        congr 1; exact funext fun _ ↦ hflip_bool
      have hflip_P : P.map flip = P := by
        have hg_meas : Measurable (fun (ω : ℝ → Bool) s ↦ !ω s) :=
          Measurable.of_eval fun s ↦ (measurable_of_countable Bool.not).comp (measurable_pi_apply s)
        have hfn_eq : (flip : Ω → Ω) = Prod.map Bool.not (fun (ω : ℝ → Bool) s ↦ !ω s) := rfl
        rw [hfn_eq]
        change (rademacherBoolMeasure.prod rademacherPathMeasure).map
          (Prod.map Bool.not (fun (ω : ℝ → Bool) s ↦ !ω s)) = _
        rw [← Measure.map_prod_map rademacherBoolMeasure rademacherPathMeasure
          (measurable_of_countable Bool.not) hg_meas, hflip_bool, hflip_path]
      have hflip_Z1 : ∀ p : Ω, Z 1 (flip p) = -Z 1 p := fun p ↦ by
        dsimp [Z, X, Y, flip, rademacherSignArch]
        simp only [rademacherProcess_apply]
        cases p.1 <;> by_cases h1 : p.2 1 <;> simp [h1]
      have hflip_X2 : ∀ p : Ω, X 2 (flip p) = -X 2 p := fun p ↦ by
        dsimp [X, flip, rademacherSignArch]
        cases p.1 <;> norm_num
      have hφ_p (p : Ω) : φ (Z 1 p) = P[X 2 | timeSigma Z 1] p := (congrFun hφ_eq p).symm
      have h_odd_int : ∀ x : ℝ, (P.map (Z 1)).real {x} * (φ x + φ (-x)) = 0 := fun x ↦ by
        let E : Set Ω := Z 1 ⁻¹' {x}
        have hE_sig : MeasurableSet[timeSigma Z 1] E := ⟨{x}, measurableSet_singleton x, rfl⟩
        have hE_amb : MeasurableSet E := hZ1_amb E hE_sig
        have hX2_int : Integrable (X 2) P :=
          integrable_of_bdd_arch (hX_meas 2) (C := 1) fun (p : Ω) ↦ by
            dsimp [X, rademacherSignArch]; cases p.1 <;> norm_num
        have h1 : ∫ p in E, φ (Z 1 p) ∂P = ∫ p in E, X 2 p ∂P := by
          rw [setIntegral_congr_fun hE_amb (fun p _ ↦ hφ_p p),
            setIntegral_condExp hZ1_amb hX2_int hE_sig]
        have h1_val : ∫ p in E, φ (Z 1 p) ∂P = P.real E * φ x := by
          rw [setIntegral_congr_fun (g := fun _ ↦ φ x) hE_amb (fun p hp ↦ by
                simp only [E, Set.mem_preimage, Set.mem_singleton_iff] at hp
                exact congrArg φ hp),
            setIntegral_const, smul_eq_mul]
        have hE_neg : flip ⁻¹' E = Z 1 ⁻¹' {-x} := by
          ext p; simp [E, hflip_Z1, neg_eq_iff_eq_neg]
        have h_flip_int : ∫ p in E, X 2 p ∂P = -∫ p in flip ⁻¹' E, X 2 p ∂P := by
          have hmp_flip : MeasurePreserving flip P P := ⟨flip.measurable, hflip_P⟩
          rw [← hmp_flip.setIntegral_preimage_emb flip.measurableEmbedding (X 2) E]
          simp_rw [hflip_X2, integral_neg]
        have h2_sig : MeasurableSet[timeSigma Z 1] (flip ⁻¹' E) :=
          ⟨{-x}, measurableSet_singleton (-x), hE_neg.symm⟩
        have h2_amb : MeasurableSet (flip ⁻¹' E) := hZ1_amb _ h2_sig
        have h2 : ∫ p in flip ⁻¹' E, φ (Z 1 p) ∂P = ∫ p in flip ⁻¹' E, X 2 p ∂P := by
          rw [setIntegral_congr_fun h2_amb (fun p _ ↦ hφ_p p),
            setIntegral_condExp hZ1_amb hX2_int h2_sig]
        have h2_val : ∫ p in flip ⁻¹' E, φ (Z 1 p) ∂P = P.real (flip ⁻¹' E) * φ (-x) := by
          rw [setIntegral_congr_fun (g := fun _ ↦ φ (-x)) h2_amb (fun p hp ↦ by
                rw [hE_neg] at hp
                simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
                exact congrArg φ hp),
            setIntegral_const, smul_eq_mul]
        have hmeas_eq : P.real (flip ⁻¹' E) = P.real E := by
          rw [measureReal_def, measureReal_def, ← Measure.map_apply flip.measurable hE_amb, hflip_P]
        have hmap_eq : (P.map (Z 1)).real {x} = P.real E := by
          rw [measureReal_def, measureReal_def,
            Measure.map_apply (show Measurable (Z 1) from (hX_meas 1).add (hY_meas 1))
              (measurableSet_singleton x)]
        rw [hmeas_eq] at h2_val
        have hsum : P.real E * (φ x + φ (-x)) = 0 := by linarith
        rw [hmap_eq]; exact hsum
      have h0_pos : (P.map (Z 1)).real {0} ≠ 0 := by
        have hmap0 : (P.map (Z 1)).real {0} = P.real (Z 1 ⁻¹' {0}) := by
          rw [measureReal_def, measureReal_def,
            Measure.map_apply (show Measurable (Z 1) from (hX_meas 1).add (hY_meas 1))
              (measurableSet_singleton 0)]
        rw [hmap0]
        intro h0
        have hsub : A ⊆ Z 1 ⁻¹' {0} := fun p hp ↦ by
          simp only [A, Set.mem_ofPred_eq] at hp
          dsimp [Z, X, Y, rademacherSignArch]
          simp [rademacherProcess_apply, hp.1, hp.2.2]
        have hAle : P.real A ≤ P.real (Z 1 ⁻¹' {0}) := measureReal_mono hsub
        have hAr' : P.real A = 1 / 8 := by
          have hA_prod : A = ({true} : Set Bool) ×ˢ {ω : ℝ → Bool | ω 0 = true ∧ ω 1 = false} := by
            ext ⟨b, ω⟩; exact Iff.rfl
          rw [hA_prod, measureReal_prod_prod]
          have hrad0 : rademacherBoolMeasure.real ({true} : Set Bool) = 1 / 2 := by
            rw [measureReal_def, rademacherBoolMeasure_def]; simp
          have hB_val :
              rademacherPathMeasure.real {ω : ℝ → Bool | ω 0 = true ∧ ω 1 = false} = 1 / 4 := by
            have hindep : iIndepFun (fun (s : ℝ) (ω : ℝ → Bool) ↦ ω s) rademacherPathMeasure := by
              rw [rademacherPathMeasure_def]
              exact iIndepFun_infinitePi (P := fun _ : ℝ ↦ rademacherBoolMeasure)
                (X := fun (_ : ℝ) (b : Bool) ↦ b) (fun _ ↦ measurable_id)
            have h01 :
                IndepFun (fun ω : ℝ → Bool ↦ ω 0) (fun ω : ℝ → Bool ↦ ω 1) rademacherPathMeasure :=
              hindep.indepFun zero_ne_one
            have hB_inter : {ω : ℝ → Bool | ω 0 = true ∧ ω 1 = false} =
                ((fun ω : ℝ → Bool ↦ ω 0) ⁻¹' {true}) ∩
                  ((fun ω : ℝ → Bool ↦ ω 1) ⁻¹' {false}) := rfl
            rw [hB_inter, measureReal_def,
              h01.measure_inter_preimage_eq_mul {true} {false}
                (measurableSet_singleton true) (measurableSet_singleton false)]
            have hm0 :
                rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 0) = rademacherBoolMeasure := by
              rw [rademacherPathMeasure_def]; exact Measure.infinitePi_map_eval _ 0
            have hm1 :
                rademacherPathMeasure.map (fun ω : ℝ → Bool ↦ ω 1) = rademacherBoolMeasure := by
              rw [rademacherPathMeasure_def]; exact Measure.infinitePi_map_eval _ 1
            have h_t : rademacherPathMeasure ((fun ω : ℝ → Bool ↦ ω 0) ⁻¹' {true}) = 1 / 2 := by
              rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true), hm0,
                rademacherBoolMeasure_def]; simp
            have h_f : rademacherPathMeasure ((fun ω : ℝ → Bool ↦ ω 1) ⁻¹' {false}) = 1 / 2 := by
              rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton false), hm1,
                rademacherBoolMeasure_def]; simp
            rw [h_t, h_f]; norm_num
          rw [hrad0, hB_val]; norm_num
        linarith
      have hφ0 : φ 0 = 0 := by
        have h := h_odd_int 0; simp only [neg_zero] at h
        have h2' : (P.map (Z 1)).real {0} * (2 * φ 0) = 0 := by linarith
        rcases mul_eq_zero.mp h2' with h1 | h2
        · exact absurd h1 h0_pos
        · linarith
      exact Filter.Eventually.of_forall fun p hZ1 ↦ by
        rw [congrFun hφ_eq p, Function.comp_apply, hZ1, hφ0]
    have hae_A : ∀ᵐ p ∂P, p ∈ A → P[Z 2 | timeSigma Z 1] p = 0 := by
      filter_upwards [hZ2_split, hY2_ce, hX2_ce] with p h1 h2 h3 hp
      have hZ1_0 : Z 1 p = 0 := by
        simp only [A, Set.mem_ofPred_eq] at hp
        dsimp [Z, X, Y, rademacherSignArch]
        simp [rademacherProcess_apply, hp.1, hp.2.2]
      rw [h1, Pi.add_apply, h3 hZ1_0, h2, Pi.zero_apply, add_zero]
    exact setIntegral_eq_zero_of_ae_eq_zero hae_A
  have heq_lr : ∫ p in A, P[Z 2 | tupleSigma Z t] p ∂P = ∫ p in A, P[Z 2 | timeSigma Z 1] p ∂P :=
    setIntegral_congr_ae hA_amb (hmark.mono fun _ h _ ↦ h)
  rw [heq_lr, h_rhs] at h_lhs
  norm_num at h_lhs

end Counterexamples

/-! ### 5. Section 5 Conjecture 1: Completeness of Deep NN-QM -/

section CompletenessConjecture

/-- Representation of a stochastic process `X` on `(Ω, P)` as a multi-layer deep neural network
quantum mechanics (`DeepNNQM`) driven by mutually independent symmetric Markov processes
(Section 5, Conjecture 1 `\label{conjecture}`, lines 1358–1362). -/
def IsDeepNNQMFromSymmetricMarkov {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  ∃ (d : ℕ) (net : DeepNNQM d) (Ω₀ : Type) (_ : MeasurableSpace Ω₀)
    (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀) (Y : Fin d → ℝ → Ω₀ → ℝ),
    (∀ j t, Measurable (Y j t)) ∧
    iIndepFun (fun j ω t ↦ Y j t ω) P₀ ∧
    (∀ j, IsTimeSymmetric (Y j) P₀ ∧ IsMarkovProcess (Y j) P₀) ∧
    HasSameFiniteDimLaws X P (net.process Y) (P₀.prod net.paramLaw)

/-- **Forward direction of Section 5 Conjecture 1** (lines 1361–1362, proved unconditionally):
every stochastic process that admits a deep NN-QM representation with symmetric Markov inputs is
reflection positive. -/
theorem IsDeepNNQMFromSymmetricMarkov.isReflectionPositive {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : ∀ t, Measurable (X t))
    (hRep : IsDeepNNQMFromSymmetricMarkov X P) : IsReflectionPositive X P := by
  obtain ⟨d, net, Ω₀, _, P₀, _, Y, hY, hInd, hSM, hlaw⟩ := hRep
  have hRP_Y : ∀ j, IsReflectionPositive (Y j) P₀ := fun j ↦
    (hSM j).2.isReflectionPositive_of_isTimeSymmetric (hY j) (hSM j).1
  have hRP_net := net.isReflectionPositive_of_iIndepFun hY hInd hRP_Y
  exact (hlaw.isReflectionPositive_congr hX (net.measurable_process hY)).mpr hRP_net

/-- **Conjecture 1 (`\label{conjecture}`, Section 5, lines 1358–1360)**:
*Every reflection-positive process admits a representation as a deep NN-QM whose inputs $y_t^{(i)}$
are symmetric Markov processes.* -/
def DeepNNQMCompletenessConjecture : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ), (∀ t, Measurable (X t)) → IsReflectionPositive X P →
      IsDeepNNQMFromSymmetricMarkov X P

/-- Conditional equivalence under Conjecture 1 (`\label{conjecture}`, line 1362): assuming
`DeepNNQMCompletenessConjecture`, a measurable stochastic process is reflection positive if and
only if it admits a deep NN-QM representation with symmetric Markov inputs. -/
theorem isReflectionPositive_iff_isDeepNNQMFromSymmetricMarkov_of_conjecture
    (hConj : DeepNNQMCompletenessConjecture) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} (hX : ∀ t, Measurable (X t)) :
    IsReflectionPositive X P ↔ IsDeepNNQMFromSymmetricMarkov X P :=
  ⟨fun hRP ↦ hConj Ω P X hX hRP, fun hRep ↦ hRep.isReflectionPositive hX⟩

end CompletenessConjecture

end Papers.arxiv_2504_05462
