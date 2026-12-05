module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsemo Aristide, "The algebra and the
   geometry aspect of Deep learning", arXiv:2510.18862v1, https://arxiv.org/abs/2510.18862.
   Original paper copyright (c) 2025 Tsemo Aristide, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Universal Approximation Theorem, ReLU Density, and Good Decision Boundaries

Formalizes Section 5 ("Universal Approximation Theorem and Overfitting") of
Tsemo Aristide, *The algebra and the geometry aspect of Deep learning*, `arXiv:2510.18862v1`.

## Main declarations

- **Single-hidden-layer evaluation and sigmoidal span**: `singleHiddenEval`,
  `singleHiddenEval_def`, `singleHiddenEval_apply`, `singleHiddenEval_apply_inner`,
  `singleHiddenEval_zero_layers`, `continuous_singleHiddenEval`, `sigmoidalSubmodule`,
  `sigmoidalSubmodule_def`, `mem_sigmoidalSubmodule_of_eq`,
  `singleHiddenEval_coord_mem_sigmoidalSubmodule`,
  `mem_sigmoidalSubmodule_iff_exists_singleHiddenEval`.
- **Cybenko's theorem**: `sigmoidal_bounded`, `cybenko_discriminatory`,
  `dense_sigmoidalSubmodule`, `cybenko_universal_approximation`.
- **Proof-step counterexamples**: `sigmoid_rescaled_not_tendsto_openHalfSpace`,
  `openHalfSpaces_not_isPiSystem_fin2`, `openHalfSpaces_inter_closedBall_not_isPiSystem_fin2`.
- **ReLU density and exact finite classification**: `reluSigmoidal`, `reluSigmoidal_def`,
  `reluSigmoidal_of_lt_zero`, `reluSigmoidal_of_mem_Ico`, `reluSigmoidal_of_one_le`,
  `continuous_reluSigmoidal`, `tendsto_reluSigmoidal_atBot`, `tendsto_reluSigmoidal_atTop`,
  `singleHiddenEval_reluSigmoidal_eq`, `reluNetSubspace`, `reluNetSubspace_def`,
  `mem_reluNetSubspace_iff`, `dense_reluNetSubspace`,
  `exists_reluNetwork_universal_approximation`, `exists_neuralNetwork_exact_argmax`,
  `exists_reluNetwork_exact_argmax`.
- **Good decision boundaries**: `correctlyClassified`, `classificationRate`,
  `IsGoodDecisionBoundary`, `exists_goodDecisionBoundary_of_feasible`,
  `goodDecisionBoundary_twoPoint_witness`.

## Source correspondence

`neural.tex` Section 5 (lines 1248–1501):
- Lines 1256–1349: `singleHiddenEval`, `sigmoidalSubmodule`, `cybenko_discriminatory`,
  `dense_sigmoidalSubmodule`, `cybenko_universal_approximation`.
- Lines 1353–1378: `reluSigmoidal`, `reluNetSubspace`, `dense_reluNetSubspace`,
  `exists_reluNetwork_universal_approximation`.
- Lines 1385–1408: `exists_neuralNetwork_exact_argmax`, `exists_reluNetwork_exact_argmax`.
- Lines 1494–1496: `correctlyClassified`, `classificationRate`, `IsGoodDecisionBoundary`,
  `exists_goodDecisionBoundary_of_feasible`.

## Mathematical remarks

- For a general continuous sigmoidal function `σ`, `σ(u * (aᵀx + b))` stays at `σ(0)` on the
  boundary hyperplane `aᵀx + b = 0` rather than converging to `1_H`; see
  `sigmoid_rescaled_not_tendsto_openHalfSpace`. Following Cybenko (1989), `cybenko_discriminatory`
  includes the hyperplane term `σ(θ) * ν({aᵀx + b = 0})` and separates both terms via two
  offsets `θ₁, θ₂`.
- Open half-spaces (and their intersections with `K`) do not form a `π`-system in dimension
  `n ≥ 2`; see `openHalfSpaces_not_isPiSystem_fin2` and
  `openHalfSpaces_inter_closedBall_not_isPiSystem_fin2`. We apply `π`-system uniqueness on `ℝ`
  to 1D inner-product pushforwards and conclude via `Measure.ext_of_charFun`.
- Density of ReLU networks is proved directly in `C(K, EuclideanSpace ℝ (Fin m))`
  (`dense_reluNetSubspace`), and exact finite-dataset classification uses the discrete topology
  of finite subspaces `S ⊂ ℝⁿ` directly.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2510_18862

/-! ### 1. Single-Hidden-Layer Networks and the Sigmoidal Span -/

section SingleHidden

/-- Evaluation of a single-hidden-layer neural network `x ↦ C *ᵥ σ(A *ᵥ x + b)` with input
dimension `n`, output dimension `m`, hidden width `l`, and scalar activation `σ`. -/
def singleHiddenEval {n m l : ℕ} (σ : ℝ → ℝ) (A : Matrix (Fin l) (Fin n) ℝ)
    (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (C.mulVec fun i ↦ σ ((A.mulVec x.ofLp) i + b i))

/-- Definitional equation for `singleHiddenEval`. -/
theorem singleHiddenEval_def {n m l : ℕ} (σ : ℝ → ℝ) (A : Matrix (Fin l) (Fin n) ℝ)
    (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    singleHiddenEval σ A b C x =
      WithLp.toLp 2 (C.mulVec fun i ↦ σ ((A.mulVec x.ofLp) i + b i)) := by rfl

/-- Coordinate evaluation of a single-hidden-layer neural network. -/
@[simp]
theorem singleHiddenEval_apply {n m l : ℕ} (σ : ℝ → ℝ) (A : Matrix (Fin l) (Fin n) ℝ)
    (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin m) :
    singleHiddenEval σ A b C x j =
      ∑ i : Fin l, C j i * σ ((A.mulVec x.ofLp) i + b i) := by
  rw [singleHiddenEval_def]
  simp [Matrix.mulVec, dotProduct]

private lemma matrix_mulVec_eq_inner {n l : ℕ} (A : Matrix (Fin l) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin l) :
    (A.mulVec x.ofLp) i = ⟪WithLp.toLp 2 (A i), x⟫ := by
  rw [PiLp.inner_apply, Matrix.mulVec]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

private lemma addCases_matrix_castAdd {l₁ l₂ n : ℕ} (A₁ : Matrix (Fin l₁) (Fin n) ℝ)
    (A₂ : Matrix (Fin l₂) (Fin n) ℝ) (i : Fin l₁) (k : Fin n) :
    Fin.addCases (motive := fun _ ↦ Fin n → ℝ) A₁ A₂ (Fin.castAdd l₂ i) k = A₁ i k :=
  congrFun (Fin.addCases_left i) k

private lemma addCases_matrix_natAdd {l₁ l₂ n : ℕ} (A₁ : Matrix (Fin l₁) (Fin n) ℝ)
    (A₂ : Matrix (Fin l₂) (Fin n) ℝ) (i : Fin l₂) (k : Fin n) :
    Fin.addCases (motive := fun _ ↦ Fin n → ℝ) A₁ A₂ (Fin.natAdd l₁ i) k = A₂ i k :=
  congrFun (Fin.addCases_right i) k

/-- Inner-product coordinate form of `singleHiddenEval`, expressing each neuron via `⟪·, ·⟫`. -/
theorem singleHiddenEval_apply_inner {n m l : ℕ} (σ : ℝ → ℝ) (A : Matrix (Fin l) (Fin n) ℝ)
    (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin m) :
    singleHiddenEval σ A b C x j =
      ∑ i : Fin l, C j i * σ (⟪WithLp.toLp 2 (A i), x⟫ + b i) := by
  simp_rw [singleHiddenEval_apply, matrix_mulVec_eq_inner]

/-- A single-hidden-layer network with `0` hidden units evaluates identically to `0`. -/
@[simp]
theorem singleHiddenEval_zero_layers {n m : ℕ} (σ : ℝ → ℝ) (A : Matrix (Fin 0) (Fin n) ℝ)
    (b : Fin 0 → ℝ) (C : Matrix (Fin m) (Fin 0) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    singleHiddenEval σ A b C x = 0 := by
  ext j
  simp [singleHiddenEval_apply]

/-- Continuity of `singleHiddenEval σ A b C` whenever `σ` is continuous. -/
@[fun_prop]
theorem continuous_singleHiddenEval {n m l : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ) :
    Continuous (singleHiddenEval σ A b C) := by
  have hfn : singleHiddenEval σ A b C = WithLp.toLp 2 ∘
      fun y j ↦ ∑ i : Fin l, C j i * σ (⟪WithLp.toLp 2 (A i), y⟫ + b i) := by
    ext y j
    exact singleHiddenEval_apply_inner σ A b C y j
  rw [hfn]
  fun_prop

/-- The real vector subspace of `C(K, ℝ)` spanned by ridge atoms `x ↦ σ (⟪a, x⟫ + b)`. -/
def sigmoidalSubmodule {n : ℕ} (σ : ℝ → ℝ) (_hσ : Continuous σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : Submodule ℝ C(K, ℝ) :=
  Submodule.span ℝ
    {f : C(K, ℝ) | ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ),
      ∀ x : K, f x = σ (⟪a, (x : EuclideanSpace ℝ (Fin n))⟫ + b)}

/-- Definitional equation for `sigmoidalSubmodule`. -/
theorem sigmoidalSubmodule_def {n : ℕ} (σ : ℝ → ℝ) (hσ : Continuous σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    sigmoidalSubmodule σ hσ K =
      Submodule.span ℝ
        {f : C(K, ℝ) | ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ),
          ∀ x : K, f x = σ (⟪a, (x : EuclideanSpace ℝ (Fin n))⟫ + b)} := by rfl

private def sigmoidalAtom {n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) : C(K, ℝ) :=
  ⟨fun x : K ↦ σ (⟪a, (x : EuclideanSpace ℝ (Fin n))⟫ + b),
    hσ.comp ((continuous_const.inner continuous_subtype_val).add continuous_const)⟩

private lemma sigmoidalAtom_mem {n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    sigmoidalAtom hσ K a b ∈ sigmoidalSubmodule σ hσ K := by
  rw [sigmoidalSubmodule_def]
  exact Submodule.subset_span ⟨a, b, fun _ ↦ rfl⟩

/-- Any continuous function on `K` agreeing pointwise with a ridge atom `x ↦ σ (⟪a, x⟫ + b)`
lies in `sigmoidalSubmodule σ hσ K`. -/
theorem mem_sigmoidalSubmodule_of_eq {n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    {K : Set (EuclideanSpace ℝ (Fin n))} {g : C(K, ℝ)} {a : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hg : ∀ x : K, g x = σ (⟪a, (x : EuclideanSpace ℝ (Fin n))⟫ + b)) :
    g ∈ sigmoidalSubmodule σ hσ K := by
  have hEq : g = sigmoidalAtom hσ K a b := ContinuousMap.ext hg
  rw [hEq]
  exact sigmoidalAtom_mem hσ K a b

/-- Every coordinate of `singleHiddenEval σ A b C` restricted to `K` lies in
`sigmoidalSubmodule σ hσ K`. -/
theorem singleHiddenEval_coord_mem_sigmoidalSubmodule {n m l : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ)
    (C : Matrix (Fin m) (Fin l) ℝ) (j : Fin m) :
    (⟨fun x : K ↦ singleHiddenEval σ A b C x.1 j, (continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 _).comp ((continuous_singleHiddenEval hσ A b C).comp
        continuous_subtype_val))⟩ : C(K, ℝ)) ∈ sigmoidalSubmodule σ hσ K := by
  have hsum :
      (⟨fun x : K ↦ singleHiddenEval σ A b C x.1 j, (continuous_apply j).comp
        ((PiLp.continuous_ofLp 2 _).comp ((continuous_singleHiddenEval hσ A b C).comp
          continuous_subtype_val))⟩ : C(K, ℝ)) =
        ∑ i : Fin l, C j i • sigmoidalAtom hσ K (WithLp.toLp 2 (A i)) (b i) := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, singleHiddenEval_apply_inner]
    rfl
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (sigmoidalAtom_mem hσ K _ _)

/-- Every element of `sigmoidalSubmodule σ hσ K` is represented on `K` by a scalar-output
single-hidden-layer network `singleHiddenEval σ A b C · 0`. -/
theorem mem_sigmoidalSubmodule_iff_exists_singleHiddenEval {n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    {K : Set (EuclideanSpace ℝ (Fin n))} {g : C(K, ℝ)} :
    g ∈ sigmoidalSubmodule σ hσ K ↔
      ∃ (l : ℕ) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) (C : Matrix (Fin 1) (Fin l) ℝ),
        ∀ x : K, g x = singleHiddenEval σ A b C x.1 0 := by
  constructor
  · intro hg
    rw [sigmoidalSubmodule_def] at hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro f ⟨a, b, hf⟩
      refine ⟨1, Matrix.of (fun _ j ↦ a j), fun _ ↦ b, Matrix.of (fun _ _ ↦ 1), fun x ↦ ?_⟩
      rw [hf x, singleHiddenEval_apply_inner]
      simp; rfl
    · refine ⟨0, 0, 0, 0, fun x ↦ ?_⟩
      simp
    · rintro f₁ f₂ _ _ ⟨l₁, A₁, b₁, C₁, hf₁⟩ ⟨l₂, A₂, b₂, C₂, hf₂⟩
      refine ⟨l₁ + l₂, Matrix.of (Fin.addCases A₁ A₂), Fin.addCases b₁ b₂,
        Matrix.of (fun _ ↦ Fin.addCases (C₁ 0) (C₂ 0)), fun x ↦ ?_⟩
      simp only [ContinuousMap.add_apply, hf₁ x, hf₂ x, singleHiddenEval_apply]
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.addCases_left,
          addCases_matrix_castAdd]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.addCases_right,
          addCases_matrix_natAdd]
    · rintro r f _ ⟨l, A, b, C, hf⟩
      refine ⟨l, A, b, r • C, fun x ↦ ?_⟩
      simp only [ContinuousMap.smul_apply, smul_eq_mul, hf x, singleHiddenEval_apply,
        Matrix.smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rintro ⟨l, A, b, C, hg⟩
    have hmem := singleHiddenEval_coord_mem_sigmoidalSubmodule hσ K A b C 0
    have hEq : g = ⟨fun x : K ↦ singleHiddenEval σ A b C x.1 0, (continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 _).comp ((continuous_singleHiddenEval hσ A b C).comp
          continuous_subtype_val))⟩ := ContinuousMap.ext hg
    rwa [hEq]

end SingleHidden

/-! ### 2. Cybenko's Discriminatory Lemma and Hahn–Banach Density -/

section CybenkoLemma

/-- Any continuous function `σ : ℝ → ℝ` with finite limits at `±∞` is globally bounded by a
strictly positive constant. -/
theorem sigmoidal_bounded {σ : ℝ → ℝ} (hσ : Continuous σ) (hbot : Tendsto σ atBot (𝓝 0))
    (htop : Tendsto σ atTop (𝓝 1)) : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |σ t| ≤ M := by
  have hbot_ev : ∀ᶠ t in atBot, |σ t| ≤ 1 := by
    filter_upwards [hbot (Metric.closedBall_mem_nhds 0 zero_lt_one)] with t ht
    simpa [Metric.mem_closedBall, Real.dist_eq] using ht
  have htop_ev : ∀ᶠ t in atTop, |σ t| ≤ 2 := by
    filter_upwards [htop (Metric.closedBall_mem_nhds 1 zero_lt_one)] with t ht
    simp only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq] at ht
    linarith [abs_sub_abs_le_abs_sub (σ t) 1, abs_one (α := ℝ)]
  obtain ⟨A, hA⟩ := eventually_atBot.mp hbot_ev
  obtain ⟨B, hB⟩ := eventually_atTop.mp htop_ev
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hσ.continuousOn (s := Set.Icc (min A B) (max A B)))
  refine ⟨max 2 C, lt_of_lt_of_le (by norm_num) (le_max_left 2 C), fun t ↦ ?_⟩
  rcases le_or_gt t A with htA | htA
  · exact (hA t htA).trans (by norm_num)
  · rcases le_or_gt B t with htB | htB
    · exact (hB t htB).trans (le_max_left 2 C)
    · have htIcc : t ∈ Set.Icc (min A B) (max A B) :=
        ⟨(min_le_left A B).trans htA.le, htB.le.trans (le_max_right A B)⟩
      exact (Real.norm_eq_abs (σ t) ▸ hC t htIcc).trans (le_max_right 2 C)

private lemma integral_sigmoidal_rescaled_tendsto {n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbot : Tendsto σ atBot (𝓝 0)) (htop : Tendsto σ atTop (𝓝 1))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν]
    (a : EuclideanSpace ℝ (Fin n)) (b θ : ℝ) :
    Tendsto (fun k : ℕ ↦ ∫ x, σ ((k : ℝ) * (⟪a, x⟫ + b) + θ) ∂ν) atTop
      (𝓝 (ν.real {x | 0 < ⟪a, x⟫ + b} + σ θ * ν.real {x | ⟪a, x⟫ + b = 0})) := by
  obtain ⟨M, _, hM⟩ := sigmoidal_bounded hσ hbot htop
  let H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < ⟪a, x⟫ + b}
  let Z : Set (EuclideanSpace ℝ (Fin n)) := {x | ⟪a, x⟫ + b = 0}
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ σ ((k : ℝ) * (⟪a, x⟫ + b) + θ)
  let lim : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x +
      σ θ • Z.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x
  have hcont_aff : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫ + b :=
    (continuous_const.inner continuous_id).add continuous_const
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (F k) ν := fun k ↦
    (hσ.comp ((continuous_const.mul hcont_aff).add continuous_const)).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ᵐ x ∂ν, ‖F k x‖ ≤ M := fun k ↦
    ae_of_all ν fun x ↦ by simpa [Real.norm_eq_abs] using hM _
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun k ↦ F k x) atTop (𝓝 (lim x)) := by
    refine ae_of_all ν fun x ↦ ?_
    rcases lt_trichotomy (⟪a, x⟫ + b) 0 with hlt | heq | hgt
    · have hxH : x ∉ H := by simp [H, hlt.not_gt]
      have hxZ : x ∉ Z := by simp [Z, hlt.ne]
      have harg : Tendsto (fun k : ℕ ↦ (k : ℝ) * (⟪a, x⟫ + b) + θ) atTop atBot :=
        (Tendsto.atTop_mul_const_of_neg hlt tendsto_natCast_atTop_atTop).atBot_add
          tendsto_const_nhds
      simpa [F, lim, hxH, hxZ, Function.comp_def] using hbot.comp harg
    · have hxH : x ∉ H := by simp [H, heq]
      have hxZ : x ∈ Z := by simp [Z, heq]
      simp [F, lim, heq, hxH, hxZ]
    · have hxH : x ∈ H := by simp [H, hgt]
      have hxZ : x ∉ Z := by simp [Z, hgt.ne']
      have harg : Tendsto (fun k : ℕ ↦ (k : ℝ) * (⟪a, x⟫ + b) + θ) atTop atTop :=
        (Tendsto.atTop_mul_const hgt tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
      simpa [F, lim, hxH, hxZ, Function.comp_def] using htop.comp harg
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ M) hmeas
    (integrable_const M) hbound hlim
  have hHm : MeasurableSet H := (isOpen_lt continuous_const hcont_aff).measurableSet
  have hZm : MeasurableSet Z := (isClosed_eq hcont_aff continuous_const).measurableSet
  have hintH : Integrable (H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator hHm
  have hintZ : Integrable (fun x ↦ σ θ • Z.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x) ν :=
    ((integrable_const (1 : ℝ)).indicator hZm).smul (σ θ)
  have hint_lim : ∫ x, lim x ∂ν = ν.real H + σ θ * ν.real Z := by
    rw [integral_add hintH hintZ, integral_indicator_one hHm, integral_smul,
      integral_indicator_one hZm, smul_eq_mul]
  rwa [hint_lim] at htend

private lemma measureReal_openHalfSpace_eq_of_integral_sigmoidal_eq {n : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hbot : Tendsto σ atBot (𝓝 0)) (htop : Tendsto σ atTop (𝓝 1))
    (νp νn : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure νp] [IsFiniteMeasure νn]
    (h_eq : ∀ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ),
      ∫ x, σ (⟪a, x⟫ + b) ∂νp = ∫ x, σ (⟪a, x⟫ + b) ∂νn)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    νp.real {x | 0 < ⟪a, x⟫ + b} = νn.real {x | 0 < ⟪a, x⟫ + b} ∧
      νp.real {x | ⟪a, x⟫ + b = 0} = νn.real {x | ⟪a, x⟫ + b = 0} := by
  let H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < ⟪a, x⟫ + b}
  let Z : Set (EuclideanSpace ℝ (Fin n)) := {x | ⟪a, x⟫ + b = 0}
  have hbal (θ : ℝ) : νp.real H + σ θ * νp.real Z = νn.real H + σ θ * νn.real Z := by
    have hdiff := (integral_sigmoidal_rescaled_tendsto hσ hbot htop νp a b θ).sub
      (integral_sigmoidal_rescaled_tendsto hσ hbot htop νn a b θ)
    have hzero : (fun k : ℕ ↦ (∫ x, σ ((k : ℝ) * (⟪a, x⟫ + b) + θ) ∂νp) -
        (∫ x, σ ((k : ℝ) * (⟪a, x⟫ + b) + θ) ∂νn)) = 0 := by
      funext k
      have hrw (x : EuclideanSpace ℝ (Fin n)) :
          (k : ℝ) * (⟪a, x⟫ + b) + θ = ⟪(k : ℝ) • a, x⟫ + ((k : ℝ) * b + θ) := by
        rw [real_inner_smul_left]; ring
      simp_rw [hrw]
      exact sub_eq_zero.mpr (h_eq ((k : ℝ) • a) ((k : ℝ) * b + θ))
    rw [hzero] at hdiff
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hdiff).symm
  obtain ⟨θ₁, hθ₁⟩ :=
    (hbot.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨θ₂, hθ₂⟩ :=
    (htop.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hne : σ θ₁ - σ θ₂ ≠ 0 := sub_ne_zero.mpr (hθ₁.trans hθ₂).ne
  have hZ : νp.real Z = νn.real Z := mul_left_cancel₀ hne <| by
    have hsub := congrArg₂ (· - ·) (hbal θ₁) (hbal θ₂); linarith
  exact ⟨by have h1 := hbal θ₁; rw [hZ] at h1; linarith, hZ⟩

private lemma map_inner_eq_of_openHalfSpace_eq {n : ℕ}
    (νp νn : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure νp] [IsFiniteMeasure νn]
    {a : EuclideanSpace ℝ (Fin n)}
    (hH : ∀ c : ℝ, νp.real {x | 0 < ⟪x, a⟫ + (-c)} = νn.real {x | 0 < ⟪x, a⟫ + (-c)}) :
    νp.map (fun x ↦ ⟪x, a⟫) = νn.map (fun x ↦ ⟪x, a⟫) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, a⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hfin_p : IsFiniteMeasure (νp.map (fun x ↦ ⟪x, a⟫)) := Measure.isFiniteMeasure_map _ _
  have hgen : (inferInstance : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (Set.range Set.Ioi) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi ℝ)
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Ioi)
    (fun i : ℕ ↦ Set.Ioi (-(i : ℝ))) hgen isPiSystem_Ioi ?_ (fun i ↦ ⟨-(i : ℝ), rfl⟩)
    (fun i ↦ measure_ne_top _ _) ?_
  · ext t
    simp only [Set.mem_iUnion, Set.mem_Ioi, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := exists_nat_gt (-t)
    exact ⟨i, by linarith⟩
  · rintro _ ⟨c, rfl⟩
    rw [Measure.map_apply hmeas measurableSet_Ioi, Measure.map_apply hmeas measurableSet_Ioi]
    have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, a⟫) ⁻¹' Set.Ioi c =
        {x | 0 < ⟪x, a⟫ + (-c)} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
      constructor <;> intro hx <;> linarith
    rw [hpre, ← measureReal_eq_measureReal_iff]
    exact hH c

/-- **Cybenko's discriminatory criterion**: if `K ⊂ ℝⁿ` is compact and `σ : ℝ → ℝ` is continuous
with `σ(t) → 0` as `t → -∞` and `σ(t) → 1` as `t → +∞`, then any continuous linear functional
`φ : StrongDual ℝ C(K, ℝ)` vanishing on `sigmoidalSubmodule σ hσ K` is identically zero. -/
theorem cybenko_discriminatory {n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbot : Tendsto σ atBot (𝓝 0)) (htop : Tendsto σ atTop (𝓝 1))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (φ : StrongDual ℝ C(K, ℝ))
    (hφ : ∀ g ∈ sigmoidalSubmodule σ hσ K, φ g = 0) : φ = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μ := MeasureTheory.signedRieszMarkovEquiv φ
  let μp : Measure K := μ.toSignedMeasure.toJordanDecomposition.posPart
  let μn : Measure K := μ.toSignedMeasure.toJordanDecomposition.negPart
  let νp : Measure (EuclideanSpace ℝ (Fin n)) := μp.map Subtype.val
  let νn : Measure (EuclideanSpace ℝ (Fin n)) := μn.map Subtype.val
  have hfin_p : IsFiniteMeasure νp := Measure.isFiniteMeasure_map _ _
  have hfin_n : IsFiniteMeasure νn := Measure.isFiniteMeasure_map _ _
  have hsub_meas : Measurable (Subtype.val : K → EuclideanSpace ℝ (Fin n)) :=
    continuous_subtype_val.measurable
  have h_int_eq (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
      ∫ x, σ (⟪a, x⟫ + b) ∂νp = ∫ x, σ (⟪a, x⟫ + b) ∂νn := by
    let g : C(K, ℝ) := sigmoidalAtom hσ K a b
    have hg0 : φ g = 0 := hφ g (sigmoidalAtom_mem hσ K a b)
    have hrmk := MeasureTheory.signedRieszMarkovEquiv_apply_integral φ g
    change φ g = ∫ x : K, g x ∂μp - ∫ x : K, g x ∂μn at hrmk
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ σ (⟪a, x⟫ + b)) :=
      hσ.comp ((continuous_const.inner continuous_id).add continuous_const)
    have hmp : ∫ x, σ (⟪a, x⟫ + b) ∂νp = ∫ x : K, g x ∂μp :=
      MeasureTheory.integral_map hsub_meas.aemeasurable hcont.aestronglyMeasurable
    have hmn : ∫ x, σ (⟪a, x⟫ + b) ∂νn = ∫ x : K, g x ∂μn :=
      MeasureTheory.integral_map hsub_meas.aemeasurable hcont.aestronglyMeasurable
    rw [hmp, hmn]
    linarith
  have hν_eq : νp = νn := by
    refine MeasureTheory.Measure.ext_of_charFun (funext fun a ↦ ?_)
    have hH (c : ℝ) :
        νp.real {x | 0 < ⟪x, a⟫ + (-c)} = νn.real {x | 0 < ⟪x, a⟫ + (-c)} := by
      have hcomm : {x : EuclideanSpace ℝ (Fin n) | 0 < ⟪x, a⟫ + (-c)} =
          {x | 0 < ⟪a, x⟫ + (-c)} := by
        ext x; simp only [Set.mem_ofPred_eq, real_inner_comm]
      rw [hcomm]
      exact (measureReal_openHalfSpace_eq_of_integral_sigmoidal_eq hσ hbot htop νp νn
        h_int_eq a (-c)).1
    have hmap_eq := map_inner_eq_of_openHalfSpace_eq νp νn hH
    calc MeasureTheory.charFun νp a
        = MeasureTheory.charFun (νp.map id) a := by rw [Measure.map_id]
      _ = MeasureTheory.charFun (νp.map (fun x ↦ ⟪x, a⟫)) (1 : ℝ) :=
          MeasureTheory.charFun_map_eq_charFun_map_inner_one measurable_id.aemeasurable a
      _ = MeasureTheory.charFun (νn.map (fun x ↦ ⟪x, a⟫)) (1 : ℝ) := by rw [hmap_eq]
      _ = MeasureTheory.charFun (νn.map id) a :=
          (MeasureTheory.charFun_map_eq_charFun_map_inner_one measurable_id.aemeasurable a).symm
      _ = MeasureTheory.charFun νn a := by rw [Measure.map_id]
  have hμ_eq : μp = μn :=
    (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet).map_injective hν_eq
  ext f
  rw [MeasureTheory.signedRieszMarkovEquiv_apply_integral φ f]
  change ∫ x : K, f x ∂μp - ∫ x : K, f x ∂μn = 0
  rw [hμ_eq, sub_self]

/-- **Hahn–Banach density of sigmoidal neural networks**: for any compact `K ⊂ ℝⁿ` and any
continuous sigmoidal activation `σ`, `sigmoidalSubmodule σ hσ K` is dense in `C(K, ℝ)`. -/
theorem dense_sigmoidalSubmodule {n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbot : Tendsto σ atBot (𝓝 0)) (htop : Tendsto σ atTop (𝓝 1))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    Dense (sigmoidalSubmodule σ hσ K : Set C(K, ℝ)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [dense_iff_closure_eq]
  ext f
  simp only [Set.mem_univ, iff_true]
  by_contra hf
  obtain ⟨φ, u, hS_lt, hu_lt⟩ := geometric_hahn_banach_closed_point
    (sigmoidalSubmodule σ hσ K).convex.closure isClosed_closure hf
  have hu_pos : 0 < u := by
    have h0 : (0 : C(K, ℝ)) ∈ closure (sigmoidalSubmodule σ hσ K : Set C(K, ℝ)) :=
      subset_closure (sigmoidalSubmodule σ hσ K).zero_mem
    simpa only [map_zero] using hS_lt 0 h0
  have hφ_zero : ∀ g ∈ sigmoidalSubmodule σ hσ K, φ g = 0 := by
    intro g hg
    by_contra hne
    have hmem : (u / φ g) • g ∈ closure (sigmoidalSubmodule σ hσ K : Set C(K, ℝ)) :=
      subset_closure ((sigmoidalSubmodule σ hσ K).smul_mem (u / φ g) hg)
    have hlt := hS_lt ((u / φ g) • g) hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hne] at hlt
    exact lt_irrefl u hlt
  have hφ0 : φ = 0 := cybenko_discriminatory hσ hbot htop hK φ hφ_zero
  rw [hφ0, zero_apply] at hu_lt
  linarith

end CybenkoLemma

/-! ### 3. Universal Approximation Theorem (Cybenko) -/

section UniversalApprox

private lemma cybenko_universal_approximation_scalar {n : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbot : Tendsto σ atBot (𝓝 0)) (htop : Tendsto σ atTop (𝓝 1))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : ℕ) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) (C : Matrix (Fin 1) (Fin l) ℝ),
      ∀ x ∈ K, |f x - singleHiddenEval σ A b C x 0| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let fK : C(K, ℝ) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have hf_clos : fK ∈ closure (sigmoidalSubmodule σ hσ K : Set C(K, ℝ)) :=
    (dense_sigmoidalSubmodule hσ hbot htop hK).closure_eq.symm ▸ Set.mem_univ fK
  obtain ⟨g, hg_mem, hdist⟩ := Metric.mem_closure_iff.mp hf_clos ε hε
  rw [ContinuousMap.dist_lt_iff hε] at hdist
  obtain ⟨l, A, b, C, hg_eq⟩ := (mem_sigmoidalSubmodule_iff_exists_singleHiddenEval hσ).mp hg_mem
  refine ⟨l, A, b, C, fun x hx ↦ ?_⟩
  have hx_dist := hdist ⟨x, hx⟩
  rw [Real.dist_eq, hg_eq ⟨x, hx⟩] at hx_dist
  exact hx_dist

private lemma cybenko_universal_approximation_pos {n m : ℕ} (hm : 0 < m) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hbot : Tendsto σ atBot (𝓝 0)) (htop : Tendsto σ atTop (𝓝 1))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : ℕ) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ),
      ∀ x ∈ K, ‖f x - singleHiddenEval σ A b C x‖ < ε := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδ : 0 < ε / ((m : ℝ) + 1) := div_pos hε hm_pos
  have hcoord : ∀ j : Fin m, ∃ (lj : ℕ) (Aj : Matrix (Fin lj) (Fin n) ℝ) (bj : Fin lj → ℝ)
      (Cj : Matrix (Fin 1) (Fin lj) ℝ),
      ∀ x ∈ K, |f x j - singleHiddenEval σ Aj bj Cj x 0| < ε / ((m : ℝ) + 1) := fun j ↦ by
    refine cybenko_universal_approximation_scalar hσ hbot htop hK ?_ hδ
    exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hf
  choose lj Aj bj Cj happrox using hcoord
  let l : ℕ := ∑ j : Fin m, lj j
  let A : Matrix (Fin l) (Fin n) ℝ :=
    Matrix.of fun idx k ↦ Aj (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 k
  let b : Fin l → ℝ :=
    fun idx ↦ bj (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2
  let C : Matrix (Fin m) (Fin l) ℝ :=
    Matrix.of fun j idx ↦
      if h : (finSigmaFinEquiv.symm idx).1 = j then
        Cj j 0 (Fin.cast (congrArg lj h) (finSigmaFinEquiv.symm idx).2)
      else 0
  refine ⟨l, A, b, C, fun x hx ↦ ?_⟩
  have hcomp (j : Fin m) :
      singleHiddenEval σ A b C x j = singleHiddenEval σ (Aj j) (bj j) (Cj j) x 0 := by
    rw [singleHiddenEval_apply, singleHiddenEval_apply]
    refine (Fintype.sum_equiv finSigmaFinEquiv.symm _
      (fun p : (j' : Fin m) × Fin (lj j') ↦
        (if h : p.1 = j then Cj j 0 (Fin.cast (congrArg lj h) p.2) else 0) *
          σ ((Matrix.mulVec (Aj p.1) x.ofLp) p.2 + bj p.1 p.2)) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hj']
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hne_m : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
  have hsum_sq : ∑ j : Fin m, ‖(f x - singleHiddenEval σ A b C x) j‖ ^ 2 < ε ^ 2 := by
    have hlt_j : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        ‖(f x - singleHiddenEval σ A b C x) j‖ ^ 2 < (ε / ((m : ℝ) + 1)) ^ 2 := fun j _ ↦ by
      have hsub : |(f x - singleHiddenEval σ A b C x) j| < ε / ((m : ℝ) + 1) := by
        change |f x j - singleHiddenEval σ A b C x j| < ε / ((m : ℝ) + 1)
        rw [hcomp j]
        exact happrox j x hx
      rw [Real.norm_eq_abs]
      exact pow_lt_pow_left₀ hsub (abs_nonneg _) (by norm_num)
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hlt_j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have hm_le : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    have hbd : (m : ℝ) * (ε / ((m : ℝ) + 1)) ^ 2 ≤ ε ^ 2 := by
      calc (m : ℝ) * (ε / ((m : ℝ) + 1)) ^ 2
          ≤ ((m : ℝ) + 1) ^ 2 * (ε / ((m : ℝ) + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
        _ = ε ^ 2 := by field_simp [hm_pos.ne']
    exact hsum_lt.trans_le hbd
  rw [EuclideanSpace.norm_eq]
  exact (Real.sqrt_lt' hε).mpr hsum_sq

/-- **Universal Approximation Theorem (Cybenko)**: every continuous function
`f : ℝⁿ → ℝᵐ` on a compact set `K ⊂ ℝⁿ` can be uniformly approximated on `K` within any `ε > 0`
by a single-hidden-layer neural network with any continuous sigmoidal activation `σ`. -/
theorem cybenko_universal_approximation {n m : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hbot : Tendsto σ atBot (𝓝 0)) (htop : Tendsto σ atTop (𝓝 1))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : ℕ) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ),
      (∀ x ∈ K, ‖f x - singleHiddenEval σ A b C x‖ < ε) ∧
        sSup ((fun x ↦ ‖f x - singleHiddenEval σ A b C x‖) '' K) < ε := by
  have hmain : ∃ (l : ℕ) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ)
      (C : Matrix (Fin m) (Fin l) ℝ), ∀ x ∈ K, ‖f x - singleHiddenEval σ A b C x‖ < ε := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨0, 0, 0, 0, fun x _ ↦ ?_⟩
      have h0 : f x - singleHiddenEval σ (0 : Matrix (Fin 0) (Fin n) ℝ) 0 0 x = 0 :=
        Subsingleton.elim _ _
      rw [h0, norm_zero]
      exact hε
    · exact cybenko_universal_approximation_pos hm hσ hbot htop hK hf hε
  obtain ⟨l, A, b, C, hpt⟩ := hmain
  refine ⟨l, A, b, C, hpt, ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simpa [Real.sSup_empty] using hε
  · have hcont : ContinuousOn (fun x ↦ ‖f x - singleHiddenEval σ A b C x‖) K :=
      (hf.sub (continuous_singleHiddenEval hσ A b C).continuousOn).norm
    exact (hK.sSup_lt_iff_of_continuous hKne hcont ε).mpr hpt

end UniversalApprox

/-! ### 4. Proof-Step Counterexamples (Boundary Hyperplane & Half-Spaces) -/

section ErrataCounterexamples

/-- On the boundary hyperplane `⟪a, x⟫ + b = 0`, `Real.sigmoid (u * (⟪a, x⟫ + b))` stays
constant at `1 / 2` and therefore fails to converge to `1_H x = 0` as `u → +∞`. -/
theorem sigmoid_rescaled_not_tendsto_openHalfSpace :
    let a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let b : ℝ := 0
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let H : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 < ⟪a, y⟫ + b}
    (∀ u : ℝ, Real.sigmoid (u * (⟪a, x⟫ + b)) = 1 / 2) ∧
      ¬ Tendsto (fun u : ℝ ↦ Real.sigmoid (u * (⟪a, x⟫ + b))) atTop (𝓝 (H.indicator 1 x)) := by
  dsimp only
  have hconst : ∀ u : ℝ,
      Real.sigmoid (u * (⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin 1))⟫ + 0)) = 1 / 2 := fun u ↦ by
    simp
  refine ⟨hconst, fun htend ↦ ?_⟩
  have hnot : (0 : EuclideanSpace ℝ (Fin 1)) ∉
      {y : EuclideanSpace ℝ (Fin 1) |
        0 < ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), y⟫ + 0} := by simp
  rw [Set.indicator_of_notMem hnot 1] at htend
  have hlim := tendsto_nhds_unique (htend.congr fun u ↦ hconst u) tendsto_const_nhds
  norm_num at hlim

private lemma halfSpace_not_quadrant_fin2 (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ)
    (h0 : 0 < ⟪a, WithLp.toLp 2 ![1 / 2, 1 / 2]⟫ + b)
    (h1 : ¬ (0 < ⟪a, WithLp.toLp 2 ![1, 0]⟫ + b))
    (h2 : ¬ (0 < ⟪a, WithLp.toLp 2 ![0, 1]⟫ + b)) : False := by
  have h0c : 0 < a 0 * (1 / 2) + a 1 * (1 / 2) + b := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using h0
  have h1c : a 0 + b ≤ 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two] at h1; linarith
  have h2c : a 1 + b ≤ 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two] at h2; linarith
  linarith

/-- The family of open half-spaces in `ℝ²` is not a `π`-system. -/
theorem openHalfSpaces_not_isPiSystem_fin2 :
    ¬ IsPiSystem
      {H : Set (EuclideanSpace ℝ (Fin 2)) |
        ∃ (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ), H = {x | 0 < ⟪a, x⟫ + b}} := by
  intro hpi
  let H₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < ⟪EuclideanSpace.single 0 1, x⟫ + 0}
  let H₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < ⟪EuclideanSpace.single 1 1, x⟫ + 0}
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp₀ : p₀ ∈ H₁ ∩ H₂ := by simp [H₁, H₂, p₀, EuclideanSpace.inner_single_left]
  have hp₁ : p₁ ∉ H₁ ∩ H₂ := by simp [H₁, H₂, p₁, EuclideanSpace.inner_single_left]
  have hp₂ : p₂ ∉ H₁ ∩ H₂ := by simp [H₁, H₂, p₂, EuclideanSpace.inner_single_left]
  obtain ⟨a, b, hab⟩ := hpi H₁ ⟨_, 0, rfl⟩ H₂ ⟨_, 0, rfl⟩ ⟨p₀, hp₀⟩
  rw [hab] at hp₀ hp₁ hp₂
  exact halfSpace_not_quadrant_fin2 a b hp₀ hp₁ hp₂

/-- Even after intersecting with `Metric.closedBall 0 2` in `ℝ²`, the family
`{H ∩ K | H open half-space}` is not a `π`-system. -/
theorem openHalfSpaces_inter_closedBall_not_isPiSystem_fin2 :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    ¬ IsPiSystem
      {S : Set (EuclideanSpace ℝ (Fin 2)) |
        ∃ (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ), S = {x | 0 < ⟪a, x⟫ + b} ∩ K} := by
  dsimp only
  intro hpi
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < ⟪EuclideanSpace.single 0 1, x⟫ + 0} ∩ K
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < ⟪EuclideanSpace.single 1 1, x⟫ + 0} ∩ K
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hball (v : EuclideanSpace ℝ (Fin 2)) (hv : ∑ i : Fin 2, ‖v i‖ ^ 2 ≤ 2 ^ 2) : v ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hv⟩
  have hp₀K : p₀ ∈ K := hball p₀ (by simp [p₀, Fin.sum_univ_two]; norm_num)
  have hp₁K : p₁ ∈ K := hball p₁ (by simp [p₁, Fin.sum_univ_two])
  have hp₂K : p₂ ∈ K := hball p₂ (by simp [p₂, Fin.sum_univ_two])
  have hp₀ : p₀ ∈ S₁ ∩ S₂ := by
    refine ⟨⟨?_, hp₀K⟩, ⟨?_, hp₀K⟩⟩ <;> simp [p₀, EuclideanSpace.inner_single_left]
  have hp₁ : p₁ ∉ S₁ ∩ S₂ := fun ⟨_, h⟩ ↦ by
    simp [S₂, p₁, EuclideanSpace.inner_single_left] at h
  have hp₂ : p₂ ∉ S₁ ∩ S₂ := fun ⟨h, _⟩ ↦ by
    simp [S₁, p₂, EuclideanSpace.inner_single_left] at h
  obtain ⟨a, b, hab⟩ := hpi S₁ ⟨_, 0, rfl⟩ S₂ ⟨_, 0, rfl⟩ ⟨p₀, hp₀⟩
  rw [hab] at hp₀ hp₁ hp₂
  exact halfSpace_not_quadrant_fin2 a b hp₀.1 (fun h ↦ hp₁ ⟨h, hp₁K⟩) (fun h ↦ hp₂ ⟨h, hp₂K⟩)

end ErrataCounterexamples

/-! ### 5. ReLU Universal Approximation -/

section ReluApprox

/-- The ramp sigmoidal activation `reluSigmoidal z = Real.relu z - Real.relu (z - 1)`. -/
def reluSigmoidal (z : ℝ) : ℝ :=
  Real.relu z - Real.relu (z - 1)

/-- Definitional equation for `reluSigmoidal`. -/
theorem reluSigmoidal_def (z : ℝ) :
    reluSigmoidal z = Real.relu z - Real.relu (z - 1) := by rfl

/-- On `(-∞, 0)`, `reluSigmoidal z = 0`. -/
theorem reluSigmoidal_of_lt_zero {z : ℝ} (hz : z < 0) : reluSigmoidal z = 0 := by
  rw [reluSigmoidal_def, Real.relu_of_nonpos hz.le, Real.relu_of_nonpos (by linarith), sub_zero]

/-- On `[0, 1)`, `reluSigmoidal z = z`. -/
theorem reluSigmoidal_of_mem_Ico {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    reluSigmoidal z = z := by
  rw [reluSigmoidal_def, Real.relu_of_nonneg hz0, Real.relu_of_nonpos (by linarith), sub_zero]

/-- On `[1, ∞)`, `reluSigmoidal z = 1`. -/
theorem reluSigmoidal_of_one_le {z : ℝ} (hz : 1 ≤ z) : reluSigmoidal z = 1 := by
  rw [reluSigmoidal_def, Real.relu_of_nonneg (by linarith), Real.relu_of_nonneg (by linarith)]
  ring

/-- `reluSigmoidal` is continuous everywhere on `ℝ`. -/
@[fun_prop]
theorem continuous_reluSigmoidal : Continuous reluSigmoidal := by
  have hfn : reluSigmoidal = fun z ↦ Real.relu z - Real.relu (z - 1) := funext reluSigmoidal_def
  rw [hfn]
  exact Real.continuous_relu.sub (Real.continuous_relu.comp (continuous_id.sub continuous_const))

/-- Asymptotic limit `reluSigmoidal z → 0` as `z → -∞`. -/
theorem tendsto_reluSigmoidal_atBot : Tendsto reluSigmoidal atBot (𝓝 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
    exact (reluSigmoidal_of_lt_zero hz).symm

/-- Asymptotic limit `reluSigmoidal z → 1` as `z → +∞`. -/
theorem tendsto_reluSigmoidal_atTop : Tendsto reluSigmoidal atTop (𝓝 1) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    exact (reluSigmoidal_of_one_le hz).symm

/-- Any width-`l` single-hidden-layer `reluSigmoidal` network equals a width-`(l + l)` ReLU
network. -/
theorem singleHiddenEval_reluSigmoidal_eq {n m l : ℕ} (A : Matrix (Fin l) (Fin n) ℝ)
    (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ) :
    ∃ (A' : Matrix (Fin (l + l)) (Fin n) ℝ) (b' : Fin (l + l) → ℝ)
      (C' : Matrix (Fin m) (Fin (l + l)) ℝ),
      ∀ x, singleHiddenEval reluSigmoidal A b C x = singleHiddenEval Real.relu A' b' C' x := by
  refine ⟨Matrix.of (Fin.addCases A A), Fin.addCases b (fun i ↦ b i - 1),
    Matrix.of (fun j ↦ Fin.addCases (C j) (-C j)), fun x ↦ ?_⟩
  ext j
  rw [singleHiddenEval_apply, singleHiddenEval_apply, Fin.sum_univ_add]
  have h1 : ∑ i : Fin l, Matrix.of (fun j ↦ Fin.addCases (C j) (-C j)) j (Fin.castAdd l i) *
      Real.relu ((Matrix.of (Fin.addCases A A)).mulVec x.ofLp (Fin.castAdd l i) +
        Fin.addCases b (fun i ↦ b i - 1) (Fin.castAdd l i)) =
      ∑ i : Fin l, C j i * Real.relu ((A.mulVec x.ofLp) i + b i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.addCases_left,
        addCases_matrix_castAdd]
  have h2 : ∑ i : Fin l, Matrix.of (fun j ↦ Fin.addCases (C j) (-C j)) j (Fin.natAdd l i) *
      Real.relu ((Matrix.of (Fin.addCases A A)).mulVec x.ofLp (Fin.natAdd l i) +
        Fin.addCases b (fun i ↦ b i - 1) (Fin.natAdd l i)) =
      ∑ i : Fin l, -C j i * Real.relu ((A.mulVec x.ofLp) i + b i - 1) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.addCases_right,
        addCases_matrix_natAdd, Pi.neg_apply, add_sub_assoc]
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [reluSigmoidal_def]; ring

/-- The vector subspace of `C(K, EuclideanSpace ℝ (Fin m))` generated by single-hidden-layer
ReLU neural networks restricted to `K`. -/
def reluNetSubspace {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Submodule ℝ C(K, EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℝ
    {f : C(K, EuclideanSpace ℝ (Fin m)) |
      ∃ (l : ℕ) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ),
        ∀ x : K, f x = singleHiddenEval Real.relu A b C x.1}

/-- Definitional equation for `reluNetSubspace`. -/
theorem reluNetSubspace_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    reluNetSubspace K m =
      Submodule.span ℝ
        {f : C(K, EuclideanSpace ℝ (Fin m)) |
          ∃ (l : ℕ) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ)
            (C : Matrix (Fin m) (Fin l) ℝ),
            ∀ x : K, f x = singleHiddenEval Real.relu A b C x.1} := by rfl

/-- Membership characterization for `reluNetSubspace`. -/
theorem mem_reluNetSubspace_iff {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {g : C(K, EuclideanSpace ℝ (Fin m))} :
    g ∈ reluNetSubspace K m ↔
      ∃ (l : ℕ) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ),
        ∀ x : K, g x = singleHiddenEval Real.relu A b C x.1 := by
  constructor
  · intro hg
    rw [reluNetSubspace_def] at hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro f ⟨l, A, b, C, hf⟩; exact ⟨l, A, b, C, hf⟩
    · refine ⟨0, 0, 0, 0, fun x ↦ ?_⟩; simp
    · rintro f₁ f₂ _ _ ⟨l₁, A₁, b₁, C₁, hf₁⟩ ⟨l₂, A₂, b₂, C₂, hf₂⟩
      refine ⟨l₁ + l₂, Matrix.of (Fin.addCases A₁ A₂), Fin.addCases b₁ b₂,
        Matrix.of (fun j ↦ Fin.addCases (C₁ j) (C₂ j)), fun x ↦ ?_⟩
      ext j
      simp only [ContinuousMap.add_apply, PiLp.add_apply, hf₁ x, hf₂ x, singleHiddenEval_apply]
      rw [Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.addCases_left,
            addCases_matrix_castAdd]
      · exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.addCases_right,
            addCases_matrix_natAdd]
    · rintro r f _ ⟨l, A, b, C, hf⟩
      refine ⟨l, A, b, r • C, fun x ↦ ?_⟩
      ext j
      simp only [ContinuousMap.smul_apply, PiLp.smul_apply, smul_eq_mul, hf x,
        singleHiddenEval_apply, Matrix.smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rintro ⟨l, A, b, C, hg⟩
    rw [reluNetSubspace_def]
    exact Submodule.subset_span ⟨l, A, b, C, hg⟩

/-- Every single-hidden-layer `reluSigmoidal` network restricted to `K` lies in
`reluNetSubspace K m`. -/
theorem singleHiddenEval_reluSigmoidal_mem_reluNetSubspace {n m l : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ)
    (C : Matrix (Fin m) (Fin l) ℝ) :
    (⟨fun x : K ↦ singleHiddenEval reluSigmoidal A b C x.1,
      (continuous_singleHiddenEval continuous_reluSigmoidal A b C).comp continuous_subtype_val⟩ :
        C(K, EuclideanSpace ℝ (Fin m))) ∈ reluNetSubspace K m := by
  obtain ⟨A', b', C', hEq⟩ := singleHiddenEval_reluSigmoidal_eq A b C
  exact mem_reluNetSubspace_iff.mpr ⟨l + l, A', b', C', fun x ↦ hEq x.1⟩

/-- **ReLU Universal Approximation (subspace density)**: for every compact `K ⊂ ℝⁿ` and `m : ℕ`,
`reluNetSubspace K m` is dense in `C(K, EuclideanSpace ℝ (Fin m))`. -/
theorem dense_reluNetSubspace {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (m : ℕ) : Dense (reluNetSubspace K m : Set C(K, EuclideanSpace ℝ (Fin m))) := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [dense_iff_closure_eq]
  ext f
  simp only [Set.mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ if hx : x ∈ K then f ⟨x, hx⟩ else 0
  have hF_cont : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict : K.domRestrict F = f := by ext x j; simp [F]
    rw [hrestrict]
    exact f.continuous
  obtain ⟨l, A, b, C, happrox, _⟩ := cybenko_universal_approximation continuous_reluSigmoidal
    tendsto_reluSigmoidal_atBot tendsto_reluSigmoidal_atTop hK hF_cont hε
  let g : C(K, EuclideanSpace ℝ (Fin m)) :=
    ⟨fun x : K ↦ singleHiddenEval reluSigmoidal A b C x.1,
      (continuous_singleHiddenEval continuous_reluSigmoidal A b C).comp continuous_subtype_val⟩
  refine ⟨g, singleHiddenEval_reluSigmoidal_mem_reluNetSubspace K A b C, ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro x
  have hpt := happrox x.1 x.2
  have hFx : F x.1 = f x := by simp [F, x.2]
  rwa [hFx, ← dist_eq_norm] at hpt

/-- **ReLU Universal Approximation (explicit form)**: every continuous `f : ℝⁿ → ℝᵐ` on a
compact `K ⊂ ℝⁿ` is uniformly approximated on `K` within `ε > 0` by a single-hidden-layer
ReLU network. -/
theorem exists_reluNetwork_universal_approximation {n m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : ℕ) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ),
      (∀ x ∈ K, ‖f x - singleHiddenEval Real.relu A b C x‖ < ε) ∧
        sSup ((fun x ↦ ‖f x - singleHiddenEval Real.relu A b C x‖) '' K) < ε := by
  obtain ⟨l, A, b, C, hpt, hsup⟩ := cybenko_universal_approximation continuous_reluSigmoidal
    tendsto_reluSigmoidal_atBot tendsto_reluSigmoidal_atTop hK hf hε
  obtain ⟨A', b', C', hEq⟩ := singleHiddenEval_reluSigmoidal_eq A b C
  refine ⟨l + l, A', b', C', fun x hx ↦ by rw [← hEq x]; exact hpt x hx, ?_⟩
  simpa [hEq] using hsup

end ReluApprox

/-! ### 6. Exact Classification of Finite Datasets -/

section ExactClassification

/-- **Exact finite-dataset classification via single-hidden-layer networks**: for any finite
`S ⊂ ℝⁿ`, `m > 0`, `f : ℝⁿ → Fin m`, and continuous sigmoidal `σ`, there is a single-hidden-layer
network whose unique strict argmax on `x ∈ S` is `f x`. -/
theorem exists_neuralNetwork_exact_argmax {n m : ℕ} (hm : 0 < m)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → Fin m)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hbot : Tendsto σ atBot (𝓝 0))
    (htop : Tendsto σ atTop (𝓝 1)) :
    ∃ (l : ℕ) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ),
      ∀ x ∈ S, ∀ j : Fin m, j ≠ f x →
        singleHiddenEval σ A b C x j < singleHiddenEval σ A b C x (f x) := by
  classical
  let Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ EuclideanSpace.single (f x) (1 : ℝ)
  have hY_cont : ContinuousOn Y (S : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_of_discreteTopology
  obtain ⟨l, A, b, C, happrox⟩ := cybenko_universal_approximation_pos hm hσ hbot htop
    S.finite_toSet.isCompact hY_cont (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨l, A, b, C, fun x hx j hj ↦ ?_⟩
  have hnorm := happrox x hx
  have hcoord (k : Fin m) : |Y x k - singleHiddenEval σ A b C x k| < 1 / 2 := by
    have hc := PiLp.norm_apply_le (Y x - singleHiddenEval σ A b C x) k
    rw [Real.norm_eq_abs] at hc
    exact hc.trans_lt hnorm
  have hj_bound := hcoord j
  have hfx_bound := hcoord (f x)
  have hYj : Y x j = 0 := by simp [Y, hj]
  have hYfx : Y x (f x) = 1 := by simp [Y]
  rw [hYj, zero_sub, abs_neg] at hj_bound
  rw [hYfx] at hfx_bound
  have h1 : singleHiddenEval σ A b C x j < 1 / 2 := (abs_lt.mp hj_bound).2
  have h2 : 1 / 2 < singleHiddenEval σ A b C x (f x) := by linarith [(abs_lt.mp hfx_bound).2]
  exact h1.trans h2

/-- **Exact finite-dataset classification via ReLU networks**: any finite `m`-class dataset
`S ⊂ ℝⁿ` (`0 < m`) admits a single-hidden-layer ReLU network whose strict argmax on `x ∈ S`
recovers `f x`. -/
theorem exists_reluNetwork_exact_argmax {n m : ℕ} (hm : 0 < m)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → Fin m) :
    ∃ (l : ℕ) (A : Matrix (Fin l) (Fin n) ℝ) (b : Fin l → ℝ) (C : Matrix (Fin m) (Fin l) ℝ),
      ∀ x ∈ S, ∀ j : Fin m, j ≠ f x →
        singleHiddenEval Real.relu A b C x j < singleHiddenEval Real.relu A b C x (f x) := by
  obtain ⟨l, A, b, C, hmax⟩ := exists_neuralNetwork_exact_argmax hm S f continuous_reluSigmoidal
    tendsto_reluSigmoidal_atBot tendsto_reluSigmoidal_atTop
  obtain ⟨A', b', C', hEq⟩ := singleHiddenEval_reluSigmoidal_eq A b C
  refine ⟨l + l, A', b', C', fun x hx j hj ↦ ?_⟩
  rw [← hEq x]
  exact hmax x hx j hj

end ExactClassification

/-! ### 7. Good Decision Boundaries of Order `r` and Non-Vacuity Witness -/

section DecisionBoundary

/-- Subset of points `x ∈ S` whose sign of `p.eval x` agrees with the binary label `f x`. -/
def correctlyClassified {n : ℕ} (S : Finset (Fin n → ℝ)) (f : (Fin n → ℝ) → Bool)
    (p : MvPolynomial (Fin n) ℝ) : Finset (Fin n → ℝ) :=
  @Finset.filter _ (fun x ↦ (f x = true ∧ 0 < p.eval x) ∨ (f x = false ∧ p.eval x < 0))
    (fun _ ↦ Classical.propDecidable _) S

/-- Definitional equation for `correctlyClassified`. -/
theorem correctlyClassified_def {n : ℕ} (S : Finset (Fin n → ℝ)) (f : (Fin n → ℝ) → Bool)
    (p : MvPolynomial (Fin n) ℝ) :
    correctlyClassified S f p =
      @Finset.filter _ (fun x ↦ (f x = true ∧ 0 < p.eval x) ∨ (f x = false ∧ p.eval x < 0))
        (fun _ ↦ Classical.propDecidable _) S := by rfl

/-- Membership characterization for `correctlyClassified`. -/
@[simp]
theorem mem_correctlyClassified_iff {n : ℕ} (S : Finset (Fin n → ℝ))
    (f : (Fin n → ℝ) → Bool) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ correctlyClassified S f p ↔
      x ∈ S ∧ ((f x = true ∧ 0 < p.eval x) ∨ (f x = false ∧ p.eval x < 0)) := by
  rw [correctlyClassified_def]
  exact @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) S x

/-- Fraction of points in `S` correctly classified by `p` (totalized to `0` when `S = ∅`). -/
def classificationRate {n : ℕ} (S : Finset (Fin n → ℝ)) (f : (Fin n → ℝ) → Bool)
    (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  ((correctlyClassified S f p).card : ℝ) / (S.card : ℝ)

/-- Definitional equation for `classificationRate`. -/
theorem classificationRate_def {n : ℕ} (S : Finset (Fin n → ℝ)) (f : (Fin n → ℝ) → Bool)
    (p : MvPolynomial (Fin n) ℝ) :
    classificationRate S f p = ((correctlyClassified S f p).card : ℝ) / (S.card : ℝ) := by rfl

/-- The classification rate on an empty dataset is `0`. -/
@[simp]
theorem classificationRate_empty {n : ℕ} (f : (Fin n → ℝ) → Bool)
    (p : MvPolynomial (Fin n) ℝ) : classificationRate (∅ : Finset (Fin n → ℝ)) f p = 0 := by
  rw [classificationRate_def, Finset.card_empty, Nat.cast_zero, div_zero]

/-- The classification rate is always nonnegative. -/
theorem classificationRate_nonneg {n : ℕ} (S : Finset (Fin n → ℝ)) (f : (Fin n → ℝ) → Bool)
    (p : MvPolynomial (Fin n) ℝ) : 0 ≤ classificationRate S f p := by
  rw [classificationRate_def]; positivity

/-- The classification rate is always at most `1`. -/
theorem classificationRate_le_one {n : ℕ} (S : Finset (Fin n → ℝ)) (f : (Fin n → ℝ) → Bool)
    (p : MvPolynomial (Fin n) ℝ) : classificationRate S f p ≤ 1 := by
  rw [classificationRate_def]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · simp [h0]
  · have hsub : (correctlyClassified S f p).card ≤ S.card := by
      rw [correctlyClassified_def]
      exact @Finset.card_filter_le _ S _ (fun _ ↦ Classical.propDecidable _)
    exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr hsub)

/-- A nonzero multivariate polynomial `p : MvPolynomial (Fin n) ℝ` is a *good decision boundary
of order `r`* for `(S, f)` if it achieves classification rate at least `r` and minimizes
`p.totalDegree` among all nonzero polynomials achieving rate at least `r`. -/
def IsGoodDecisionBoundary {n : ℕ} (S : Finset (Fin n → ℝ)) (f : (Fin n → ℝ) → Bool) (r : ℝ)
    (p : MvPolynomial (Fin n) ℝ) : Prop :=
  p ≠ 0 ∧ r ≤ classificationRate S f p ∧
    ∀ q : MvPolynomial (Fin n) ℝ, q ≠ 0 → r ≤ classificationRate S f q →
      p.totalDegree ≤ q.totalDegree

/-- Definitional equation for `IsGoodDecisionBoundary`. -/
theorem isGoodDecisionBoundary_def {n : ℕ} (S : Finset (Fin n → ℝ))
    (f : (Fin n → ℝ) → Bool) (r : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    IsGoodDecisionBoundary S f r p =
      (p ≠ 0 ∧ r ≤ classificationRate S f p ∧
        ∀ q : MvPolynomial (Fin n) ℝ, q ≠ 0 → r ≤ classificationRate S f q →
          p.totalDegree ≤ q.totalDegree) := by rfl

/-- Characterization of `IsGoodDecisionBoundary`. -/
@[simp]
theorem isGoodDecisionBoundary_iff {n : ℕ} (S : Finset (Fin n → ℝ))
    (f : (Fin n → ℝ) → Bool) (r : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    IsGoodDecisionBoundary S f r p ↔
      p ≠ 0 ∧ r ≤ classificationRate S f p ∧
        ∀ q : MvPolynomial (Fin n) ℝ, q ≠ 0 → r ≤ classificationRate S f q →
          p.totalDegree ≤ q.totalDegree := by rw [isGoodDecisionBoundary_def]

/-- Whenever a nonzero polynomial achieves classification rate `r` on `(S, f)`, there exists a
good decision boundary of order `r` minimizing `totalDegree`. -/
theorem exists_goodDecisionBoundary_of_feasible {n : ℕ} (S : Finset (Fin n → ℝ))
    (f : (Fin n → ℝ) → Bool) (r : ℝ)
    (hfeas : ∃ q : MvPolynomial (Fin n) ℝ, q ≠ 0 ∧ r ≤ classificationRate S f q) :
    ∃ p : MvPolynomial (Fin n) ℝ, IsGoodDecisionBoundary S f r p := by
  classical
  let P : ℕ → Prop := fun d ↦
    ∃ q : MvPolynomial (Fin n) ℝ, q ≠ 0 ∧ r ≤ classificationRate S f q ∧ q.totalDegree = d
  have hP : ∃ d : ℕ, P d := by
    obtain ⟨q, hq0, hqr⟩ := hfeas; exact ⟨q.totalDegree, q, hq0, hqr, rfl⟩
  obtain ⟨p, hp0, hpr, hpdeg⟩ := Nat.find_spec hP
  exact ⟨p, hp0, hpr, fun q hq0 hqr ↦ hpdeg ▸ Nat.find_min' hP ⟨q, hq0, hqr, rfl⟩⟩

private lemma pair_rate_lt_one_of_miss {xKeep xMiss : Fin 2 → ℝ} {f : (Fin 2 → ℝ) → Bool}
    {q : MvPolynomial (Fin 2) ℝ} (hmiss : xMiss ∉ correctlyClassified {xKeep, xMiss} f q) :
    ((correctlyClassified {xKeep, xMiss} f q).card : ℝ) ≤ 1 := by
  have hsub : correctlyClassified {xKeep, xMiss} f q ⊆ {xKeep} := fun x hx ↦ by
    have hx' := (mem_correctlyClassified_iff _ _ _ _).mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
    rcases hx'.1 with rfl | rfl
    · rfl
    · exact False.elim (hmiss hx)
  exact_mod_cast (Finset.card_le_card hsub).trans (by simp)

/-- **Intended-domain non-vacuity and sharpness witness**: on `{![1, 0], ![-1, 0]} ⊂ ℝ²` with
labels `![1, 0] ↦ true` and `![-1, 0] ↦ false`, `MvPolynomial.X 0` is a good decision boundary
of order `1`, whereas degree-`0` constant polynomials fail to achieve rate `1`. -/
theorem goodDecisionBoundary_twoPoint_witness :
    let xPos : Fin 2 → ℝ := ![1, 0]
    let xNeg : Fin 2 → ℝ := ![-1, 0]
    let S : Finset (Fin 2 → ℝ) := {xPos, xNeg}
    let f : (Fin 2 → ℝ) → Bool := fun x ↦ decide (0 < x 0)
    IsGoodDecisionBoundary S f 1 (MvPolynomial.X 0) ∧
      ¬ IsGoodDecisionBoundary S f 1 (MvPolynomial.C 1) := by
  dsimp only
  let xPos : Fin 2 → ℝ := ![1, 0]
  let xNeg : Fin 2 → ℝ := ![-1, 0]
  let S : Finset (Fin 2 → ℝ) := {xPos, xNeg}
  let f : (Fin 2 → ℝ) → Bool := fun x ↦ decide (0 < x 0)
  have hne : xPos ≠ xNeg := fun h ↦ by
    have h0 := congrFun h 0; simp only [xPos, xNeg, Matrix.cons_val_zero] at h0; norm_num at h0
  have hScard : S.card = 2 := Finset.card_pair hne
  have hf_pos : f xPos = true := by simp [f, xPos]
  have hf_neg : f xNeg = false := by simp [f, xNeg]
  have hX_rate : classificationRate S f (MvPolynomial.X 0) = 1 := by
    have hcorr : correctlyClassified S f (MvPolynomial.X 0) = S := by
      ext x
      rw [mem_correctlyClassified_iff]
      refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · left; exact ⟨hf_pos, by simp [xPos]⟩
      · right; exact ⟨hf_neg, by simp [xNeg]⟩
    rw [classificationRate_def, hcorr, hScard]; norm_num
  have hC_miss : xNeg ∉ correctlyClassified S f (MvPolynomial.C 1) := by
    intro h; rw [mem_correctlyClassified_iff] at h
    rcases h.2 with ⟨ht, _⟩ | ⟨_, hlt⟩
    · simp [hf_neg] at ht
    · simp only [MvPolynomial.eval_C] at hlt; norm_num at hlt
  refine ⟨⟨MvPolynomial.X_ne_zero 0, hX_rate.ge, fun q _ hqr ↦ ?_⟩, fun hgood ↦ ?_⟩
  · rw [MvPolynomial.totalDegree_X]
    by_contra hlt
    have hdeg0 : q.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    set c : ℝ := q.coeff 0
    have hc_eval (x : Fin 2 → ℝ) : q.eval x = c := by rw [hdeg0, MvPolynomial.eval_C]
    rcases le_or_gt c 0 with hc | hc
    · have hnot : xPos ∉ correctlyClassified S f q := fun h ↦ by
        rw [mem_correctlyClassified_iff] at h
        rcases h.2 with ⟨_, hpos⟩ | ⟨hf0, _⟩
        · rw [hc_eval] at hpos; linarith
        · simp [hf_pos] at hf0
      have hsub : correctlyClassified S f q ⊆ {xNeg} := fun x hx ↦ by
        have hx' := (mem_correctlyClassified_iff _ _ _ _).mp hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases hx'.1 with rfl | rfl
        · exact False.elim (hnot hx)
        · rfl
      have hle1 : ((correctlyClassified S f q).card : ℝ) ≤ 1 :=
        by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      rw [classificationRate_def, hScard] at hqr; linarith
    · have hnot : xNeg ∉ correctlyClassified S f q := fun h ↦ by
        rw [mem_correctlyClassified_iff] at h
        rcases h.2 with ⟨ht, _⟩ | ⟨_, hneg⟩
        · simp [hf_neg] at ht
        · rw [hc_eval] at hneg; linarith
      have hle1 := pair_rate_lt_one_of_miss hnot
      rw [classificationRate_def, hScard] at hqr; linarith
  · have hle1 := pair_rate_lt_one_of_miss hC_miss
    have hrate := hgood.2.1
    rw [classificationRate_def, hScard] at hrate; linarith

end DecisionBoundary

end Papers.arxiv_2510_18862

end
