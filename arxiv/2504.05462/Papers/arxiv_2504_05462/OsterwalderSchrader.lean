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

public import Papers.arxiv_2504_05462.Defs

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Osterwalder–Schrader Axioms `(E0)`–`(E4)` for One-Dimensional Quantum Models

Formalization of Section 3.1 of Christian Ferko and James Halverson,
*"Quantum Mechanics and Neural Networks"* (`arXiv:2504.05462v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Temperedness `(E0)`**: `IsTemperedSchwinger` (polynomial growth of Schwinger functions away
  from coincident points) and automatic satisfaction for bounded processes.
- **Euclidean Invariance `(E1)`**: `IsStationary` (eq. 3.2), `IsTimeSymmetric` (eq. 3.3),
  `IsEuclideanInvariant`, and the equivalence
  `isEuclideanInvariant_iff_stationary_and_timeSymmetric`.
- **Cluster Decomposition / Mixing `(E3)`**: `HasTwoPointClusterDecomposition`, `IsMixing`,
  `IsMixing.hasTwoPointClusterDecomposition_of_bdd`, and
  `IsMQM.hasTwoPointClusterDecomposition_of_isMixing`.
- **Reflection Positivity `(E4)`**: `IsReflectionPositive` (eq. 3.1 and eq. 3.4),
  `IsReflectionPositive.real_nonneg`, and `isReflectionPositive_iff_swap_and_real`.
- **Osterwalder–Schrader Quantum Models (`OS-QM`)**: `IsOSQuantumModel`, invariance under
  `HasSameFiniteDimLaws`, `not_isReflectionPositive_cosNeuralNetwork`, and `isOSQuantumModel_const`.

## Source correspondence

- `main.tex` (`arXiv:2504.05462v1`):
  - Section 3.1:
    - `(E0)` `\label{temperedness}` (`IsTemperedSchwinger`, `IsTemperedSchwinger.of_bdd`).
    - `(E1)` `\label{euclidean_invariance}` (`IsEuclideanInvariant`, eq. (3.2) `IsStationary`,
      eq. (3.3) `IsTimeSymmetric`, line 471
      `isEuclideanInvariant_iff_stationary_and_timeSymmetric`).
    - `(E2)` `\label{symmetric}` (`schwinger_perm` in `Papers.arxiv_2504_05462.Defs`).
    - `(E3)` `\label{cluster_decomposition}` (`HasTwoPointClusterDecomposition`, `IsMixing`,
      `IsMQM.hasTwoPointClusterDecomposition_of_isMixing`).
    - `(E4)` `\label{reflection_positivity}` eq. (3.1) `\label{rp_condition}` & eq. (3.4)
      `\label{nn_rp_condition}` (`IsReflectionPositive`, `NeuralNetwork.isReflectionPositive_iff`,
      `isReflectionPositive_iff_swap_and_real`).
    - `IsOSQuantumModel`, `not_isReflectionPositive_cosNeuralNetwork`,
      `not_isOSQuantumModel_cosNeuralNetwork`, `isOSQuantumModel_const`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_05462

/-! ### Private helpers for truncation, covariance, and complex integrals -/

section Helpers

private lemma abs_integral_mul_le_sqrt_mul_sqrt' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
  have hf2 := hf.integrable_sq; have hg2 := hg.integrable_sq
  have hfg := (hf.integrable_mul hg).abs
  set A := ∫ ω, (f ω) ^ 2 ∂P; set B := ∫ ω, (g ω) ^ 2 ∂P; set C := ∫ ω, |f ω * g ω| ∂P
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC0 : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have hf2t : Integrable (fun ω ↦ t ^ 2 * (f ω) ^ 2) P := hf2.const_mul (t ^ 2)
    have hfgt : Integrable (fun ω ↦ 2 * t * |f ω * g ω|) P := hfg.const_mul (2 * t)
    have h1 : Integrable (fun ω ↦ t ^ 2 * (f ω) ^ 2 - 2 * t * |f ω * g ω|) P := hf2t.sub hfgt
    have hpt (ω : Ω) : (0 : ℝ) ≤ (t ^ 2 * (f ω) ^ 2 - 2 * t * |f ω * g ω|) + (g ω) ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (t * |f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
    have hle : 0 ≤ ∫ ω, ((t ^ 2 * (f ω) ^ 2 - 2 * t * |f ω * g ω|) + (g ω) ^ 2) ∂P :=
      integral_nonneg hpt
    rw [integral_add h1 hg2, integral_sub hf2t hfgt,
      integral_const_mul, integral_const_mul] at hle
    exact hle
  refine abs_integral_le_integral_abs.trans ?_
  change C ≤ Real.sqrt A * Real.sqrt B
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hC_eq : C = 0 := by
      by_contra hne
      have hC_pos := lt_of_le_of_ne hC0 (Ne.symm hne)
      have h1 := hquad ((B + 1) / (2 * C))
      rw [← hA_eq, mul_zero, zero_sub,
        show 2 * ((B + 1) / (2 * C)) * C = B + 1 by field_simp [hC_pos.ne']] at h1
      linarith
    rw [hC_eq, ← hA_eq, Real.sqrt_zero, zero_mul]
  · have h1 := hquad (C / A)
    rw [show (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A by field_simp [hA_pos.ne']; ring]
      at h1
    rw [← Real.sqrt_sq hC0, ← Real.sqrt_mul hA0]
    exact Real.sqrt_le_sqrt (by rw [mul_comm]; exact (div_le_iff₀ hA_pos).mp (sub_nonneg.mp h1))

private noncomputable def covReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Ω → ℝ) : ℝ := (∫ ω, A ω * B ω ∂P) - (∫ ω, A ω ∂P) * (∫ ω, B ω ∂P)

private lemma abs_covReal_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P)
    (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P) :
    |covReal P X₁ X₂ - covReal P Y₁ Y₂| ≤
      2 * Real.sqrt (∫ ω, (X₁ ω - Y₁ ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (X₂ ω) ^ 2 ∂P) +
      2 * Real.sqrt (∫ ω, (Y₁ ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (X₂ ω - Y₂ ω) ^ 2 ∂P) := by
  have hD₁ : MemLp (fun ω ↦ X₁ ω - Y₁ ω) 2 P := hX₁.sub hY₁
  have hD₂ : MemLp (fun ω ↦ X₂ ω - Y₂ ω) 2 P := hX₂.sub hY₂
  have hcov (A B : Ω → ℝ) (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
      |covReal P A B| ≤ 2 * Real.sqrt (∫ ω, (A ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂P) := by
    have hAB := abs_integral_mul_le_sqrt_mul_sqrt' hA hB
    have hA1 : |∫ ω, A ω ∂P| ≤ Real.sqrt (∫ ω, (A ω) ^ 2 ∂P) := by
      simpa using abs_integral_mul_le_sqrt_mul_sqrt' hA (memLp_const (1 : ℝ))
    have hB1 : |∫ ω, B ω ∂P| ≤ Real.sqrt (∫ ω, (B ω) ^ 2 ∂P) := by
      simpa using abs_integral_mul_le_sqrt_mul_sqrt' hB (memLp_const (1 : ℝ))
    have hmul := mul_le_mul hA1 hB1 (abs_nonneg _) (Real.sqrt_nonneg _)
    dsimp [covReal]
    exact (abs_sub _ _).trans (by rw [abs_mul]; linarith)
  have h1_int : Integrable (fun ω ↦ Y₁ ω * Y₂ ω) P := hY₁.integrable_mul hY₂
  have h2_int : Integrable (fun ω ↦ (X₁ ω - Y₁ ω) * X₂ ω) P := hD₁.integrable_mul hX₂
  have h3_int : Integrable (fun ω ↦ Y₁ ω * (X₂ ω - Y₂ ω)) P := hY₁.integrable_mul hD₂
  have h12 : Integrable (fun ω ↦ Y₁ ω * Y₂ ω + (X₁ ω - Y₁ ω) * X₂ ω) P := h1_int.add h2_int
  have hprod : (∫ ω, X₁ ω * X₂ ω ∂P) = (∫ ω, Y₁ ω * Y₂ ω ∂P) +
      (∫ ω, (X₁ ω - Y₁ ω) * X₂ ω ∂P) + (∫ ω, Y₁ ω * (X₂ ω - Y₂ ω) ∂P) := by
    have hpt : (fun ω ↦ X₁ ω * X₂ ω) =
        fun ω ↦ (Y₁ ω * Y₂ ω + (X₁ ω - Y₁ ω) * X₂ ω) + Y₁ ω * (X₂ ω - Y₂ ω) :=
      funext fun ω ↦ by ring
    rw [hpt, integral_add h12 h3_int, integral_add h1_int h2_int]
  have hY₁_int : Integrable Y₁ P := hY₁.integrable one_le_two
  have hY₂_int : Integrable Y₂ P := hY₂.integrable one_le_two
  have hD₁_int : Integrable (fun ω ↦ X₁ ω - Y₁ ω) P := hD₁.integrable one_le_two
  have hD₂_int : Integrable (fun ω ↦ X₂ ω - Y₂ ω) P := hD₂.integrable one_le_two
  have h1 : (∫ ω, X₁ ω ∂P) = (∫ ω, Y₁ ω ∂P) + (∫ ω, (X₁ ω - Y₁ ω) ∂P) := by
    rw [show (fun ω ↦ X₁ ω) = fun ω ↦ Y₁ ω + (X₁ ω - Y₁ ω) from funext fun _ ↦ by ring]
    exact integral_add hY₁_int hD₁_int
  have h2 : (∫ ω, X₂ ω ∂P) = (∫ ω, Y₂ ω ∂P) + (∫ ω, (X₂ ω - Y₂ ω) ∂P) := by
    rw [show (fun ω ↦ X₂ ω) = fun ω ↦ Y₂ ω + (X₂ ω - Y₂ ω) from funext fun _ ↦ by ring]
    exact integral_add hY₂_int hD₂_int
  have hsplit : covReal P X₁ X₂ - covReal P Y₁ Y₂ =
      covReal P (fun ω ↦ X₁ ω - Y₁ ω) X₂ + covReal P Y₁ (fun ω ↦ X₂ ω - Y₂ ω) := by
    dsimp [covReal]; rw [hprod, h1, h2]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add (hcov _ _ hD₁ hX₂) (hcov _ _ hY₁ hD₂))

private lemma integrable_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  Integrable.mono' (integrable_const (max C 0)) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (hC ω).trans (le_max_left C 0))

private lemma integrable_mul_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C)
    (hg : Measurable g) {D : ℝ} (hD : ∀ ω, |g ω| ≤ D) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  integrable_of_bdd (P := P) (hf.mul hg) (C := max C 0 * max D 0) fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hC ω).trans (le_max_left C 0)) ((hD ω).trans (le_max_left D 0))
      (abs_nonneg _) (le_max_right C 0)

private lemma integral_complex_mul_conj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {u₁ v₁ u₂ v₂ : Ω → ℝ}
    (hu₁ : Measurable u₁) {C : ℝ} (hCu₁ : ∀ ω, |u₁ ω| ≤ C)
    (hv₁ : Measurable v₁) (hCv₁ : ∀ ω, |v₁ ω| ≤ C)
    (hu₂ : Measurable u₂) (hCu₂ : ∀ ω, |u₂ ω| ≤ C)
    (hv₂ : Measurable v₂) (hCv₂ : ∀ ω, |v₂ ω| ≤ C) :
    (∫ ω, ((u₁ ω : ℂ) + Complex.I * (v₁ ω : ℂ)) *
      starRingEnd ℂ ((u₂ ω : ℂ) + Complex.I * (v₂ ω : ℂ)) ∂P) =
    ((∫ ω, (u₁ ω * u₂ ω + v₁ ω * v₂ ω) ∂P : ℝ) : ℂ) +
      Complex.I * ((∫ ω, (v₁ ω * u₂ ω - u₁ ω * v₂ ω) ∂P : ℝ) : ℂ) := by
  have hpt : (fun ω ↦ ((u₁ ω : ℂ) + Complex.I * (v₁ ω : ℂ)) *
      starRingEnd ℂ ((u₂ ω : ℂ) + Complex.I * (v₂ ω : ℂ))) =
      fun ω ↦ (((u₁ ω * u₂ ω + v₁ ω * v₂ ω : ℝ) : ℂ) +
        Complex.I * ((v₁ ω * u₂ ω - u₁ ω * v₂ ω : ℝ) : ℂ)) := by
    ext ω; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have h1 : Integrable (fun ω ↦ u₁ ω * u₂ ω + v₁ ω * v₂ ω) P :=
    (integrable_mul_of_bdd (P := P) hu₁ hCu₁ hu₂ hCu₂).add
      (integrable_mul_of_bdd (P := P) hv₁ hCv₁ hv₂ hCv₂)
  have h2 : Integrable (fun ω ↦ v₁ ω * u₂ ω - u₁ ω * v₂ ω) P :=
    (integrable_mul_of_bdd (P := P) hv₁ hCv₁ hu₂ hCu₂).sub
      (integrable_mul_of_bdd (P := P) hu₁ hCu₁ hv₂ hCv₂)
  have h1c : Integrable (fun ω ↦ ((u₁ ω * u₂ ω + v₁ ω * v₂ ω : ℝ) : ℂ)) P := h1.ofReal
  have h2c : Integrable (fun ω ↦ Complex.I * ((v₁ ω * u₂ ω - u₁ ω * v₂ ω : ℝ) : ℂ)) P :=
    h2.ofReal.const_mul Complex.I
  rw [hpt, integral_add h1c h2c, integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal]

private noncomputable def truncInd (R y : ℝ) : ℝ := if |y| ≤ R then y else 0

private lemma measurable_truncInd (R : ℝ) : Measurable (truncInd R) :=
  measurable_id.indicator (measurableSet_le measurable_norm measurable_const)

private lemma abs_truncInd_le {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |truncInd R y| ≤ R := by
  dsimp [truncInd]; split_ifs with h <;> simp [h, hR]

private lemma abs_truncInd_le_abs (R y : ℝ) : |truncInd R y| ≤ |y| := by
  dsimp [truncInd]; split_ifs <;> simp

private lemma abs_sub_truncInd_le (R y : ℝ) : |y - truncInd R y| ≤ |y| := by
  dsimp [truncInd]; split_ifs <;> simp

private lemma truncInd_eq_self {R y : ℝ} (hy : |y| ≤ R) : truncInd R y = y := by
  dsimp [truncInd]; split_ifs; rfl

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

end Helpers

/-! ### 4. Osterwalder–Schrader Axioms `(E0)`–`(E4)` (Section 3.1) -/

section OsterwalderSchrader
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Osterwalder–Schrader temperedness (`(E0)`, line 438): for each $n \in \mathbb{N}$, the
$n$-point Schwinger function $G^{(n)}(t_1, \ldots, t_n)$ is polynomially bounded across
$\mathbb{R}^n$, so it defines a tempered distribution. -/
def IsTemperedSchwinger (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ n : ℕ, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
    ∀ t : Fin n → ℝ, |schwinger X P t| ≤ C * (1 + ∑ i : Fin n, |t i|) ^ k

/-- Definitional unfolding of `IsTemperedSchwinger`. -/
theorem isTemperedSchwinger_def (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsTemperedSchwinger X P = (∀ n : ℕ, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ t : Fin n → ℝ, |schwinger X P t| ≤ C * (1 + ∑ i : Fin n, |t i|) ^ k) := rfl

/-- Characterization of `IsTemperedSchwinger`. -/
@[simp, grind =] theorem isTemperedSchwinger_iff {X : ℝ → Ω → ℝ} {P : Measure Ω} :
    IsTemperedSchwinger X P ↔ ∀ n : ℕ, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ t : Fin n → ℝ, |schwinger X P t| ≤ C * (1 + ∑ i : Fin n, |t i|) ^ k := Iff.rfl

/-- Any uniformly bounded measurable process on a probability space satisfies temperedness `(E0)`
with degree $k = 0$. -/
theorem IsTemperedSchwinger.of_bdd {X : ℝ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ t : ℝ, Measurable (X t)) {M : ℝ} (hM : ∀ t ω, |X t ω| ≤ M) :
    IsTemperedSchwinger X P := by
  intro n
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  refine ⟨M₀ ^ n, 0, pow_nonneg hM₀ n, fun t ↦ ?_⟩
  rw [pow_zero, mul_one, schwinger_def]
  have hint : Integrable (fun ω ↦ ∏ i : Fin n, X (t i) ω) P :=
    integrable_of_bdd (P := P) (Finset.measurable_prod _ fun i _ ↦ hX (t i)) (C := M₀ ^ n)
      fun ω ↦ by
        rw [Finset.abs_prod]
        calc ∏ i : Fin n, |X (t i) ω| ≤ ∏ _i : Fin n, M₀ :=
              prod_le_prod_nonneg _ (fun _ _ ↦ abs_nonneg _)
                (fun i _ ↦ (hM (t i) ω).trans (le_max_left M 0))
          _ = M₀ ^ n := by simp
  calc |∫ ω, ∏ i : Fin n, X (t i) ω ∂P|
      ≤ ∫ ω, |∏ i : Fin n, X (t i) ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, M₀ ^ n ∂P := by
        refine integral_mono hint.abs (integrable_const (M₀ ^ n)) fun ω ↦ ?_
        rw [Finset.abs_prod]
        calc ∏ i : Fin n, |X (t i) ω| ≤ ∏ _i : Fin n, M₀ :=
              prod_le_prod_nonneg _ (fun _ _ ↦ abs_nonneg _)
                (fun i _ ↦ (hM (t i) ω).trans (le_max_left M 0))
          _ = M₀ ^ n := by simp
    _ = M₀ ^ n := by simp

/-- Stationarity (time-translation invariance) of a stochastic process `X` (eq. 3.2):
$X_t$ and $X_{t + \tau}$ have identical finite-dimensional laws for all $\tau \in \mathbb{R}$. -/
def IsStationary (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ τ : ℝ, HasSameFiniteDimLaws X P (fun t ω ↦ X (t + τ) ω) P

/-- Definitional unfolding of `IsStationary`. -/
theorem isStationary_def (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsStationary X P = ∀ τ : ℝ, HasSameFiniteDimLaws X P (fun t ω ↦ X (t + τ) ω) P := rfl

/-- Characterization of `IsStationary`. -/
@[simp, grind =] theorem isStationary_iff {X : ℝ → Ω → ℝ} {P : Measure Ω} :
    IsStationary X P ↔ ∀ τ : ℝ, HasSameFiniteDimLaws X P (fun t ω ↦ X (t + τ) ω) P := Iff.rfl

/-- Time-reflection symmetry of a stochastic process `X` (eq. 3.3):
$X_t$ and $X_{-t}$ have identical finite-dimensional distributions. -/
def IsTimeSymmetric (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  HasSameFiniteDimLaws X P (fun t ω ↦ X (-t) ω) P

/-- Definitional unfolding of `IsTimeSymmetric`. -/
theorem isTimeSymmetric_def (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsTimeSymmetric X P = HasSameFiniteDimLaws X P (fun t ω ↦ X (-t) ω) P := rfl

/-- Characterization of `IsTimeSymmetric`. -/
@[simp, grind =] theorem isTimeSymmetric_iff {X : ℝ → Ω → ℝ} {P : Measure Ω} :
    IsTimeSymmetric X P ↔ HasSameFiniteDimLaws X P (fun t ω ↦ X (-t) ω) P := Iff.rfl

/-- One-dimensional Euclidean invariance (Osterwalder–Schrader axiom `(E1)`): invariance of all
finite-dimensional distributions under Euclidean isometries $t \mapsto \varepsilon t + \tau$
with $\varepsilon \in \{1, -1\}$ and $\tau \in \mathbb{R}$. -/
def IsEuclideanInvariant (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (ε τ : ℝ), (ε = 1 ∨ ε = -1) → HasSameFiniteDimLaws X P (fun t ω ↦ X (ε * t + τ) ω) P

/-- Definitional unfolding of `IsEuclideanInvariant`. -/
theorem isEuclideanInvariant_def (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsEuclideanInvariant X P = (∀ (ε τ : ℝ), (ε = 1 ∨ ε = -1) →
      HasSameFiniteDimLaws X P (fun t ω ↦ X (ε * t + τ) ω) P) := rfl

/-- Characterization of `IsEuclideanInvariant`. -/
@[simp, grind =] theorem isEuclideanInvariant_iff {X : ℝ → Ω → ℝ} {P : Measure Ω} :
    IsEuclideanInvariant X P ↔ ∀ (ε τ : ℝ), (ε = 1 ∨ ε = -1) →
      HasSameFiniteDimLaws X P (fun t ω ↦ X (ε * t + τ) ω) P := Iff.rfl

/-- Every Euclidean-invariant process is stationary. -/
theorem IsEuclideanInvariant.isStationary {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsEuclideanInvariant X P) : IsStationary X P := fun τ n t ↦ by
  simpa only [one_mul] using h 1 τ (Or.inl rfl) n t

/-- Every Euclidean-invariant process is time-reflection symmetric. -/
theorem IsEuclideanInvariant.isTimeSymmetric {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsEuclideanInvariant X P) : IsTimeSymmetric X P := fun n t ↦ by
  simpa only [neg_one_mul, add_zero] using h (-1) 0 (Or.inr rfl) n t

/-- Characterization of 1D Euclidean invariance (axiom `(E1)`): a stochastic process is Euclidean
invariant if and only if it is both stationary and time-reflection symmetric (line 471). -/
theorem isEuclideanInvariant_iff_stationary_and_timeSymmetric {X : ℝ → Ω → ℝ} {P : Measure Ω} :
    IsEuclideanInvariant X P ↔ IsStationary X P ∧ IsTimeSymmetric X P := by
  refine ⟨fun h ↦ ⟨h.isStationary, h.isTimeSymmetric⟩, fun ⟨hstat, hsym⟩ ε τ hε n t ↦ ?_⟩
  rcases hε with rfl | rfl
  · simpa only [one_mul] using hstat τ n t
  · let u : Fin n → ℝ := fun i ↦ t i - τ
    have h1 : P.map (fun ω (i : Fin n) ↦ X (u i) ω) =
        P.map (fun ω (i : Fin n) ↦ X (t i) ω) := by
      have := hstat τ n u; simpa only [u, sub_add_cancel] using this
    have h2 : P.map (fun ω (i : Fin n) ↦ X (u i) ω) =
        P.map (fun ω (i : Fin n) ↦ X (-1 * t i + τ) ω) := by
      have := hsym n u
      have hu : (fun ω (i : Fin n) ↦ X (-u i) ω) =
          fun ω (i : Fin n) ↦ X (-1 * t i + τ) ω := by ext ω i; congr 1; dsimp [u]; ring
      rwa [hu] at this
    exact h1.symm.trans h2

/-- Two-point cluster decomposition: connected two-point correlation functions decay to zero at
large time separations $\tau \to \infty$ (axiom `(E3)`, line 444 & line 473). -/
def HasTwoPointClusterDecomposition (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ t₀ s₀ : ℝ, Tendsto (fun τ : ℝ ↦
    schwinger X P ![t₀ + τ, s₀] - (∫ ω, X (t₀ + τ) ω ∂P) * (∫ ω, X s₀ ω ∂P)) atTop (𝓝 0)

/-- Definitional unfolding of `HasTwoPointClusterDecomposition`. -/
theorem hasTwoPointClusterDecomposition_def (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    HasTwoPointClusterDecomposition X P = (∀ t₀ s₀ : ℝ, Tendsto (fun τ : ℝ ↦
      schwinger X P ![t₀ + τ, s₀] - (∫ ω, X (t₀ + τ) ω ∂P) * (∫ ω, X s₀ ω ∂P))
      atTop (𝓝 0)) := rfl

/-- Characterization of `HasTwoPointClusterDecomposition`. -/
@[simp, grind =] theorem hasTwoPointClusterDecomposition_iff {X : ℝ → Ω → ℝ} {P : Measure Ω} :
    HasTwoPointClusterDecomposition X P ↔ ∀ t₀ s₀ : ℝ, Tendsto (fun τ : ℝ ↦
      schwinger X P ![t₀ + τ, s₀] - (∫ ω, X (t₀ + τ) ω ∂P) * (∫ ω, X s₀ ω ∂P))
      atTop (𝓝 0) := Iff.rfl

/-- Mixing / cylindrical cluster decomposition (Osterwalder–Schrader axiom `(E3)`, lines 444 &
473): for any bounded measurable functions $f : \mathbb{R}^p \to \mathbb{R}$ and
$g : \mathbb{R}^q \to \mathbb{R}$, the covariance of $f(X(t_1), \ldots, X(t_p))$ and
$g(X(s_1 + \tau), \ldots, X(s_q + \tau))$ tends to $0$ as $\tau \to \infty$. -/
def IsMixing (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (p q : ℕ) (t : Fin p → ℝ) (s : Fin q → ℝ)
    (f : (Fin p → ℝ) → ℝ) (g : (Fin q → ℝ) → ℝ),
    Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Measurable g → (∃ D : ℝ, ∀ y, |g y| ≤ D) →
    Tendsto (fun τ : ℝ ↦
      (∫ ω, f (fun i ↦ X (t i) ω) * g (fun j ↦ X (s j + τ) ω) ∂P) -
        (∫ ω, f (fun i ↦ X (t i) ω) ∂P) * (∫ ω, g (fun j ↦ X (s j + τ) ω) ∂P))
      atTop (𝓝 0)

/-- Definitional unfolding of `IsMixing`. -/
theorem isMixing_def (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsMixing X P = (∀ (p q : ℕ) (t : Fin p → ℝ) (s : Fin q → ℝ)
      (f : (Fin p → ℝ) → ℝ) (g : (Fin q → ℝ) → ℝ),
      Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      Measurable g → (∃ D : ℝ, ∀ y, |g y| ≤ D) →
      Tendsto (fun τ : ℝ ↦
        (∫ ω, f (fun i ↦ X (t i) ω) * g (fun j ↦ X (s j + τ) ω) ∂P) -
          (∫ ω, f (fun i ↦ X (t i) ω) ∂P) * (∫ ω, g (fun j ↦ X (s j + τ) ω) ∂P))
        atTop (𝓝 0)) := rfl

/-- Characterization of `IsMixing`. -/
@[simp, grind =] theorem isMixing_iff {X : ℝ → Ω → ℝ} {P : Measure Ω} :
    IsMixing X P ↔ ∀ (p q : ℕ) (t : Fin p → ℝ) (s : Fin q → ℝ)
      (f : (Fin p → ℝ) → ℝ) (g : (Fin q → ℝ) → ℝ),
      Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      Measurable g → (∃ D : ℝ, ∀ y, |g y| ≤ D) →
      Tendsto (fun τ : ℝ ↦
        (∫ ω, f (fun i ↦ X (t i) ω) * g (fun j ↦ X (s j + τ) ω) ∂P) -
          (∫ ω, f (fun i ↦ X (t i) ω) ∂P) * (∫ ω, g (fun j ↦ X (s j + τ) ω) ∂P))
        atTop (𝓝 0) := Iff.rfl

/-- Symmetry of `IsMixing` under shifting the first block of times $t_i + \tau$. -/
theorem IsMixing.tendsto_shift_left {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsMixing X P)
    {p q : ℕ} (t : Fin p → ℝ) (s : Fin q → ℝ) {f : (Fin p → ℝ) → ℝ} {g : (Fin q → ℝ) → ℝ}
    (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hg : Measurable g) (hgb : ∃ D : ℝ, ∀ y, |g y| ≤ D) :
    Tendsto (fun τ : ℝ ↦
      (∫ ω, f (fun i ↦ X (t i + τ) ω) * g (fun j ↦ X (s j) ω) ∂P) -
        (∫ ω, f (fun i ↦ X (t i + τ) ω) ∂P) * (∫ ω, g (fun j ↦ X (s j) ω) ∂P))
      atTop (𝓝 0) := by
  simpa only [mul_comm] using h q p s t g f hg hgb hf hfb

/-- For any bounded process, cylindrical mixing implies two-point cluster decomposition. -/
theorem IsMixing.hasTwoPointClusterDecomposition_of_bdd {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (hmix : IsMixing X P) (hbdd : ∃ M : ℝ, ∀ t ω, |X t ω| ≤ M) :
    HasTwoPointClusterDecomposition X P := by
  intro t₀ s₀; obtain ⟨M, hM⟩ := hbdd; let M₀ : ℝ := max M 0
  let c : (Fin 1 → ℝ) → ℝ := fun x ↦ truncInd M₀ (x 0)
  have hc : Measurable c := (measurable_truncInd M₀).comp (measurable_pi_apply 0)
  have hcb : ∃ C : ℝ, ∀ x, |c x| ≤ C := ⟨M₀, fun x ↦ abs_truncInd_le (le_max_right M 0) (x 0)⟩
  have hceq : ∀ t ω, c (fun _ : Fin 1 ↦ X t ω) = X t ω := fun t ω ↦
    truncInd_eq_self ((hM t ω).trans (le_max_left M 0))
  refine (hmix.tendsto_shift_left ![t₀] ![s₀] hc hcb hc hcb).congr fun τ ↦ ?_
  simp only [schwinger_two_eq, Matrix.cons_val_fin_one, hceq]

/-- For any stationary `IsMQM` process, cylindrical mixing `IsMixing` implies two-point cluster
decomposition `HasTwoPointClusterDecomposition` via $L^2$ truncation. -/
theorem IsMQM.hasTwoPointClusterDecomposition_of_isMixing {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (hX : IsMQM X P) (hstat : IsStationary X P) (hmix : IsMixing X P) :
    HasTwoPointClusterDecomposition X P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  intro t₀ s₀
  have hdom : Tendsto (fun n : ℕ ↦ ∫ ω, (X 0 ω - truncInd n (X 0 ω)) ^ 2 ∂P) atTop (𝓝 0) := by
    have hlim : Tendsto
        (fun n : ℕ ↦ ∫ ω, (X 0 ω - truncInd n (X 0 ω)) ^ 2 ∂P) atTop (𝓝 (∫ _ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ (X 0 ω) ^ 2)
        (fun n ↦ (((hX.measurable 0).sub ((measurable_truncInd n).comp
          (hX.measurable 0))).pow_const 2).aestronglyMeasurable)
        (hX.memLp 0).integrable_sq
        (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (X 0 ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_truncInd_le n _) 2
      · obtain ⟨n₀, hn₀⟩ := exists_nat_gt |X 0 ω|
        refine tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn ↦ ?_
        rw [truncInd_eq_self (hn₀.le.trans (by exact_mod_cast hn)), sub_self]; norm_num
    simpa only [integral_zero] using hlim
  have hstat_1d (g : ℝ → ℝ) (hg : Measurable g) (t : ℝ) :
      (∫ ω, g (X t ω) ∂P) = ∫ ω, g (X 0 ω) ∂P := by
    have h1 := (hstat t).integral_comp hX.measurable (fun u ↦ hX.measurable (u + t)) ![0]
      (hg.comp (measurable_pi_apply 0))
    dsimp only [Function.comp_apply, Matrix.cons_val_zero] at h1
    rw [zero_add] at h1
    exact h1.symm
  let S₀ : ℝ := Real.sqrt (∫ ω, (X 0 ω) ^ 2 ∂P)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa only [Real.sqrt_zero] using hdom.sqrt) (ε / (8 * (S₀ + 1))) (by positivity)
  have hN_bound :
      Real.sqrt (∫ ω, (X 0 ω - truncInd N (X 0 ω)) ^ 2 ∂P) ≤ ε / (8 * (S₀ + 1)) := by
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    exact this.le
  let f₁ : (Fin 1 → ℝ) → ℝ := fun x ↦ truncInd N (x 0)
  have hf₁_meas : Measurable f₁ := (measurable_truncInd N).comp (measurable_pi_apply 0)
  have hf₁_bdd : ∃ C : ℝ, ∀ x, |f₁ x| ≤ C := ⟨N, fun x ↦ abs_truncInd_le (Nat.cast_nonneg N) (x 0)⟩
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp
    (hmix.tendsto_shift_left ![t₀] ![s₀] hf₁_meas hf₁_bdd hf₁_meas hf₁_bdd) (ε / 2) (half_pos hε)
  refine ⟨T₀, fun τ hτ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, schwinger_two_eq]
  let Y₁ : Ω → ℝ := fun ω ↦ truncInd N (X (t₀ + τ) ω)
  let Y₂ : Ω → ℝ := fun ω ↦ truncInd N (X s₀ ω)
  have hY₁_lp : MemLp Y₁ 2 P := MemLp.of_bound
    ((measurable_truncInd N).comp (hX.measurable (t₀ + τ))).aestronglyMeasurable N
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_truncInd_le (Nat.cast_nonneg N) _)
  have hY₂_lp : MemLp Y₂ 2 P := MemLp.of_bound
    ((measurable_truncInd N).comp (hX.measurable s₀)).aestronglyMeasurable N
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_truncInd_le (Nat.cast_nonneg N) _)
  have herr_meas : Measurable (fun x : ℝ ↦ (x - truncInd N x) ^ 2) :=
    (measurable_id.sub (measurable_truncInd N)).pow_const 2
  have h1 : Real.sqrt (∫ ω, (X (t₀ + τ) ω - Y₁ ω) ^ 2 ∂P) ≤ ε / (8 * (S₀ + 1)) := by
    change Real.sqrt (∫ ω, (X (t₀ + τ) ω - truncInd N (X (t₀ + τ) ω)) ^ 2 ∂P) ≤ _
    rw [hstat_1d (fun x : ℝ ↦ (x - truncInd N x) ^ 2) herr_meas (t₀ + τ)]; exact hN_bound
  have h2 : Real.sqrt (∫ ω, (X s₀ ω - Y₂ ω) ^ 2 ∂P) ≤ ε / (8 * (S₀ + 1)) := by
    change Real.sqrt (∫ ω, (X s₀ ω - truncInd N (X s₀ ω)) ^ 2 ∂P) ≤ _
    rw [hstat_1d (fun x : ℝ ↦ (x - truncInd N x) ^ 2) herr_meas s₀]; exact hN_bound
  have h3 : Real.sqrt (∫ ω, (X s₀ ω) ^ 2 ∂P) ≤ S₀ + 1 := by
    dsimp [S₀]; rw [hstat_1d (fun y ↦ y ^ 2) (measurable_id.pow_const 2) s₀]
    exact le_add_of_nonneg_right zero_le_one
  have h4 : Real.sqrt (∫ ω, (Y₁ ω) ^ 2 ∂P) ≤ S₀ + 1 := by
    refine (Real.sqrt_le_sqrt ?_).trans (le_add_of_nonneg_right zero_le_one)
    rw [← hstat_1d (fun y ↦ y ^ 2) (measurable_id.pow_const 2) (t₀ + τ)]
    exact integral_mono hY₁_lp.integrable_sq (hX.memLp (t₀ + τ)).integrable_sq fun ω ↦ by
      rw [← sq_abs, ← sq_abs (X (t₀ + τ) ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncInd_le_abs N _) 2
  have hdiff : |covReal P (X (t₀ + τ)) (X s₀) - covReal P Y₁ Y₂| ≤
      2 * (ε / (8 * (S₀ + 1))) * (S₀ + 1) + 2 * (S₀ + 1) * (ε / (8 * (S₀ + 1))) :=
    (abs_covReal_sub_le (hX.memLp (t₀ + τ)) (hX.memLp s₀) hY₁_lp hY₂_lp).trans (by gcongr)
  have hmix_bound : |covReal P Y₁ Y₂| < ε / 2 := by
    have := hT₀ τ hτ
    simpa only [Real.dist_eq, sub_zero, f₁, Matrix.cons_val_zero, covReal] using this
  have hpos : S₀ + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (∫ ω, (X 0 ω) ^ 2 ∂P)]
  have htri : |covReal P (X (t₀ + τ)) (X s₀)| ≤
      |covReal P (X (t₀ + τ)) (X s₀) - covReal P Y₁ Y₂| + |covReal P Y₁ Y₂| := by
    simpa only [sub_add_cancel] using
      abs_add_le (covReal P (X (t₀ + τ)) (X s₀) - covReal P Y₁ Y₂) (covReal P Y₁ Y₂)
  change |covReal P (X (t₀ + τ)) (X s₀)| < ε
  have hcancel : 2 * (ε / (8 * (S₀ + 1))) * (S₀ + 1) +
      2 * (S₀ + 1) * (ε / (8 * (S₀ + 1))) + ε / 2 = ε := by field_simp [hpos]; ring
  linarith

/-- Osterwalder–Schrader reflection positivity (axiom `(E4)`, eq. 3.1): for every finite
collection of strictly positive times $t_1, \ldots, t_n > 0$ and every bounded measurable
complex-valued function $F : \mathbb{R}^n \to \mathbb{C}$, the expectation
$\langle F(X(t_1), \ldots, X(t_n)) \, F(X(-t_1), \ldots, X(-t_n))^* \rangle$ equals a nonnegative
real number. -/
def IsReflectionPositive (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 < t i) →
    ∀ (F : (Fin n → ℝ) → ℂ), Measurable F → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
      ∃ r : ℝ, 0 ≤ r ∧
        (∫ ω, F (fun i ↦ X (t i) ω) * starRingEnd ℂ (F (fun i ↦ X (-t i) ω)) ∂P) = (r : ℂ)

/-- Definitional unfolding of `IsReflectionPositive`. -/
theorem isReflectionPositive_def (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    IsReflectionPositive X P = (∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 < t i) →
      ∀ (F : (Fin n → ℝ) → ℂ), Measurable F → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
        ∃ r : ℝ, 0 ≤ r ∧
          (∫ ω, F (fun i ↦ X (t i) ω) * starRingEnd ℂ (F (fun i ↦ X (-t i) ω)) ∂P) =
            (r : ℂ)) := rfl

/-- Characterization of `IsReflectionPositive`. -/
@[simp, grind =] theorem isReflectionPositive_iff {X : ℝ → Ω → ℝ} {P : Measure Ω} :
    IsReflectionPositive X P ↔ ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 < t i) →
      ∀ (F : (Fin n → ℝ) → ℂ), Measurable F → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
        ∃ r : ℝ, 0 ≤ r ∧
          (∫ ω, F (fun i ↦ X (t i) ω) * starRingEnd ℂ (F (fun i ↦ X (-t i) ω)) ∂P) =
            (r : ℂ) := Iff.rfl

/-- Parameter-space formulation of reflection positivity for a neural network (eq. 3.4). -/
theorem NeuralNetwork.isReflectionPositive_iff {Θ : Type*} [MeasurableSpace Θ]
    (nn : NeuralNetwork Θ) :
    IsReflectionPositive nn.process nn.paramMeasure ↔
      ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 < t i) →
        ∀ (F : (Fin n → ℝ) → ℂ), Measurable F → (∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) →
          ∃ r : ℝ, 0 ≤ r ∧
            (∫ θ, F (fun i ↦ nn.arch θ (t i)) *
              starRingEnd ℂ (F (fun i ↦ nn.arch θ (-t i))) ∂nn.paramMeasure) = (r : ℂ) :=
  Iff.rfl

/-- Nonnegativity of the real part in `IsReflectionPositive`. -/
theorem IsReflectionPositive.re_nonneg {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsReflectionPositive X P) {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i)
    {F : (Fin n → ℝ) → ℂ} (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) :
    0 ≤ (∫ ω, F (fun i ↦ X (t i) ω) * starRingEnd ℂ (F (fun i ↦ X (-t i) ω)) ∂P).re := by
  obtain ⟨r, hr, heq⟩ := h n t ht F hF hFb; rw [heq, Complex.ofReal_re]; exact hr

/-- Vanishing of the imaginary part in `IsReflectionPositive`. -/
theorem IsReflectionPositive.im_eq_zero {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsReflectionPositive X P) {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i)
    {F : (Fin n → ℝ) → ℂ} (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) :
    (∫ ω, F (fun i ↦ X (t i) ω) * starRingEnd ℂ (F (fun i ↦ X (-t i) ω)) ∂P).im = 0 := by
  obtain ⟨r, _, heq⟩ := h n t ht F hF hFb; rw [heq, Complex.ofReal_im]

/-- Real-valued reflection positivity: for any real-valued bounded measurable observable
$f : \mathbb{R}^n \to \mathbb{R}$ and $t_1, \ldots, t_n > 0$,
$\langle f(X(t_1), \ldots, X(t_n)) \, f(X(-t_1), \ldots, X(-t_n)) \rangle \ge 0$. -/
theorem IsReflectionPositive.real_nonneg {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsReflectionPositive X P) {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    0 ≤ ∫ ω, f (fun i ↦ X (t i) ω) * f (fun i ↦ X (-t i) ω) ∂P := by
  let F : (Fin n → ℝ) → ℂ := fun x ↦ (f x : ℂ)
  have hF : Measurable F := Complex.measurable_ofReal.comp hf
  have hFb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hfb; exact ⟨C, fun x ↦ by simpa [F, Complex.norm_real] using hC x⟩
  have hre := h.re_nonneg ht hF hFb
  have heq : (∫ ω, F (fun i ↦ X (t i) ω) * starRingEnd ℂ (F (fun i ↦ X (-t i) ω)) ∂P) =
      ((∫ ω, f (fun i ↦ X (t i) ω) * f (fun i ↦ X (-t i) ω) ∂P : ℝ) : ℂ) := by
    have hpt : (fun ω ↦ F (fun i ↦ X (t i) ω) * starRingEnd ℂ (F (fun i ↦ X (-t i) ω))) =
        fun ω ↦ ((f (fun i ↦ X (t i) ω) * f (fun i ↦ X (-t i) ω) : ℝ) : ℂ) := by
      ext ω; simp [F, Complex.conj_ofReal]
    rw [hpt, integral_complex_ofReal]
  rw [heq, Complex.ofReal_re] at hre; exact hre

/-- Characterization of complex reflection positivity in terms of swap-symmetry of the joint law
of $(X(t_1), \ldots, X(t_n), X(-t_1), \ldots, X(-t_n))$ and real-valued reflection positivity. -/
theorem isReflectionPositive_iff_swap_and_real {X : ℝ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t : ℝ, Measurable (X t)) :
    IsReflectionPositive X P ↔
      ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 < t i) →
        (P.map (fun ω ↦ ((fun i ↦ X (t i) ω), (fun i ↦ X (-t i) ω)))).map Prod.swap =
          P.map (fun ω ↦ ((fun i ↦ X (t i) ω), (fun i ↦ X (-t i) ω))) ∧
        ∀ (f : (Fin n → ℝ) → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
          0 ≤ ∫ ω, f (fun i ↦ X (t i) ω) * f (fun i ↦ X (-t i) ω) ∂P := by
  let Xp (n : ℕ) (t : Fin n → ℝ) : Ω → (Fin n → ℝ) := fun ω i ↦ X (t i) ω
  let Xm (n : ℕ) (t : Fin n → ℝ) : Ω → (Fin n → ℝ) := fun ω i ↦ X (-t i) ω
  have hXp (n : ℕ) (t : Fin n → ℝ) : Measurable (Xp n t) := Measurable.of_eval fun i ↦ hX (t i)
  have hXm (n : ℕ) (t : Fin n → ℝ) : Measurable (Xm n t) := Measurable.of_eval fun i ↦ hX (-t i)
  constructor
  · intro hRP n t ht
    refine ⟨?_, fun f hf hfb ↦ hRP.real_nonneg ht hf hfb⟩
    have hpair : Measurable (fun ω ↦ (Xp n t ω, Xm n t ω)) := (hXp n t).prodMk (hXm n t)
    let μ := P.map (fun ω ↦ (Xp n t ω, Xm n t ω))
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    let a : (Fin n → ℝ) → ℝ := A.indicator 1; let b : (Fin n → ℝ) → ℝ := B.indicator 1
    have ha_meas : Measurable a :=
      (measurable_const : Measurable fun _ : Fin n → ℝ ↦ (1 : ℝ)).indicator hA
    have hb_meas : Measurable b :=
      (measurable_const : Measurable fun _ : Fin n → ℝ ↦ (1 : ℝ)).indicator hB
    have ha_bdd : ∀ x, |a x| ≤ 1 := fun x ↦ by dsimp [a]; by_cases hx : x ∈ A <;> simp [hx]
    have hb_bdd : ∀ x, |b x| ≤ 1 := fun x ↦ by dsimp [b]; by_cases hx : x ∈ B <;> simp [hx]
    let F : (Fin n → ℝ) → ℂ := fun x ↦ (a x : ℂ) + Complex.I * (b x : ℂ)
    have hF_meas : Measurable F :=
      (Complex.measurable_ofReal.comp ha_meas).add
        ((Complex.measurable_ofReal.comp hb_meas).const_mul Complex.I)
    have hF_bdd : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C := ⟨2, fun x ↦ (norm_add_le _ _).trans (by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]; linarith [ha_bdd x, hb_bdd x])⟩
    have him := hRP.im_eq_zero ht hF_meas hF_bdd
    have h_imc := integral_complex_mul_conj (P := P)
      (u₁ := fun ω ↦ a (Xp n t ω)) (ha_meas.comp (hXp n t)) (fun ω ↦ ha_bdd _)
      (v₁ := fun ω ↦ b (Xp n t ω)) (hb_meas.comp (hXp n t)) (fun ω ↦ hb_bdd _)
      (u₂ := fun ω ↦ a (Xm n t ω)) (ha_meas.comp (hXm n t)) (fun ω ↦ ha_bdd _)
      (v₂ := fun ω ↦ b (Xm n t ω)) (hb_meas.comp (hXm n t)) (fun ω ↦ hb_bdd _)
    change (∫ ω, ((a (Xp n t ω) : ℂ) + Complex.I * (b (Xp n t ω) : ℂ)) *
      starRingEnd ℂ ((a (Xm n t ω) : ℂ) + Complex.I * (b (Xm n t ω) : ℂ)) ∂P).im = 0 at him
    rw [h_imc] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
      one_mul, Complex.I_im, zero_mul, zero_add] at him
    have hba_int : Integrable (fun ω ↦ b (Xp n t ω) * a (Xm n t ω)) P :=
      integrable_mul_of_bdd (P := P) (hb_meas.comp (hXp n t)) (fun _ ↦ hb_bdd _)
        (ha_meas.comp (hXm n t)) (fun _ ↦ ha_bdd _)
    have hab_int : Integrable (fun ω ↦ a (Xp n t ω) * b (Xm n t ω)) P :=
      integrable_mul_of_bdd (P := P) (ha_meas.comp (hXp n t)) (fun _ ↦ ha_bdd _)
        (hb_meas.comp (hXm n t)) (fun _ ↦ hb_bdd _)
    have heq_int : (∫ ω, b (Xp n t ω) * a (Xm n t ω) ∂P) = ∫ ω, a (Xp n t ω) * b (Xm n t ω) ∂P := by
      rw [← sub_eq_zero, ← integral_sub hba_int hab_int]; exact him
    have hind (S T : Set (Fin n → ℝ)) (hS : MeasurableSet S) (hT : MeasurableSet T) :
        (∫ ω, S.indicator 1 (Xp n t ω) * T.indicator 1 (Xm n t ω) ∂P) = μ.real (S ×ˢ T) := by
      have hind_meas :
          Measurable ((S ×ˢ T).indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)) :=
        (measurable_const (a := (1 : ℝ))).indicator (hS.prod hT)
      have hmap := integral_map (μ := P) hpair.aemeasurable hind_meas.aestronglyMeasurable
      rw [integral_indicator_one (hS.prod hT)] at hmap
      rw [hmap]; congr 1 with ω
      by_cases h1 : Xp n t ω ∈ S <;> by_cases h2 : Xm n t ω ∈ T <;> simp [h1, h2]
    rw [hind B A hB hA, hind A B hA hB] at heq_int
    have hpre : Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A := by ext ⟨x, y⟩; simp [and_comm]
    rw [Measure.map_apply measurable_swap (hA.prod hB), hpre,
      ← ENNReal.ofReal_toReal (measure_ne_top μ (B ×ˢ A)),
      ← ENNReal.ofReal_toReal (measure_ne_top μ (A ×ˢ B))]
    exact congrArg ENNReal.ofReal heq_int
  · intro h n t ht F hF hFb
    obtain ⟨hswap, hreal⟩ := h n t ht; obtain ⟨C, hC⟩ := hFb
    have hpair : Measurable (fun ω ↦ (Xp n t ω, Xm n t ω)) := (hXp n t).prodMk (hXm n t)
    let u : (Fin n → ℝ) → ℝ := fun x ↦ (F x).re; let v : (Fin n → ℝ) → ℝ := fun x ↦ (F x).im
    have hu_meas := Complex.measurable_re.comp hF; have hv_meas := Complex.measurable_im.comp hF
    have hu_bdd : ∀ x, |u x| ≤ C := fun x ↦ (Complex.abs_re_le_norm (F x)).trans (hC x)
    have hv_bdd : ∀ x, |v x| ≤ C := fun x ↦ (Complex.abs_im_le_norm (F x)).trans (hC x)
    have hint_p (f g : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
        (hfb : ∀ x, |f x| ≤ C) (hgb : ∀ x, |g x| ≤ C) :
        Integrable (fun ω ↦ f (Xp n t ω) * g (Xm n t ω)) P :=
      integrable_mul_of_bdd (P := P) (hf.comp (hXp n t)) (fun _ ↦ hfb _)
        (hg.comp (hXm n t)) (fun _ ↦ hgb _)
    have him_zero : (∫ ω, (v (Xp n t ω) * u (Xm n t ω) - u (Xp n t ω) * v (Xm n t ω)) ∂P) = 0 := by
      rw [integral_sub (hint_p v u hv_meas hu_meas hv_bdd hu_bdd)
        (hint_p u v hu_meas hv_meas hu_bdd hv_bdd), sub_eq_zero]
      have hswap' :
          P.map (fun ω ↦ (Xm n t ω, Xp n t ω)) = P.map (fun ω ↦ (Xp n t ω, Xm n t ω)) := by
        change (P.map (fun ω ↦ (Xp n t ω, Xm n t ω))).map Prod.swap =
          P.map (fun ω ↦ (Xp n t ω, Xm n t ω)) at hswap
        rwa [Measure.map_map measurable_swap hpair] at hswap
      have hφ : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ v p.1 * u p.2) :=
        (hv_meas.comp measurable_fst).mul (hu_meas.comp measurable_snd)
      rw [← integral_map hpair.aemeasurable hφ.aestronglyMeasurable, ← hswap',
        integral_map ((hXm n t).prodMk (hXp n t)).aemeasurable hφ.aestronglyMeasurable]
      congr 1 with ω; ring
    refine ⟨∫ ω, (u (Xp n t ω) * u (Xm n t ω) + v (Xp n t ω) * v (Xm n t ω)) ∂P, ?_, ?_⟩
    · rw [integral_add (hint_p u u hu_meas hu_meas hu_bdd hu_bdd)
        (hint_p v v hv_meas hv_meas hv_bdd hv_bdd)]
      exact add_nonneg (hreal u hu_meas ⟨C, hu_bdd⟩) (hreal v hv_meas ⟨C, hv_bdd⟩)
    · have hpt : (fun ω ↦ F (Xp n t ω) * starRingEnd ℂ (F (Xm n t ω))) =
          fun ω ↦ ((u (Xp n t ω) : ℂ) + Complex.I * (v (Xp n t ω) : ℂ)) *
            starRingEnd ℂ ((u (Xm n t ω) : ℂ) + Complex.I * (v (Xm n t ω) : ℂ)) :=
        funext fun ω ↦ by
          dsimp [u, v]
          congr 1
          · exact (Complex.re_add_im (F (Xp n t ω))).symm.trans (by ring)
          · congr 1; exact (Complex.re_add_im (F (Xm n t ω))).symm.trans (by ring)
      have h_imc := integral_complex_mul_conj (P := P)
        (u₁ := fun ω ↦ u (Xp n t ω)) (hu_meas.comp (hXp n t)) (fun _ ↦ hu_bdd _)
        (v₁ := fun ω ↦ v (Xp n t ω)) (hv_meas.comp (hXp n t)) (fun _ ↦ hv_bdd _)
        (u₂ := fun ω ↦ u (Xm n t ω)) (hu_meas.comp (hXm n t)) (fun _ ↦ hu_bdd _)
        (v₂ := fun ω ↦ v (Xm n t ω)) (hv_meas.comp (hXm n t)) (fun _ ↦ hv_bdd _)
      rw [hpt, h_imc, him_zero]
      simp

private lemma HasSameFiniteDimLaws.integral_append {Ω' E : Type*} [MeasurableSpace Ω']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ}
    {P' : Measure Ω'} (h : HasSameFiniteDimLaws X P Y P') (hX : ∀ t, Measurable (X t))
    (hY : ∀ t, Measurable (Y t)) {p q : ℕ} (t : Fin p → ℝ) (s : Fin q → ℝ)
    {φ : (Fin (p + q) → ℝ) → E} (hφ : Measurable φ) :
    (∫ ω, φ (Fin.append (fun i ↦ X (t i) ω) (fun j ↦ X (s j) ω)) ∂P) =
      ∫ ω', φ (Fin.append (fun i ↦ Y (t i) ω') (fun j ↦ Y (s j) ω')) ∂P' := by
  have heqX (ω : Ω) : Fin.append (fun i ↦ X (t i) ω) (fun j ↦ X (s j) ω) =
      fun k ↦ X (Fin.append t s k) ω := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  have heqY (ω' : Ω') : Fin.append (fun i ↦ Y (t i) ω') (fun j ↦ Y (s j) ω') =
      fun k ↦ Y (Fin.append t s k) ω' := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  rw [show (fun ω ↦ φ (Fin.append (fun i ↦ X (t i) ω) (fun j ↦ X (s j) ω))) =
      fun ω ↦ φ (fun k ↦ X (Fin.append t s k) ω) from funext fun ω ↦ congrArg φ (heqX ω),
    show (fun ω' ↦ φ (Fin.append (fun i ↦ Y (t i) ω') (fun j ↦ Y (s j) ω'))) =
      fun ω' ↦ φ (fun k ↦ Y (Fin.append t s k) ω') from funext fun ω' ↦ congrArg φ (heqY ω')]
  exact h.integral_comp hX hY (Fin.append t s) hφ

private lemma HasSameFiniteDimLaws.isReflectionPositive_mp {Ω' : Type*} [MeasurableSpace Ω']
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'}
    (h : HasSameFiniteDimLaws X P Y P') (hX : ∀ t, Measurable (X t))
    (hY : ∀ t, Measurable (Y t)) (hRP : IsReflectionPositive X P) :
    IsReflectionPositive Y P' := by
  intro n t ht F hF hFb
  obtain ⟨r, hr, heq⟩ := hRP n t ht F hF hFb
  let φ : (Fin (n + n) → ℝ) → ℂ := fun z ↦
    F (fun i ↦ z (Fin.castAdd n i)) * starRingEnd ℂ (F (fun i ↦ z (Fin.natAdd n i)))
  have hφ : Measurable φ :=
    (hF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)).mul
      (continuous_star.measurable.comp
        (hF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)))
  have h1X (ω : Ω) : F (fun i ↦ X (t i) ω) * starRingEnd ℂ (F (fun i ↦ X (-t i) ω)) =
      φ (Fin.append (fun i ↦ X (t i) ω) (fun i ↦ X (-t i) ω)) := by
    dsimp [φ]; congr 2
    · ext i; rw [Fin.append_left]
    · congr 1; ext i; rw [Fin.append_right]
  have h1Y (ω' : Ω') : F (fun i ↦ Y (t i) ω') * starRingEnd ℂ (F (fun i ↦ Y (-t i) ω')) =
      φ (Fin.append (fun i ↦ Y (t i) ω') (fun i ↦ Y (-t i) ω')) := by
    dsimp [φ]; congr 2
    · ext i; rw [Fin.append_left]
    · congr 1; ext i; rw [Fin.append_right]
  rw [show (fun ω ↦ F (fun i ↦ X (t i) ω) * starRingEnd ℂ (F (fun i ↦ X (-t i) ω))) =
      fun ω ↦ φ (Fin.append (fun i ↦ X (t i) ω) (fun i ↦ X (-t i) ω)) from funext h1X] at heq
  rw [show (fun ω' ↦ F (fun i ↦ Y (t i) ω') * starRingEnd ℂ (F (fun i ↦ Y (-t i) ω'))) =
      fun ω' ↦ φ (Fin.append (fun i ↦ Y (t i) ω') (fun i ↦ Y (-t i) ω')) from funext h1Y]
  exact ⟨r, hr, (h.integral_append hX hY t (fun i ↦ -t i) hφ).symm.trans heq⟩

/-- Reflection positivity is invariant under `HasSameFiniteDimLaws` for measurable processes. -/
theorem HasSameFiniteDimLaws.isReflectionPositive_congr {Ω' : Type*} [MeasurableSpace Ω']
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'}
    (h : HasSameFiniteDimLaws X P Y P') (hX : ∀ t : ℝ, Measurable (X t))
    (hY : ∀ t : ℝ, Measurable (Y t)) : IsReflectionPositive X P ↔ IsReflectionPositive Y P' :=
  ⟨h.isReflectionPositive_mp hX hY, h.symm.isReflectionPositive_mp hY hX⟩

/-- `IsStationary` is invariant under `HasSameFiniteDimLaws`. -/
theorem HasSameFiniteDimLaws.isStationary_congr {Ω' : Type*} [MeasurableSpace Ω']
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'}
    (h : HasSameFiniteDimLaws X P Y P') : IsStationary X P ↔ IsStationary Y P' :=
  ⟨fun hS τ n t ↦ (h.symm n t).trans ((hS τ n t).trans (h n fun i ↦ t i + τ)),
   fun hS τ n t ↦ (h n t).trans ((hS τ n t).trans (h.symm n fun i ↦ t i + τ))⟩

/-- `IsTimeSymmetric` is invariant under `HasSameFiniteDimLaws`. -/
theorem HasSameFiniteDimLaws.isTimeSymmetric_congr {Ω' : Type*} [MeasurableSpace Ω']
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'}
    (h : HasSameFiniteDimLaws X P Y P') : IsTimeSymmetric X P ↔ IsTimeSymmetric Y P' :=
  ⟨fun hT n t ↦ (h.symm n t).trans ((hT n t).trans (h n fun i ↦ -t i)),
   fun hT n t ↦ (h n t).trans ((hT n t).trans (h.symm n fun i ↦ -t i))⟩

/-- `IsEuclideanInvariant` is invariant under `HasSameFiniteDimLaws`. -/
theorem HasSameFiniteDimLaws.isEuclideanInvariant_congr {Ω' : Type*} [MeasurableSpace Ω']
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'}
    (h : HasSameFiniteDimLaws X P Y P') :
    IsEuclideanInvariant X P ↔ IsEuclideanInvariant Y P' := by
  simp only [isEuclideanInvariant_iff_stationary_and_timeSymmetric,
    h.isStationary_congr, h.isTimeSymmetric_congr]

private lemma HasSameFiniteDimLaws.isMixing_mp {Ω' : Type*} [MeasurableSpace Ω']
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'}
    (h : HasSameFiniteDimLaws X P Y P') (hX : ∀ t, Measurable (X t))
    (hY : ∀ t, Measurable (Y t)) (hM : IsMixing X P) : IsMixing Y P' := by
  intro p q t s f g hf hfb hg hgb
  refine (hM p q t s f g hf hfb hg hgb).congr fun τ ↦ ?_
  let φ : (Fin (p + q) → ℝ) → ℝ := fun z ↦
    f (fun i ↦ z (Fin.castAdd q i)) * g (fun j ↦ z (Fin.natAdd p j))
  have hφ : Measurable φ :=
    (hf.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)).mul
      (hg.comp (Measurable.of_eval fun j ↦ measurable_pi_apply _))
  have hpX (ω : Ω) : f (fun i ↦ X (t i) ω) * g (fun j ↦ X (s j + τ) ω) =
      φ (Fin.append (fun i ↦ X (t i) ω) (fun j ↦ X (s j + τ) ω)) := by
    dsimp [φ]; congr 1
    · congr 1; ext i; rw [Fin.append_left]
    · congr 1; ext j; rw [Fin.append_right]
  have hpY (ω' : Ω') : f (fun i ↦ Y (t i) ω') * g (fun j ↦ Y (s j + τ) ω') =
      φ (Fin.append (fun i ↦ Y (t i) ω') (fun j ↦ Y (s j + τ) ω')) := by
    dsimp [φ]; congr 1
    · congr 1; ext i; rw [Fin.append_left]
    · congr 1; ext j; rw [Fin.append_right]
  rw [show (fun ω ↦ f (fun i ↦ X (t i) ω) * g (fun j ↦ X (s j + τ) ω)) =
      fun ω ↦ φ (Fin.append (fun i ↦ X (t i) ω) (fun j ↦ X (s j + τ) ω)) from funext hpX,
    show (fun ω' ↦ f (fun i ↦ Y (t i) ω') * g (fun j ↦ Y (s j + τ) ω')) =
      fun ω' ↦ φ (Fin.append (fun i ↦ Y (t i) ω') (fun j ↦ Y (s j + τ) ω')) from funext hpY,
    h.integral_append hX hY t (fun j ↦ s j + τ) hφ,
    h.integral_comp hX hY t hf, h.integral_comp hX hY (fun j ↦ s j + τ) hg]

/-- `IsMixing` is invariant under `HasSameFiniteDimLaws` for measurable processes. -/
theorem HasSameFiniteDimLaws.isMixing_congr {Ω' : Type*} [MeasurableSpace Ω']
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'}
    (h : HasSameFiniteDimLaws X P Y P') (hX : ∀ t : ℝ, Measurable (X t))
    (hY : ∀ t : ℝ, Measurable (Y t)) : IsMixing X P ↔ IsMixing Y P' :=
  ⟨h.isMixing_mp hX hY, h.symm.isMixing_mp hY hX⟩

private lemma HasSameFiniteDimLaws.hasTwoPointClusterDecomposition_mp {Ω' : Type*}
    [MeasurableSpace Ω'] {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'}
    (h : HasSameFiniteDimLaws X P Y P') (hX : ∀ t, Measurable (X t))
    (hY : ∀ t, Measurable (Y t)) (hC : HasTwoPointClusterDecomposition X P) :
    HasTwoPointClusterDecomposition Y P' := by
  intro t₀ s₀
  refine (hC t₀ s₀).congr fun τ ↦ ?_
  have hsch := h.schwinger_eq hX hY ![t₀ + τ, s₀]
  have h1 := h.integral_comp hX hY (fun _ : Fin 1 ↦ t₀ + τ) (measurable_pi_apply 0)
  have h2 := h.integral_comp hX hY (fun _ : Fin 1 ↦ s₀) (measurable_pi_apply 0)
  simpa only [hsch] using congrArg₂ (fun a b ↦ schwinger Y P' ![t₀ + τ, s₀] - a * b) h1 h2

/-- `HasTwoPointClusterDecomposition` is invariant under `HasSameFiniteDimLaws` for measurable
processes. -/
theorem HasSameFiniteDimLaws.hasTwoPointClusterDecomposition_congr {Ω' : Type*}
    [MeasurableSpace Ω'] {X : ℝ → Ω → ℝ} {P : Measure Ω} {Y : ℝ → Ω' → ℝ} {P' : Measure Ω'}
    (h : HasSameFiniteDimLaws X P Y P') (hX : ∀ t : ℝ, Measurable (X t))
    (hY : ∀ t : ℝ, Measurable (Y t)) :
    HasTwoPointClusterDecomposition X P ↔ HasTwoPointClusterDecomposition Y P' :=
  ⟨h.hasTwoPointClusterDecomposition_mp hX hY, h.symm.hasTwoPointClusterDecomposition_mp hY hX⟩

/-- Osterwalder–Schrader quantum mechanical model (`OS-QM`): a minimal quantum mechanical model
(`(P1)`, `(P2)`) satisfying Euclidean invariance (`(E1)`), mixing / cluster decomposition
(`(E3)`), and reflection positivity (`(E4)`), with `(E0)` and `(E2)` automatic in 1D
(Section 3.1). -/
def IsOSQuantumModel (X : ℝ → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsMQM X P ∧ IsEuclideanInvariant X P ∧ IsMixing X P ∧ IsReflectionPositive X P

/-- Definitional unfolding of `IsOSQuantumModel`. -/
theorem isOSQuantumModel_def (X : ℝ → Ω → ℝ) (P : Measure Ω) : IsOSQuantumModel X P =
    (IsMQM X P ∧ IsEuclideanInvariant X P ∧ IsMixing X P ∧ IsReflectionPositive X P) := rfl

/-- Characterization of `IsOSQuantumModel`. -/
@[simp, grind =] theorem isOSQuantumModel_iff {X : ℝ → Ω → ℝ} {P : Measure Ω} :
    IsOSQuantumModel X P ↔
      IsMQM X P ∧ IsEuclideanInvariant X P ∧ IsMixing X P ∧ IsReflectionPositive X P := Iff.rfl

/-- Every `IsOSQuantumModel` is a minimal quantum mechanical model. -/
theorem IsOSQuantumModel.isMQM {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsOSQuantumModel X P) :
    IsMQM X P := h.1
/-- Every `IsOSQuantumModel` is Euclidean invariant (`(E1)`). -/
theorem IsOSQuantumModel.isEuclideanInvariant {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsOSQuantumModel X P) : IsEuclideanInvariant X P := h.2.1
/-- Every `IsOSQuantumModel` is mixing (`(E3)`). -/
theorem IsOSQuantumModel.isMixing {X : ℝ → Ω → ℝ} {P : Measure Ω} (h : IsOSQuantumModel X P) :
    IsMixing X P := h.2.2.1
/-- Every `IsOSQuantumModel` is reflection positive (`(E4)`). -/
theorem IsOSQuantumModel.isReflectionPositive {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsOSQuantumModel X P) : IsReflectionPositive X P := h.2.2.2

/-- Every `IsOSQuantumModel` satisfies two-point cluster decomposition. -/
theorem IsOSQuantumModel.hasTwoPointClusterDecomposition {X : ℝ → Ω → ℝ} {P : Measure Ω}
    (h : IsOSQuantumModel X P) : HasTwoPointClusterDecomposition X P :=
  h.isMQM.hasTwoPointClusterDecomposition_of_isMixing h.isEuclideanInvariant.isStationary h.isMixing

/-- `cosNeuralNetwork` fails reflection positivity at $t_1 = \pi / 2 > 0$, where
$\langle \phi_\theta(\pi / 2) \phi_\theta(-\pi / 2) \rangle = -\frac{1}{2} < 0$. -/
theorem not_isReflectionPositive_cosNeuralNetwork :
    ¬ IsReflectionPositive cosNeuralNetwork.process cosNeuralNetwork.paramMeasure := by
  intro hRP
  let t : Fin 1 → ℝ := fun _ ↦ Real.pi / 2
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ truncInd 1 (x 0)
  have hf_meas : Measurable f := (measurable_truncInd 1).comp (measurable_pi_apply 0)
  have hnonneg := hRP.real_nonneg (t := t) (fun _ ↦ by positivity) hf_meas
    ⟨1, fun x ↦ abs_truncInd_le zero_le_one (x 0)⟩
  have hf_eq : ∀ s θ, f (fun _ : Fin 1 ↦ cosNeuralNetwork.process s θ) =
      cosNeuralNetwork.process s θ := fun s θ ↦ truncInd_eq_self (Real.abs_cos_le_one (s + θ))
  have heq : (∫ θ, f (fun i ↦ cosNeuralNetwork.process (t i) θ) *
      f (fun i ↦ cosNeuralNetwork.process (-t i) θ) ∂cosNeuralNetwork.paramMeasure) = -(1 / 2) := by
    have hpt : (fun ω ↦ f (fun i ↦ cosNeuralNetwork.process (t i) ω) *
        f (fun i ↦ cosNeuralNetwork.process (-t i) ω)) =
        fun ω ↦ cosNeuralNetwork.process (t 0) ω * cosNeuralNetwork.process (-t 0) ω := by
      ext ω; rw [hf_eq (t 0) ω, hf_eq (-t 0) ω]
    rw [hpt, ← schwinger_two_eq, schwinger_two_cosNeuralNetwork]
    dsimp [t]; rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, Real.cos_pi]; ring
  linarith

/-- `cosNeuralNetwork` is an `NN-QM` that does not satisfy the Osterwalder–Schrader axioms
(`OS-QM ⊊ MQM`, Figure 1). -/
theorem not_isOSQuantumModel_cosNeuralNetwork :
    ¬ IsOSQuantumModel cosNeuralNetwork.process cosNeuralNetwork.paramMeasure :=
  fun h ↦ not_isReflectionPositive_cosNeuralNetwork h.isReflectionPositive

/-- Consistency witness: a deterministic constant process $X_t \equiv c$ under `Measure.dirac ()`
satisfies all Osterwalder–Schrader axioms `IsOSQuantumModel` and temperedness `(E0)`. -/
theorem isOSQuantumModel_const (c : ℝ) :
    IsOSQuantumModel (fun (_ : ℝ) (_ : PUnit) ↦ c) (Measure.dirac PUnit.unit) ∧
      IsTemperedSchwinger (fun (_ : ℝ) (_ : PUnit) ↦ c) (Measure.dirac PUnit.unit) :=
  ⟨⟨⟨inferInstance, fun _ ↦ measurable_const, fun _ ↦ memLp_const c, fun _ ↦ by simp⟩,
    fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ _ ↦ by simp, fun _ _ _ F _ _ ↦
      ⟨‖F (fun _ ↦ c)‖ ^ 2, sq_nonneg _, by
        rw [integral_dirac]; simpa [pow_two] using (Complex.mul_conj' (F (fun _ ↦ c)))⟩⟩,
    IsTemperedSchwinger.of_bdd (fun _ ↦ measurable_const) (M := |c|) (fun _ _ ↦ le_rfl)⟩

end OsterwalderSchrader

end Papers.arxiv_2504_05462
