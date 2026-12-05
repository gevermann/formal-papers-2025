module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Antoine Girard, Thiago
   Alves Lima, "Exploiting Over-Approximation Errors as Preview Information for Nonlinear
   Control", arXiv:2511.03577, https://arxiv.org/abs/2511.03577. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03577.Concretization
public import Papers.arxiv_2511_03577.NonlinearConcretization
public import Papers.arxiv_2511_03577.OverApproximation
public import Papers.arxiv_2511_03577.SystemLevelSynthesis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Numerical Benchmark Systems and End-to-End Concretization Instantiations

Formalization of the two nonlinear constrained control benchmarks from Section VI and
end-to-end joint verification of all hypotheses for input-affine concretization (Theorem 4) and
SLS-synthesized nonlinear contraction concretization (Theorems 5 and 7).

## Main declarations

* `Papers.«arxiv-2511.03577».inputAffineContDynamics`: Continuous-time dynamics `(26)` of
  Section VI.1.
* `Papers.«arxiv-2511.03577».inputAffineStateSet`, `Papers.«arxiv-2511.03577».inputAffineInputSet`:
  State and input constraint boxes $\mathcal{X} = [0, 1] \times [-0.5, 0.5]$ and
  $\mathcal{U} = [-1, 1]$.
* `Papers.«arxiv-2511.03577».inputAffineInputSet_isPolytope`,
  `Papers.«arxiv-2511.03577».inputAffineInputSet_eq_halfspacePolyhedron`: Polytope and
  halfspace-polyhedron representations of $\mathcal{U} = [-1, 1]$.
* `Papers.«arxiv-2511.03577».inputAffineEuler_isInputAffineDynamics`: Input-affine structure of
  the forward-Euler discretization with $\kappa = 0.1$.
* `Papers.«arxiv-2511.03577».inputAffineCont_component0_lipschitz`,
  `Papers.«arxiv-2511.03577».inputAffineCont_component1_lipschitz`: Verification of the
  componentwise Lipschitz bounds $L_{f_{\mathrm{cont},1}} = 2$ and $L_{f_{\mathrm{cont},2}} = 5$.
* `Papers.«arxiv-2511.03577».inputAffine_example_concretization`: End-to-end concretization
  solvability for error-affine informed policies on Benchmark 1.
* `Papers.«arxiv-2511.03577».nonlinearContDynamics`: Continuous-time dynamics `(27)` of
  Section VI.2.
* `Papers.«arxiv-2511.03577».nonlinearStateSet`, `Papers.«arxiv-2511.03577».nonlinearInputSet`:
  State and input constraint boxes $\mathcal{X} = [-3.14, 3.14 + 3.14/12] \times [-2, 2]$ and
  $\mathcal{U} = [-3.14/2, 3.14/2]$.
* `Papers.«arxiv-2511.03577».nonlinearCont_component0_lipschitz`,
  `Papers.«arxiv-2511.03577».nonlinearCont_component1_lipschitz`,
  `Papers.«arxiv-2511.03577».nonlinearEuler_input_lipschitz`: Verification of
  $L_{f_{\mathrm{cont},1}} = 1$, $L_{f_{\mathrm{cont},2}} = 5$, and $L_{f(x, \cdot)} \le 2$.
* `Papers.«arxiv-2511.03577».nonlinear_example_sls_concretization`: End-to-end SLS
  small-gain contractivity and unique Picard-convergent concretization on Benchmark 2.

## Source correspondence

* Equations `(24)`–`(27)` (`\label{eq:Euler}`, `\label{eq:inputAffineExperiment}`,
  `\label{eq:nonlinearExperiment}`), Section VI (`main.tex:432-476`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_03577

open Matrix Set Filter
open scoped Matrix.Norms.Operator NNReal Topology

section InputAffineBenchmark

/-- Continuous-time input-affine dynamics `(26)` (`\label{eq:inputAffineExperiment}`):
$\dot{x}_1 = x_2 + 0.5 x_1^2$, $\dot{x}_2 = 0.75 x_1^2 + 2 x_2^3 + \cos(x_2) u$. -/
@[expose] def inputAffineContDynamics (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![x 1 + (1 / 2 : ℝ) * (x 0) ^ 2,
    (3 / 4 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 3 + Real.cos (x 1) * u 0]

@[simp]
theorem inputAffineContDynamics_apply (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    inputAffineContDynamics x u =
      ![x 1 + (1 / 2 : ℝ) * (x 0) ^ 2,
        (3 / 4 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 3 + Real.cos (x 1) * u 0] :=
  rfl

/-- State constraint set $\mathcal{X} = [0, 1] \times [-0.5, 0.5]$ for Benchmark 1. -/
def inputAffineStateSet : Set (Fin 2 → ℝ) :=
  { x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) }

/-- Input constraint set $\mathcal{U} = [-1, 1]$ for Benchmark 1. -/
def inputAffineInputSet : Set (Fin 1 → ℝ) :=
  { u | u 0 ∈ Set.Icc (-1 : ℝ) 1 }

@[simp]
theorem mem_inputAffineStateSet_iff {x : Fin 2 → ℝ} :
    x ∈ inputAffineStateSet ↔
      x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
  Iff.rfl

@[simp]
theorem mem_inputAffineInputSet_iff {u : Fin 1 → ℝ} :
    u ∈ inputAffineInputSet ↔ u 0 ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

theorem inputAffineInputSet_isCompact : IsCompact inputAffineInputSet :=
  (Homeomorph.funUnique (Fin 1) ℝ).isCompact_preimage.mpr isCompact_Icc

theorem inputAffineInputSet_convex : Convex ℝ inputAffineInputSet :=
  (convex_Icc (-1 : ℝ) 1).linear_preimage (@LinearMap.proj ℝ (Fin 1) _ (fun _ ↦ ℝ) _ _ 0)

theorem inputAffineInputSet_nonempty : inputAffineInputSet.Nonempty := by
  refine ⟨fun _ ↦ 0, mem_inputAffineInputSet_iff.mpr ?_⟩
  norm_num

private theorem inputAffineInputSet_eq_segment :
    inputAffineInputSet = segment ℝ (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  ext u
  rw [mem_inputAffineInputSet_iff, Set.mem_Icc, segment_eq_image]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨(u 0 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    ext i
    fin_cases i
    simp
    ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith

/-- Benchmark 1's input set $\mathcal{U} = [-1, 1]$ is a convex polytope
(`Convex.IsPolytope`). -/
theorem inputAffineInputSet_isPolytope : Convex.IsPolytope inputAffineInputSet := by
  rw [inputAffineInputSet_eq_segment]
  exact Convex.isPolytope_segment _ _

/-- Benchmark 1's input set $\mathcal{U} = [-1, 1]$ equals the halfspace polyhedron
$\{ u \in \mathbb{R}^1 \mid [1; -1] u \le [1; 1] \}$ (`main.tex:454`). -/
theorem inputAffineInputSet_eq_halfspacePolyhedron :
    inputAffineInputSet = (Matrix.of ![![(1 : ℝ)], ![-1]]).halfspacePolyhedron ![1, 1] := by
  ext u
  rw [mem_inputAffineInputSet_iff, Set.mem_Icc, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  constructor
  · rintro ⟨hlo, hhi⟩ i
    fin_cases i <;> simp [mulVec, dotProduct] <;> linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp [mulVec, dotProduct] at h0 h1
    exact ⟨by linarith, by linarith⟩

/-- Forward-Euler discretization $f(x, u) = x + 0.1 f_{\mathrm{cont}}(x, u)$ of `(26)` is
input-affine on $\mathcal{X} \times \mathcal{U}$. -/
theorem inputAffineEuler_isInputAffineDynamics :
    IsInputAffineDynamics
      (fun x u ↦ x + (1 / 10 : ℝ) • inputAffineContDynamics x u)
      (fun x ↦ ![x 0 + (1 / 10 : ℝ) * (x 1 + (1 / 2 : ℝ) * (x 0) ^ 2),
        x 1 + (1 / 10 : ℝ) * ((3 / 4 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 3)])
      (fun x ↦ Matrix.of fun i _ ↦ ![0, (1 / 10 : ℝ) * Real.cos (x 1)] i)
      inputAffineStateSet inputAffineInputSet := by
  rw [isInputAffineDynamics_iff]
  intro x _ u _
  ext i
  fin_cases i
  · simp [inputAffineContDynamics_apply, mulVec, dotProduct, mul_add]
  · simp [inputAffineContDynamics_apply, mulVec, dotProduct, mul_add]
    ring

/-- First component of `(26)` satisfies the $\ell^\infty$-Lipschitz bound
$L_{f_{\mathrm{cont},1}} = 2$ on $\mathcal{X} \times \mathcal{U}$. -/
theorem inputAffineCont_component0_lipschitz
    {x x' : Fin 2 → ℝ} (hx : x ∈ inputAffineStateSet) (hx' : x' ∈ inputAffineStateSet)
    (u u' : Fin 1 → ℝ) :
    |inputAffineContDynamics x u 0 - inputAffineContDynamics x' u' 0| ≤
      2 * max ‖x - x'‖ ‖u - u'‖ := by
  rcases mem_inputAffineStateSet_iff.mp hx with ⟨⟨hx0_lo, hx0_hi⟩, _⟩
  rcases mem_inputAffineStateSet_iff.mp hx' with ⟨⟨hx'0_lo, hx'0_hi⟩, _⟩
  have hrew :
      inputAffineContDynamics x u 0 - inputAffineContDynamics x' u' 0 =
        (x 1 - x' 1) + (1 / 2 : ℝ) * (x 0 + x' 0) * (x 0 - x' 0) := by
    simp only [inputAffineContDynamics, Matrix.cons_val_zero]
    ring
  rw [hrew]
  have hd0 : |x 0 - x' 0| ≤ max ‖x - x'‖ ‖u - u'‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - x') 0)).trans (le_max_left _ _)
  have hd1 : |x 1 - x' 1| ≤ max ‖x - x'‖ ‖u - u'‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - x') 1)).trans (le_max_left _ _)
  have hsum : |(1 / 2 : ℝ) * (x 0 + x' 0)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    |(x 1 - x' 1) + (1 / 2 : ℝ) * (x 0 + x' 0) * (x 0 - x' 0)|
      ≤ |x 1 - x' 1| + |(1 / 2 : ℝ) * (x 0 + x' 0) * (x 0 - x' 0)| := abs_add_le _ _
    _ = |x 1 - x' 1| + |(1 / 2 : ℝ) * (x 0 + x' 0)| * |x 0 - x' 0| := by rw [abs_mul]
    _ ≤ max ‖x - x'‖ ‖u - u'‖ + 1 * max ‖x - x'‖ ‖u - u'‖ := by gcongr
    _ = 2 * max ‖x - x'‖ ‖u - u'‖ := by ring

/-- Second component of `(26)` satisfies the $\ell^\infty$-Lipschitz bound
$L_{f_{\mathrm{cont},2}} = 5$ on $\mathcal{X} \times \mathcal{U}$. -/
theorem inputAffineCont_component1_lipschitz
    {x x' : Fin 2 → ℝ} (hx : x ∈ inputAffineStateSet) (hx' : x' ∈ inputAffineStateSet)
    {u u' : Fin 1 → ℝ} (hu : u ∈ inputAffineInputSet) :
    |inputAffineContDynamics x u 1 - inputAffineContDynamics x' u' 1| ≤
      5 * max ‖x - x'‖ ‖u - u'‖ := by
  rcases mem_inputAffineStateSet_iff.mp hx with ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩
  rcases mem_inputAffineStateSet_iff.mp hx' with ⟨⟨hx'0_lo, hx'0_hi⟩, ⟨hx'1_lo, hx'1_hi⟩⟩
  rcases mem_inputAffineInputSet_iff.mp hu with ⟨hu0_lo, hu0_hi⟩
  have hrew :
      inputAffineContDynamics x u 1 - inputAffineContDynamics x' u' 1 =
        (3 / 4 : ℝ) * (x 0 + x' 0) * (x 0 - x' 0) +
          2 * ((x 1) ^ 2 + x 1 * x' 1 + (x' 1) ^ 2) * (x 1 - x' 1) +
          (Real.cos (x 1) - Real.cos (x' 1)) * u 0 +
          Real.cos (x' 1) * (u 0 - u' 0) := by
    simp only [inputAffineContDynamics, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  rw [hrew]
  have hd0 : |x 0 - x' 0| ≤ max ‖x - x'‖ ‖u - u'‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - x') 0)).trans (le_max_left _ _)
  have hd1 : |x 1 - x' 1| ≤ max ‖x - x'‖ ‖u - u'‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - x') 1)).trans (le_max_left _ _)
  have hdu : |u 0 - u' 0| ≤ max ‖x - x'‖ ‖u - u'‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (u - u') 0)).trans (le_max_right _ _)
  have hc1 : |(3 / 4 : ℝ) * (x 0 + x' 0)| ≤ 3 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hc2 : |2 * ((x 1) ^ 2 + x 1 * x' 1 + (x' 1) ^ 2)| ≤ 3 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hc3 : |u 0| ≤ 1 := abs_le.mpr ⟨hu0_lo, hu0_hi⟩
  have hc4 : |Real.cos (x' 1)| ≤ 1 := Real.abs_cos_le_one _
  have hcos : |Real.cos (x 1) - Real.cos (x' 1)| ≤ max ‖x - x'‖ ‖u - u'‖ :=
    (Real.abs_cos_sub_cos_le _ _).trans hd1
  calc
    |(3 / 4 : ℝ) * (x 0 + x' 0) * (x 0 - x' 0) +
        2 * ((x 1) ^ 2 + x 1 * x' 1 + (x' 1) ^ 2) * (x 1 - x' 1) +
        (Real.cos (x 1) - Real.cos (x' 1)) * u 0 +
        Real.cos (x' 1) * (u 0 - u' 0)|
      ≤ |(3 / 4 : ℝ) * (x 0 + x' 0) * (x 0 - x' 0) +
          2 * ((x 1) ^ 2 + x 1 * x' 1 + (x' 1) ^ 2) * (x 1 - x' 1) +
          (Real.cos (x 1) - Real.cos (x' 1)) * u 0| +
          |Real.cos (x' 1) * (u 0 - u' 0)| := abs_add_le _ _
    _ ≤ |(3 / 4 : ℝ) * (x 0 + x' 0) * (x 0 - x' 0) +
          2 * ((x 1) ^ 2 + x 1 * x' 1 + (x' 1) ^ 2) * (x 1 - x' 1)| +
          |(Real.cos (x 1) - Real.cos (x' 1)) * u 0| +
          |Real.cos (x' 1) * (u 0 - u' 0)| := by gcongr; exact abs_add_le _ _
    _ ≤ |(3 / 4 : ℝ) * (x 0 + x' 0) * (x 0 - x' 0)| +
          |2 * ((x 1) ^ 2 + x 1 * x' 1 + (x' 1) ^ 2) * (x 1 - x' 1)| +
          |(Real.cos (x 1) - Real.cos (x' 1)) * u 0| +
          |Real.cos (x' 1) * (u 0 - u' 0)| := by gcongr; exact abs_add_le _ _
    _ = |(3 / 4 : ℝ) * (x 0 + x' 0)| * |x 0 - x' 0| +
          |2 * ((x 1) ^ 2 + x 1 * x' 1 + (x' 1) ^ 2)| * |x 1 - x' 1| +
          |Real.cos (x 1) - Real.cos (x' 1)| * |u 0| +
          |Real.cos (x' 1)| * |u 0 - u' 0| := by simp only [abs_mul]
    _ ≤ (3 / 2) * max ‖x - x'‖ ‖u - u'‖ +
          (3 / 2) * max ‖x - x'‖ ‖u - u'‖ +
          max ‖x - x'‖ ‖u - u'‖ * 1 +
          1 * max ‖x - x'‖ ‖u - u'‖ := by gcongr
    _ = 5 * max ‖x - x'‖ ‖u - u'‖ := by ring

/-- End-to-end instantiation of Theorem 4 on Benchmark 1: any error-affine informed policy
synthesized for an input-affine over-approximation of the Euler discretization of `(26)` is
concretizable at every state $x \in [0, 1] \times [-0.5, 0.5]$. -/
theorem inputAffine_example_concretization
    {fhax : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {fhau : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ}
    {π : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 1 → ℝ)}
    {πx : (Fin 2 → ℝ) → (Fin 1 → ℝ)}
    {πe : (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ}
    {E : Set (Fin 2 → ℝ)}
    (hE : IsOverApproxErrorSet
      (fun x u ↦ x + (1 / 10 : ℝ) • inputAffineContDynamics x u)
      (fun x u ↦ fhax x + fhau x *ᵥ u)
      inputAffineStateSet inputAffineInputSet E)
    (hπ : IsInformedPolicy π inputAffineStateSet E inputAffineInputSet)
    (hπ_aff : IsErrorAffinePolicy π πx πe inputAffineStateSet E)
    {x : Fin 2 → ℝ} (hx : x ∈ inputAffineStateSet) :
    ∃ u, affineConcretizationEq
      (fun y ↦ ![y 0 + (1 / 10 : ℝ) * (y 1 + (1 / 2 : ℝ) * (y 0) ^ 2),
        y 1 + (1 / 10 : ℝ) * ((3 / 4 : ℝ) * (y 0) ^ 2 + 2 * (y 1) ^ 3)])
      fhax
      (fun y ↦ Matrix.of fun i _ ↦ ![0, (1 / 10 : ℝ) * Real.cos (y 1)] i)
      fhau πx πe inputAffineInputSet x u :=
  thm_affine_concretization hE hπ inputAffineEuler_isInputAffineDynamics
    (isInputAffineDynamics_iff.mpr fun _ _ _ _ ↦ rfl) hπ_aff
    inputAffineInputSet_isCompact inputAffineInputSet_convex inputAffineInputSet_nonempty hx

end InputAffineBenchmark

section NonlinearBenchmark

/-- Continuous-time nonlinear dynamics `(27)` (`\label{eq:nonlinearExperiment}`):
$\dot{x}_1 = x_2$, $\dot{x}_2 = -\sin(x_1) + 0.5 x_2^2 + 2\sin(u)$. -/
@[expose] def nonlinearContDynamics (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -Real.sin (x 0) + (1 / 2 : ℝ) * (x 1) ^ 2 + 2 * Real.sin (u 0)]

@[simp]
theorem nonlinearContDynamics_apply (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    nonlinearContDynamics x u =
      ![x 1, -Real.sin (x 0) + (1 / 2 : ℝ) * (x 1) ^ 2 + 2 * Real.sin (u 0)] :=
  rfl

/-- State constraint set $\mathcal{X} = [-3.14, 3.14 + 3.14/12] \times [-2, 2]$ for
Benchmark 2. -/
def nonlinearStateSet : Set (Fin 2 → ℝ) :=
  { x | x 0 ∈ Set.Icc (-3.14 : ℝ) (3.14 + 3.14 / 12) ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2 }

/-- Input constraint set $\mathcal{U} = [-3.14 / 2, 3.14 / 2]$ for Benchmark 2. -/
def nonlinearInputSet : Set (Fin 1 → ℝ) :=
  { u | u 0 ∈ Set.Icc (-3.14 / 2 : ℝ) (3.14 / 2) }

@[simp]
theorem mem_nonlinearStateSet_iff {x : Fin 2 → ℝ} :
    x ∈ nonlinearStateSet ↔
      x 0 ∈ Set.Icc (-3.14 : ℝ) (3.14 + 3.14 / 12) ∧ x 1 ∈ Set.Icc (-2 : ℝ) 2 :=
  Iff.rfl

@[simp]
theorem mem_nonlinearInputSet_iff {u : Fin 1 → ℝ} :
    u ∈ nonlinearInputSet ↔ u 0 ∈ Set.Icc (-3.14 / 2 : ℝ) (3.14 / 2) :=
  Iff.rfl

theorem nonlinearInputSet_isComplete : IsComplete nonlinearInputSet :=
  ((Homeomorph.funUnique (Fin 1) ℝ).isClosed_preimage.mpr isClosed_Icc).isComplete

theorem nonlinearInputSet_nonempty : nonlinearInputSet.Nonempty := by
  refine ⟨fun _ ↦ 0, mem_nonlinearInputSet_iff.mpr ?_⟩
  norm_num

/-- First component of `(27)` satisfies $L_{f_{\mathrm{cont},1}} = 1$. -/
theorem nonlinearCont_component0_lipschitz
    (x x' : Fin 2 → ℝ) (u u' : Fin 1 → ℝ) :
    |nonlinearContDynamics x u 0 - nonlinearContDynamics x' u' 0| ≤
      1 * max ‖x - x'‖ ‖u - u'‖ := by
  simp only [nonlinearContDynamics, Matrix.cons_val_zero, one_mul]
  exact ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - x') 1)).trans (le_max_left _ _)

/-- Second component of `(27)` satisfies $L_{f_{\mathrm{cont},2}} = 5$ on
$\mathcal{X} \times \mathcal{U}$. -/
theorem nonlinearCont_component1_lipschitz
    {x x' : Fin 2 → ℝ} (hx : x ∈ nonlinearStateSet) (hx' : x' ∈ nonlinearStateSet)
    (u u' : Fin 1 → ℝ) :
    |nonlinearContDynamics x u 1 - nonlinearContDynamics x' u' 1| ≤
      5 * max ‖x - x'‖ ‖u - u'‖ := by
  rcases mem_nonlinearStateSet_iff.mp hx with ⟨_, ⟨hx1_lo, hx1_hi⟩⟩
  rcases mem_nonlinearStateSet_iff.mp hx' with ⟨_, ⟨hx'1_lo, hx'1_hi⟩⟩
  have hrew :
      nonlinearContDynamics x u 1 - nonlinearContDynamics x' u' 1 =
        (Real.sin (x' 0) - Real.sin (x 0)) +
          (1 / 2 : ℝ) * (x 1 + x' 1) * (x 1 - x' 1) +
          2 * (Real.sin (u 0) - Real.sin (u' 0)) := by
    simp only [nonlinearContDynamics, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  rw [hrew]
  have hd0 : |x 0 - x' 0| ≤ max ‖x - x'‖ ‖u - u'‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - x') 0)).trans (le_max_left _ _)
  have hd1 : |x 1 - x' 1| ≤ max ‖x - x'‖ ‖u - u'‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - x') 1)).trans (le_max_left _ _)
  have hdu : |u 0 - u' 0| ≤ max ‖x - x'‖ ‖u - u'‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (u - u') 0)).trans (le_max_right _ _)
  have hsin0 : |Real.sin (x' 0) - Real.sin (x 0)| ≤ max ‖x - x'‖ ‖u - u'‖ := by
    rw [abs_sub_comm]
    exact (Real.abs_sin_sub_sin_le _ _).trans hd0
  have hc1 : |(1 / 2 : ℝ) * (x 1 + x' 1)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hsinu : |Real.sin (u 0) - Real.sin (u' 0)| ≤ max ‖x - x'‖ ‖u - u'‖ :=
    (Real.abs_sin_sub_sin_le _ _).trans hdu
  calc
    |(Real.sin (x' 0) - Real.sin (x 0)) +
        (1 / 2 : ℝ) * (x 1 + x' 1) * (x 1 - x' 1) +
        2 * (Real.sin (u 0) - Real.sin (u' 0))|
      ≤ |(Real.sin (x' 0) - Real.sin (x 0)) +
          (1 / 2 : ℝ) * (x 1 + x' 1) * (x 1 - x' 1)| +
          |2 * (Real.sin (u 0) - Real.sin (u' 0))| := abs_add_le _ _
    _ ≤ |Real.sin (x' 0) - Real.sin (x 0)| +
          |(1 / 2 : ℝ) * (x 1 + x' 1) * (x 1 - x' 1)| +
          |2 * (Real.sin (u 0) - Real.sin (u' 0))| := by gcongr; exact abs_add_le _ _
    _ = |Real.sin (x' 0) - Real.sin (x 0)| +
          |(1 / 2 : ℝ) * (x 1 + x' 1)| * |x 1 - x' 1| +
          2 * |Real.sin (u 0) - Real.sin (u' 0)| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ max ‖x - x'‖ ‖u - u'‖ +
          2 * max ‖x - x'‖ ‖u - u'‖ +
          2 * max ‖x - x'‖ ‖u - u'‖ := by gcongr
    _ = 5 * max ‖x - x'‖ ‖u - u'‖ := by ring

/-- Forward-Euler discretization $f(x, u) = x + 0.1 f_{\mathrm{cont}}(x, u)$ of `(27)` is
$2$-Lipschitz in $u$ (`main.tex:475`). -/
theorem nonlinearEuler_input_lipschitz (x : Fin 2 → ℝ) :
    LipschitzWith 2
      (fun u : Fin 1 → ℝ ↦ x + (1 / 10 : ℝ) • nonlinearContDynamics x u) := by
  refine LipschitzWith.of_dist_le_mul fun u u' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · simp [nonlinearContDynamics_apply]
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      nonlinearContDynamics, Real.norm_eq_abs, NNReal.coe_ofNat]
    change |x 1 + (1 / 10 : ℝ) * (-Real.sin (x 0) + (1 / 2 : ℝ) * (x 1) ^ 2 + 2 * Real.sin (u 0)) -
        (x 1 + (1 / 10 : ℝ) * (-Real.sin (x 0) + (1 / 2 : ℝ) * (x 1) ^ 2 + 2 * Real.sin (u' 0)))| ≤
      2 * ‖u - u'‖
    have hrew :
        x 1 + (1 / 10 : ℝ) * (-Real.sin (x 0) + (1 / 2 : ℝ) * (x 1) ^ 2 + 2 * Real.sin (u 0)) -
          (x 1 + (1 / 10 : ℝ) * (-Real.sin (x 0) + (1 / 2 : ℝ) * (x 1) ^ 2 + 2 * Real.sin (u' 0))) =
        (1 / 5 : ℝ) * (Real.sin (u 0) - Real.sin (u' 0)) := by
      ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
    have hdu : |u 0 - u' 0| ≤ ‖u - u'‖ :=
      (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (u - u') 0)
    have hsin : |Real.sin (u 0) - Real.sin (u' 0)| ≤ ‖u - u'‖ :=
      (Real.abs_sin_sub_sin_le _ _).trans hdu
    have hu_nn : 0 ≤ ‖u - u'‖ := norm_nonneg _
    linarith

/-- End-to-end instantiation of Theorems 5 and 7 on Benchmark 2: when an SLS response pair
$(\Phi^{\mathrm{z}}, \Phi^{\mathrm{u}})$ satisfies the small-gain bound
$\|(\Phi_{(t,t)}^{\mathrm{u}})_{:, n_x+1:2n_x}\| (2 + \|B\|) < 1$, the resulting stage policy
$u_t(\bar{e}_t) = u_{\mathrm{base}} + K_{(t,t)}^{\mathrm{e}} \bar{e}_t$ admits a unique
concretization solution on $\mathcal{U} = [-3.14/2, 3.14/2]$ and global Picard convergence. -/
theorem nonlinear_example_sls_concretization {T : ℕ}
    {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin 1) ℝ}
    {PhiZ : Matrix (Fin (T + 1) × (Fin 2 ⊕ Fin 2)) (Fin (T + 1) × (Fin 2 ⊕ Fin 2)) ℝ}
    {PhiU : Matrix (Fin (T + 1) × Fin 1) (Fin (T + 1) × (Fin 2 ⊕ Fin 2)) ℝ}
    (hsls : IsSlsResponsePair T A B PhiZ PhiU) (t : Fin (T + 1))
    {E : Set (Fin 2 → ℝ)} {uBase : Fin 1 → ℝ}
    (hE : IsOverApproxErrorSet
      (fun x u ↦ x + (1 / 10 : ℝ) • nonlinearContDynamics x u)
      (fun x u ↦ A *ᵥ x + B *ᵥ u)
      nonlinearStateSet nonlinearInputSet E)
    (hπ : IsInformedPolicy
      (fun _ ebar ↦ uBase + errorGainColumns (horizonBlock (PhiU * PhiZ⁻¹) t t) *ᵥ ebar)
      nonlinearStateSet E nonlinearInputSet)
    (hsmall : ‖errorGainColumns (horizonBlock PhiU t t)‖ * (2 + ‖B‖) < 1)
    {x : Fin 2 → ℝ} (hx : x ∈ nonlinearStateSet) :
    let π := fun (_ : Fin 2 → ℝ) (ebar : Fin 2 → ℝ) ↦
      uBase + errorGainColumns (horizonBlock (PhiU * PhiZ⁻¹) t t) *ᵥ ebar
    ∃ ustar, IsConcretizationSolution
        (fun y u ↦ y + (1 / 10 : ℝ) • nonlinearContDynamics y u)
        (fun y u ↦ A *ᵥ y + B *ᵥ u) π nonlinearInputSet x ustar ∧
      (∀ u, IsConcretizationSolution
        (fun y u ↦ y + (1 / 10 : ℝ) • nonlinearContDynamics y u)
        (fun y u ↦ A *ᵥ y + B *ᵥ u) π nonlinearInputSet x u → u = ustar) ∧
      ∀ u₀ ∈ nonlinearInputSet, Tendsto
        (fun k ↦ (concretizationMap
          (fun y u ↦ y + (1 / 10 : ℝ) • nonlinearContDynamics y u)
          (fun y u ↦ A *ᵥ y + B *ᵥ u) π x)^[k] u₀)
        atTop (𝓝 ustar) := by
  dsimp only
  set Ke := errorGainColumns (horizonBlock (PhiU * PhiZ⁻¹) t t)
  have hKe_eq : Ke = errorGainColumns (horizonBlock PhiU t t) := thm_sls_contractivity hsls t
  have hLπ : LipschitzOnWith ‖Ke‖₊ (fun ebar ↦ uBase + Ke *ᵥ ebar) E :=
    (lipschitzWith_stage_errorFeedback uBase Ke).lipschitzOnWith
  have hLf : LipschitzOnWith 2
      (fun u ↦ x + (1 / 10 : ℝ) • nonlinearContDynamics x u) nonlinearInputSet :=
    (nonlinearEuler_input_lipschitz x).lipschitzOnWith
  have hLfhat : LipschitzOnWith ‖B‖₊ (fun u ↦ A *ᵥ x + B *ᵥ u) nonlinearInputSet :=
    (lipschitzWith_stage_errorFeedback (A *ᵥ x) B).lipschitzOnWith
  have hsmall_nn : ‖Ke‖₊ * (2 + ‖B‖₊) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_add, coe_nnNorm, coe_nnNorm,
      NNReal.coe_ofNat, NNReal.coe_one, hKe_eq]
    exact hsmall
  have hcontr := contractingWith_concretizationMap_of_sum_lipschitz
    hE hπ hx hLπ hLf hLfhat hsmall_nn
  exact thm_concretization_nonlinear hE hπ
    nonlinearInputSet_isComplete nonlinearInputSet_nonempty hx hcontr

end NonlinearBenchmark

end Papers.arxiv_2511_03577
