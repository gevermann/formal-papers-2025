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

public import Papers.arxiv_2511_03577.Examples

/-!
# Non-Degenerate Joint-Hypothesis Witnesses for Informed Policy Concretization

Unconditional, non-degenerate constructive instantiations of the main theorems on genuine
constrained nonlinear control systems with nontrivial error-dependent informed policies:

* `Papers.«arxiv-2511.03577».inputAffine_example_nontrivial_witness`: Joint verification on
  Benchmark 1 (`(26)`) of error over-approximation, error-affine informed policy admissibility,
  non-constant input matrix $f_{\mathrm{u}}(x) \ne \hat{f}_{\mathrm{u}}(x)$, LP/polytope
  concretization feasibility (Theorem 4), and closed-loop over-approximation soundness
  (Theorem 1).
* `Papers.«arxiv-2511.03577».sharedInput_nontrivial_witness`: Joint verification of closed-form
  unique concretization under shared input dependency (Theorem 3) for nonlinear dynamics with
  an error-dependent informed policy.
* `Papers.«arxiv-2511.03577».inflatedErrorBox_nontrivial_witness`: Joint verification of dataset
  dispersion and sample-to-domain box inflation (`(15)`–`(16)`, Section IV) for nonlinear
  dynamics.
* `Papers.«arxiv-2511.03577».nonlinear_example_sls_nontrivial_witness`: Joint verification on
  Benchmark 2 (`(27)`) of finite-horizon SLS synthesis and analysis (Theorem 6), nonzero diagonal
  error-feedback block norm equality and small-gain contractivity (Theorem 7), and unique
  Picard-convergent concretization (Theorem 5).

## Source correspondence

* Theorems 1, 3, 4, 5, 6, 7 and Equations `(15)`–`(16)`, `(26)`–`(27)` (`main.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_03577

open Filter Matrix Set
open scoped Matrix.Norms.Operator NNReal Topology

section InputAffineWitness

private theorem inputAffine_witness_overApprox :
    IsOverApproxErrorSet
      (fun x u ↦ x + (1 / 10 : ℝ) • inputAffineContDynamics x u)
      (fun x u ↦ x + (Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 10] i) *ᵥ u)
      inputAffineStateSet inputAffineInputSet
      (axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1)) := by
  rw [isOverApproxErrorSet_iff]
  intro x hx u hu
  rcases mem_inputAffineStateSet_iff.mp hx with ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩
  rcases mem_inputAffineInputSet_iff.mp hu with ⟨hu0_lo, hu0_hi⟩
  rw [mem_axisAlignedBox_iff]
  intro i
  match i with
  | 0 =>
    simp [inputAffineContDynamics_apply, mulVec, dotProduct, Matrix.vecHead]
    constructor <;> nlinarith
  | 1 =>
    simp [inputAffineContDynamics_apply, mulVec, dotProduct, Matrix.vecHead, Matrix.vecTail]
    have hcos_lo : -1 ≤ Real.cos (x 1) := Real.neg_one_le_cos (x 1)
    have hcos_hi : Real.cos (x 1) ≤ 1 := Real.cos_le_one (x 1)
    have hx1_sq : (x 1) ^ 2 ≤ 1 / 4 := by nlinarith
    have hx1_cube_lo : -(1 / 8 : ℝ) ≤ (x 1) ^ 3 := by nlinarith
    have hx1_cube_hi : (x 1) ^ 3 ≤ 1 / 8 := by nlinarith
    constructor <;> nlinarith

private theorem inputAffine_witness_informed :
    IsInformedPolicy
      (fun _ (e : Fin 2 → ℝ) ↦ (0 : Fin 1 → ℝ) +
        (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 4 : ℝ)) *ᵥ e)
      inputAffineStateSet
      (axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1))
      inputAffineInputSet := by
  rw [isInformedPolicy_iff]
  intro _ _ e he
  have he0 := (mem_axisAlignedBox_iff.mp he) 0
  have he1 := (mem_axisAlignedBox_iff.mp he) 1
  rw [mem_inputAffineInputSet_iff, Set.mem_Icc]
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  constructor <;> linarith

/-- Unconditional, non-degenerate joint-hypothesis witness on Benchmark 1 (`(26)`), instantiating
Theorems 1, 2 (dual), and 4 (convex, polytope, and halfspace-polyhedron LP forms) with a nonzero
error-feedback gain $\pi_{\mathrm{e}} \ne 0$ and state-dependent $f_{\mathrm{u}}(x) \ne
\hat{f}_{\mathrm{u}}(x)$. -/
theorem inputAffine_example_nontrivial_witness :
    let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun x u ↦ x + (1 / 10 : ℝ) • inputAffineContDynamics x u
    let fx : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x ↦ ![x 0 + (1 / 10 : ℝ) * (x 1 + (1 / 2 : ℝ) * (x 0) ^ 2),
        x 1 + (1 / 10 : ℝ) * ((3 / 4 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 3)]
    let fu : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ :=
      fun x ↦ Matrix.of fun i _ ↦ ![(0 : ℝ), (1 / 10 : ℝ) * Real.cos (x 1)] i
    let fhax : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ x
    let fhau : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 10] i
    let E : Set (Fin 2 → ℝ) := axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1)
    let πx : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
    let πe : (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
    let π : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 1 → ℝ) :=
      fun x e ↦ πx x + πe x *ᵥ e
    IsOverApproxErrorSet f (fun x u ↦ fhax x + fhau x *ᵥ u)
        inputAffineStateSet inputAffineInputSet E ∧
      IsInformedPolicy π inputAffineStateSet E inputAffineInputSet ∧
      IsErrorAffinePolicy π πx πe inputAffineStateSet E ∧
      πe 0 ≠ 0 ∧
      (∃ x ∈ inputAffineStateSet, fu x ≠ fhau x) ∧
      ∀ x ∈ inputAffineStateSet,
        ∃ u, IsConcretizationSolution f (fun y v ↦ fhax y + fhau y *ᵥ v)
              π inputAffineInputSet x u ∧
            affineConcretizationEq fx fhax fu fhau πx πe inputAffineInputSet x u ∧
            (Matrix.of ![![(1 : ℝ)], ![-1]]) *ᵥ u ≤ ![1, 1] ∧
            f x u ∈ { y | ∃ ebar ∈ E,
              overApproxDynamics (fun y v ↦ fhax y + fhau y *ᵥ v)
                x (π x ebar) ebar = y } := by
  dsimp only
  have hE : IsOverApproxErrorSet
      (fun x u ↦ x + (1 / 10 : ℝ) • inputAffineContDynamics x u)
      (fun x u ↦ x + (Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 10] i) *ᵥ u)
      inputAffineStateSet inputAffineInputSet
      (axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1)) :=
    inputAffine_witness_overApprox
  have hπ : IsInformedPolicy
      (fun _ (e : Fin 2 → ℝ) ↦ (0 : Fin 1 → ℝ) +
        (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 4 : ℝ)) *ᵥ e)
      inputAffineStateSet
      (axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1))
      inputAffineInputSet :=
    inputAffine_witness_informed
  have hπ_aff : IsErrorAffinePolicy
      (fun _ (e : Fin 2 → ℝ) ↦ (0 : Fin 1 → ℝ) +
        (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 4 : ℝ)) *ᵥ e)
      (fun _ ↦ 0)
      (fun _ ↦ Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 4 : ℝ))
      inputAffineStateSet
      (axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1)) :=
    isErrorAffinePolicy_iff.mpr fun _ _ _ _ ↦ rfl
  refine ⟨hE, hπ, hπ_aff, ?_, ?_, fun x hx ↦ ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  · refine ⟨![0, 1 / 2], ?_, ?_⟩
    · rw [mem_inputAffineStateSet_iff]
      constructor
      · simp
      · simp; norm_num
    · intro h
      have h10 := congrFun (congrFun h 1) 0
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h10
      have hcos_lt : Real.cos (1 / 2 : ℝ) < 1 := by
        have hpi : (1 / 2 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
  · obtain ⟨u, hu_aff⟩ := (thm_affine_concretization_polytope hE hπ
      inputAffineEuler_isInputAffineDynamics
      (isInputAffineDynamics_iff.mpr fun _ _ _ _ ↦ rfl) hπ_aff
      inputAffineInputSet_isPolytope inputAffineInputSet_nonempty hx).1
    have hu_sol : IsConcretizationSolution
        (fun y v ↦ y + (1 / 10 : ℝ) • inputAffineContDynamics y v)
        (fun y v ↦ y + (Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 10] i) *ᵥ v)
        (fun _ (e : Fin 2 → ℝ) ↦ (0 : Fin 1 → ℝ) +
          (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 4 : ℝ)) *ᵥ e)
        inputAffineInputSet x u :=
      (affine_concretization_iff hE inputAffineEuler_isInputAffineDynamics
        (isInputAffineDynamics_iff.mpr fun _ _ _ _ ↦ rfl) hπ_aff hx).mpr hu_aff
    have hu_poly : affineConcretizationEq
        (fun y ↦ ![y 0 + (1 / 10 : ℝ) * (y 1 + (1 / 2 : ℝ) * (y 0) ^ 2),
          y 1 + (1 / 10 : ℝ) * ((3 / 4 : ℝ) * (y 0) ^ 2 + 2 * (y 1) ^ 3)])
        (fun y ↦ y)
        (fun y ↦ Matrix.of fun i _ ↦ ![(0 : ℝ), (1 / 10 : ℝ) * Real.cos (y 1)] i)
        (fun _ ↦ Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 10] i)
        (fun _ ↦ 0)
        (fun _ ↦ Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 4 : ℝ))
        ((Matrix.of ![![(1 : ℝ)], ![-1]]).halfspacePolyhedron ![1, 1]) x u := by
      rwa [← inputAffineInputSet_eq_halfspacePolyhedron]
    have hlp := (thm_affine_concretization_polyhedron.mp hu_poly).1
    exact ⟨u, hu_sol, hu_aff, hlp, thm_overapproximation hE hx hu_sol⟩

end InputAffineWitness

section SharedInputAndDispersionWitnesses

/-- Unconditional, non-degenerate joint-hypothesis witness for Theorem 3 (`thm_constant` and
`thm_constant_explicit`) on a nonlinear system with shared input channel and an error-dependent
informed policy. -/
theorem sharedInput_nontrivial_witness :
    let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun x u ↦ ![x 1 + (1 / 2 : ℝ) * (x 0) ^ 2, u 0]
    let fhat : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun x u ↦ ![x 1, u 0]
    let fx : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x ↦ ![x 1 + (1 / 2 : ℝ) * (x 0) ^ 2, 0]
    let fhax : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x ↦ ![x 1, 0]
    let fxu : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun _ u ↦ ![0, u 0]
    let E : Set (Fin 2 → ℝ) := axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1)
    let π : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 1 → ℝ) :=
      fun _ e ↦ ![e 0 / 2]
    HasSharedInputDependency f fhat fx fhax fxu inputAffineStateSet inputAffineInputSet ∧
      IsOverApproxErrorSet f fhat inputAffineStateSet inputAffineInputSet E ∧
      IsInformedPolicy π inputAffineStateSet E inputAffineInputSet ∧
      f ≠ fhat ∧
      π ![0, 0] ![1, 0] ≠ π ![0, 0] ![0, 0] ∧
      ∀ x ∈ inputAffineStateSet,
        IsConcretizationSolution f fhat π inputAffineInputSet x (π x (fx x - fhax x)) ∧
          ∀ u, IsConcretizationSolution f fhat π inputAffineInputSet x u →
            u = π x (fx x - fhax x) := by
  dsimp only
  have hshared : HasSharedInputDependency
      (fun (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) ↦ ![x 1 + (1 / 2 : ℝ) * (x 0) ^ 2, u 0])
      (fun (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) ↦ ![x 1, u 0])
      (fun (x : Fin 2 → ℝ) ↦ ![x 1 + (1 / 2 : ℝ) * (x 0) ^ 2, 0])
      (fun (x : Fin 2 → ℝ) ↦ ![x 1, 0])
      (fun (_ : Fin 2 → ℝ) (u : Fin 1 → ℝ) ↦ ![0, u 0])
      inputAffineStateSet inputAffineInputSet := by
    rw [hasSharedInputDependency_iff]
    intro x _ u _
    constructor <;> (ext i; fin_cases i <;> simp)
  have hE : IsOverApproxErrorSet
      (fun (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) ↦ ![x 1 + (1 / 2 : ℝ) * (x 0) ^ 2, u 0])
      (fun (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) ↦ ![x 1, u 0])
      inputAffineStateSet inputAffineInputSet
      (axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1)) := by
    rw [isOverApproxErrorSet_iff]
    intro x hx u _
    rcases mem_inputAffineStateSet_iff.mp hx with ⟨⟨hx0_lo, hx0_hi⟩, _⟩
    rw [mem_axisAlignedBox_iff]
    intro i
    match i with
    | 0 =>
      simp
      constructor <;> nlinarith
    | 1 =>
      simp
  have hπ : IsInformedPolicy
      (fun (_ : Fin 2 → ℝ) (e : Fin 2 → ℝ) ↦ ![e 0 / 2])
      inputAffineStateSet
      (axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1))
      inputAffineInputSet := by
    rw [isInformedPolicy_iff]
    intro _ _ e he
    have he0 := (mem_axisAlignedBox_iff.mp he) 0
    rw [mem_inputAffineInputSet_iff, Set.mem_Icc]
    simp
    constructor <;> linarith
  refine ⟨hshared, hE, hπ, ?_, ?_, fun x hx ↦
    thm_constant_explicit hE hπ hshared inputAffineInputSet_nonempty hx⟩
  · intro h
    have h0 := congrFun (congrFun (congrFun h ![1, 0]) ![0]) 0
    simp at h0
  · intro h
    have h0 := congrFun h 0
    simp at h0

/-- Unconditional, non-degenerate joint-hypothesis witness for dataset dispersion and
sample-to-domain box inflation (`inflatedErrorBox_isOverApproxErrorSet`, Equations `(15)`–`(16)`)
on nonlinear dynamics over $\mathcal{X} \times \mathcal{U}$. -/
theorem inflatedErrorBox_nontrivial_witness :
    let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun x u ↦ ![(1 / 2 : ℝ) * (x 0) ^ 2 + u 0, 0]
    let fhat : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun _ u ↦ ![u 0, 0]
    let D : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)) := {(![1 / 2, 0], ![0])}
    let epsLoD : Fin 2 → ℝ := ![1 / 8, 0]
    let epsHiD : Fin 2 → ℝ := ![1 / 8, 0]
    let Le : Fin 2 → ℝ := ![1, 1 / 2]
    f ≠ fhat ∧
      D.Finite ∧
      D.Nonempty ∧
      (∀ i, 0 < Le i) ∧
      IsDispersionBound inputAffineStateSet inputAffineInputSet D 1 ∧
      IsOverApproxErrorSet f fhat inputAffineStateSet inputAffineInputSet
        (inflatedErrorBox epsLoD epsHiD Le 1) := by
  dsimp only
  have hdisp : IsDispersionBound inputAffineStateSet inputAffineInputSet
      {(![(1 / 2 : ℝ), 0], ![(0 : ℝ)])} 1 := by
    rw [isDispersionBound_iff]
    intro x hx u hu
    rcases mem_inputAffineStateSet_iff.mp hx with ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩
    rcases mem_inputAffineInputSet_iff.mp hu with ⟨hu0_lo, hu0_hi⟩
    refine ⟨(![1 / 2, 0], ![0]), rfl, max_le ?_ ?_⟩
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      match i with
      | 0 => simp [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      | 1 => simp [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      match i with
      | 0 =>
        simp only [Pi.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩
  have hsample : ∀ p ∈ ({(![(1 / 2 : ℝ), 0], ![(0 : ℝ)])} :
      Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))), ∀ i,
      (![(1 / 8 : ℝ), 0] : Fin 2 → ℝ) i ≤
        errorFn (fun x u ↦ ![(1 / 2 : ℝ) * (x 0) ^ 2 + u 0, 0]) (fun _ u ↦ ![u 0, 0])
          p.1 p.2 i ∧
      errorFn (fun x u ↦ ![(1 / 2 : ℝ) * (x 0) ^ 2 + u 0, 0]) (fun _ u ↦ ![u 0, 0])
          p.1 p.2 i ≤ (![(1 / 8 : ℝ), 0] : Fin 2 → ℝ) i := by
    rintro p rfl i
    match i with
    | 0 => simp [errorFn_apply]; norm_num
    | 1 => simp [errorFn_apply]
  have hlip : ∀ x ∈ inputAffineStateSet, ∀ u ∈ inputAffineInputSet,
      ∀ p ∈ ({(![(1 / 2 : ℝ), 0], ![(0 : ℝ)])} : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))), ∀ i,
      |errorFn (fun x u ↦ ![(1 / 2 : ℝ) * (x 0) ^ 2 + u 0, 0]) (fun _ u ↦ ![u 0, 0]) x u i -
        errorFn (fun x u ↦ ![(1 / 2 : ℝ) * (x 0) ^ 2 + u 0, 0]) (fun _ u ↦ ![u 0, 0])
          p.1 p.2 i| ≤
      (![(1 : ℝ), 1 / 2] : Fin 2 → ℝ) i * max ‖x - p.1‖ ‖u - p.2‖ := by
    intro x hx u _ p hp i
    rcases mem_inputAffineStateSet_iff.mp hx with ⟨⟨hx0_lo, hx0_hi⟩, _⟩
    rw [Set.mem_singleton_iff] at hp
    subst hp
    match i with
    | 0 =>
      simp only [errorFn_apply, Pi.sub_apply, Matrix.cons_val_zero]
      have hlhs :
          (1 / 2 : ℝ) * (x 0) ^ 2 + u 0 - u 0 -
            ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 + 0 - 0) =
          ((1 / 2 : ℝ) * (x 0 + 1 / 2)) * (x 0 - 1 / 2) := by
        ring
      rw [hlhs, abs_mul, one_mul]
      have hc : |(1 / 2 : ℝ) * (x 0 + 1 / 2)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hd : |x 0 - 1 / 2| ≤ max ‖x - ![1 / 2, 0]‖ ‖u - ![0]‖ :=
        ((Real.norm_eq_abs _).symm.trans_le
          (norm_le_pi_norm (x - ![1 / 2, 0]) 0)).trans (le_max_left _ _)
      calc
        |(1 / 2 : ℝ) * (x 0 + 1 / 2)| * |x 0 - 1 / 2|
          ≤ 1 * max ‖x - ![1 / 2, 0]‖ ‖u - ![0]‖ := by gcongr
        _ = max ‖x - ![1 / 2, 0]‖ ‖u - ![0]‖ := one_mul _
    | 1 =>
      simp [errorFn_apply]
  refine ⟨?_, Set.finite_singleton _, Set.singleton_nonempty _, ?_, hdisp,
    inflatedErrorBox_isOverApproxErrorSet (fun i ↦ by fin_cases i <;> norm_num)
      hdisp hsample hlip⟩
  · intro h
    have h0 := congrFun (congrFun (congrFun h ![1, 0]) ![0]) 0
    simp at h0
  · intro i
    fin_cases i <;> norm_num

end SharedInputAndDispersionWitnesses

section NonlinearSlsWitness

private theorem benchmark2_witness_overApprox :
    IsOverApproxErrorSet
      (fun x u ↦ x + (1 / 10 : ℝ) • nonlinearContDynamics x u)
      (fun x u ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x +
        (Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 5] i) *ᵥ u)
      nonlinearStateSet nonlinearInputSet
      (axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1)) := by
  rw [isOverApproxErrorSet_iff]
  intro x hx u hu
  rcases mem_nonlinearStateSet_iff.mp hx with ⟨_, ⟨hx1_lo, hx1_hi⟩⟩
  rcases mem_nonlinearInputSet_iff.mp hu with ⟨hu0_lo, hu0_hi⟩
  rw [mem_axisAlignedBox_iff]
  intro i
  match i with
  | 0 =>
    simp [nonlinearContDynamics_apply, mulVec, dotProduct, Matrix.vecHead]
    constructor <;> linarith
  | 1 =>
    simp [nonlinearContDynamics_apply, mulVec, dotProduct, Matrix.vecHead, Matrix.vecTail]
    have hsinx_lo : -1 ≤ Real.sin (x 0) := Real.neg_one_le_sin (x 0)
    have hsinx_hi : Real.sin (x 0) ≤ 1 := Real.sin_le_one (x 0)
    have hsinu_lo : -1 ≤ Real.sin (u 0) := Real.neg_one_le_sin (u 0)
    have hsinu_hi : Real.sin (u 0) ≤ 1 := Real.sin_le_one (u 0)
    constructor <;> nlinarith

private theorem benchmark2_witness_norm_B :
    ‖(Matrix.of fun i (_ : Fin 1) ↦ ![(0 : ℝ), 1 / 5] i)‖ = 1 / 5 := by
  have hsup :
      (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 1,
        ‖(Matrix.of fun r (_ : Fin 1) ↦ ![(0 : ℝ), 1 / 5] r) i j‖₊) = (1 / 5 : ℝ≥0) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup_le_iff]
      intro i _
      fin_cases i <;> simp
    · exact le_trans (by simp) (Finset.le_sup (Finset.mem_univ (1 : Fin 2)))
  rw [Matrix.linfty_opNorm_def, hsup]
  norm_num

private theorem benchmark2_witness_norm_Ke :
    ‖(Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 10 : ℝ))‖ = 1 / 5 := by
  have hsup :
      (Finset.univ.sup fun i : Fin 1 ↦ ∑ j : Fin 2,
        ‖(Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 10 : ℝ)) i j‖₊) = (1 / 5 : ℝ≥0) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.sup_le_iff]
      intro i _
      fin_cases i
      simp
      norm_num
    · exact le_trans (by simp; norm_num)
        (Finset.le_sup (Finset.mem_univ (0 : Fin 1)))
  rw [Matrix.linfty_opNorm_def, hsup]
  norm_num

/-- Unconditional, non-degenerate joint-hypothesis witness on Benchmark 2 (`(27)`), instantiating
Theorems 5, 6, and 7 with horizon $T = 1$, a nonzero causal SLS controller
$K^{\mathrm{z}} \ne 0$, nonzero diagonal error-feedback gain
$(\Phi_{(t,t)}^{\mathrm{u}})_{:, n_x+1:2n_x} \ne 0$, small-gain factor $11 / 25 < 1$, and
unique Picard-convergent concretization for every stage $t$ and state $x \in \mathcal{X}$. -/
theorem nonlinear_example_sls_nontrivial_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 5] i
    let Kz : Matrix (Fin 2 × Fin 1) (Fin 2 × (Fin 2 ⊕ Fin 2)) ℝ :=
      Matrix.of fun ⟨t, _⟩ ⟨τ, j⟩ ↦
        if t = τ then Sum.casesOn j (fun _ ↦ 0) (fun _ ↦ (1 / 10 : ℝ)) else 0
    let PhiZ := Matrix.slsStateResponse 1 (slsAugA A) (slsAugB B) Kz
    let PhiU := Matrix.slsInputResponse 1 (slsAugA A) (slsAugB B) Kz
    let E : Set (Fin 2 → ℝ) := axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1)
    let uBase : Fin 1 → ℝ := 0
    IsSlsResponsePair 1 A B PhiZ PhiU ∧
      Kz ≠ 0 ∧
      IsOverApproxErrorSet
        (fun x u ↦ x + (1 / 10 : ℝ) • nonlinearContDynamics x u)
        (fun x u ↦ A *ᵥ x + B *ᵥ u)
        nonlinearStateSet nonlinearInputSet E ∧
      ∀ t : Fin 2,
        let π := fun (_ : Fin 2 → ℝ) (ebar : Fin 2 → ℝ) ↦
          uBase + errorGainColumns (horizonBlock (PhiU * PhiZ⁻¹) t t) *ᵥ ebar
        errorGainColumns (horizonBlock PhiU t t) ≠ 0 ∧
          IsInformedPolicy π nonlinearStateSet E nonlinearInputSet ∧
          ‖errorGainColumns (horizonBlock PhiU t t)‖ * (2 + ‖B‖) < 1 ∧
          ∀ x ∈ nonlinearStateSet,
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
  set Kz : Matrix (Fin 2 × Fin 1) (Fin 2 × (Fin 2 ⊕ Fin 2)) ℝ :=
    Matrix.of fun ⟨t, _⟩ ⟨τ, j⟩ ↦
      if t = τ then Sum.casesOn j (fun _ ↦ 0) (fun _ ↦ (1 / 10 : ℝ)) else 0
  have hKz_blt : Kz.IsBlockLowerTriangular := by
    intro t τ i j hlt
    simp [Kz, hlt.ne]
  have hKz_err : ∀ t : Fin 2,
      errorGainColumns (horizonBlock Kz t t) =
        Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 10 : ℝ) := by
    intro t
    ext i j
    simp [errorGainColumns_apply, horizonBlock_apply, Kz]
  rcases thm_sls_analysis (T := 1) (A := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (B := Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 5] i) hKz_blt with
    ⟨hsls, hKz_eq, _⟩
  have hKz_ne : Kz ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h (0, 0)) (0, Sum.inr 0)
    simp [Kz] at h0
  refine ⟨hsls, hKz_ne, benchmark2_witness_overApprox, fun t ↦ ?_⟩
  have hKe_diag :
      errorGainColumns (horizonBlock
        (Matrix.slsInputResponse 1 (slsAugA (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (slsAugB (Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 5] i)) Kz) t t) =
      Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 10 : ℝ) := by
    rw [← thm_sls_contractivity hsls t, ← hKz_eq, hKz_err t]
  have hKe_ne :
      errorGainColumns (horizonBlock
        (Matrix.slsInputResponse 1 (slsAugA (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (slsAugB (Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 5] i)) Kz) t t) ≠ 0 := by
    rw [hKe_diag]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  have hπ : IsInformedPolicy
      (fun _ ebar ↦ (0 : Fin 1 → ℝ) + errorGainColumns (horizonBlock
        (Matrix.slsInputResponse 1 (slsAugA (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (slsAugB (Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 5] i)) Kz *
          (Matrix.slsStateResponse 1 (slsAugA (1 : Matrix (Fin 2) (Fin 2) ℝ))
            (slsAugB (Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 5] i)) Kz)⁻¹) t t) *ᵥ ebar)
      nonlinearStateSet (axisAlignedBox (fun _ ↦ -1) (fun _ ↦ 1)) nonlinearInputSet := by
    rw [isInformedPolicy_iff]
    intro _ _ ebar hebar
    rw [← hKz_eq, hKz_err t]
    have he0 := (mem_axisAlignedBox_iff.mp hebar) 0
    have he1 := (mem_axisAlignedBox_iff.mp hebar) 1
    rw [mem_nonlinearInputSet_iff, Set.mem_Icc]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    constructor <;> linarith
  have hsmall :
      ‖errorGainColumns (horizonBlock
        (Matrix.slsInputResponse 1 (slsAugA (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (slsAugB (Matrix.of fun i _ ↦ ![(0 : ℝ), 1 / 5] i)) Kz) t t)‖ *
      (2 + ‖(Matrix.of fun i (_ : Fin 1) ↦ ![(0 : ℝ), 1 / 5] i)‖) < 1 := by
    rw [hKe_diag, benchmark2_witness_norm_Ke, benchmark2_witness_norm_B]
    norm_num
  exact ⟨hKe_ne, hπ, hsmall, fun x hx ↦
    nonlinear_example_sls_concretization hsls t benchmark2_witness_overApprox hπ hsmall hx⟩

end NonlinearSlsWitness

end Papers.arxiv_2511_03577
