module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yasuyuki Ihara, "A Unified Column Generation and Elimination Method for Solving Large-Scale Set
Partitioning Problems", arXiv:2503.16652 (v1), https://arxiv.org/abs/2503.16652v1. Original paper
copyright (c) 2025 Yasuyuki Ihara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2503_16652.ColumnGeneration
public import Papers.arxiv_2503_16652.ColumnGenerationElimination

/-!
# Evaluation Problem Formulations and Performance Metrics

Formalization under standard Lean axioms of the cost regimes (Problem A and Problem B) and
evaluation criteria (Exact Solution, Approximation Ratio, and Compression Ratio) from Section 4
of Yasuyuki Ihara, *A Unified Column Generation and Elimination Method
for Solving Large-Scale Set Partitioning Problems* (`arXiv:2503.16652v1`).

## Main declarations

- **Problem A and Problem B cost formulations (`Subsection 4.2`)**:
  `IsProblemACost`, `isProblemACost_def`, `isProblemACost_iff`,
  `IsProblemACost.isNormalizedCost`, `IsProblemACost.dotProduct_indicatorVec`,
  `IsProblemBCost`, `isProblemBCost_def`, `isProblemBCost_iff`,
  `IsProblemBCost.isNormalizedCost`, `IsProblemACost.to_isProblemBCost`.
- **Exact Solution criterion (`ES`) and Approximation Ratio (`AR`, `Subsection 4.3`)**:
  `IsExactSolution`, `isExactSolution_def`, `isExactSolution_iff`,
  `isExactSolution_iff_isSPPOptimal`, `approxRatio`, `approxRatio_def`, `approxRatio_apply`,
  `approxRatio_nonneg`, `approxRatio_eq_zero_iff`, `approxRatio_mono`,
  `sppApproxRatio`, `sppApproxRatio_def`, `sppApproxRatio_apply`,
  `sppApproxRatio_nonneg`, `sppApproxRatio_eq_zero_iff_isExactSolution`,
  `sppApproxRatio_eq_zero_iff_isSPPOptimal`, `sppApproxRatio_mono`,
  `sppApproxRatio_colGenSolve_le`, `sppApproxRatio_colGenEliSolve_le`.
- **Compression Ratio (`Subsection 4.4`)**:
  `compressionRatio`, `compressionRatio_def`, `compressionRatio_apply`,
  `compressionRatio_nonneg`, `compressionRatio_le_one`, `compressionRatio_mono`,
  `compressionRatio_eq_zero_iff`, `compressionRatio_eq_one_iff`,
  `compressionRatio_colGenFinalCols_le_one`, `compressionRatio_colGenEliFinalCols_le_one`.
- **`Fin 3` benchmark witnesses**:
  `exists_problemA_exactSolution_fin3`, `exists_problemB_approxRatio_pos_fin3`.

## Source correspondence

Corresponds to Section 4 (`CGD_SPP_main.tex`, lines 271–295 and
358–367) of `arXiv:2503.16652v1`:
- Subsection 4.2 (`Optimization Problem Formulation`): Problem A uniform unit cost `c_j = 1`
  (`IsProblemACost`, modeling the minimum crew scheduling problem) and Problem B decile costs
  `c_j ∈ {0.1 · k | k ∈ ℤ, 1 ≤ k ≤ 10}` (`IsProblemBCost`), both satisfying `0 < c_j ≤ 1`
  (`IsNormalizedCost`).
- Subsection 4.3 (`Evaluation Criteria`): Exact Solution criterion `B = A` (`IsExactSolution`,
  proved equivalent to `IsSPPOptimal`), Approximation Ratio `AR := (B - A) / A` (`approxRatio`,
  `sppApproxRatio`), nonnegativity and zero-characterization, and non-degradation of `AR` under
  both `colGenSolve` and `colGenEliSolve`.
- Subsection 4.4 (`Experimental Results` metrics): Compression Ratio `#K / #J`
  (`compressionRatio`), `[0, 1]` bounds, monotonicity, and endpoint characterizations.

## Formalization Notes

- None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_16652

open Optimization

/-! ### Problem A and Problem B cost formulations (`Subsection 4.2`) -/

section CostFormulations

variable {J : Type*}

/-- **Problem A** (`Subsection 4.2`, minimum crew scheduling problem): all cost coefficients are
equal to `1`. -/
def IsProblemACost (c : J → ℝ) : Prop :=
  ∀ j, c j = 1

lemma isProblemACost_def (c : J → ℝ) :
    IsProblemACost c = (∀ j, c j = 1) := rfl

@[simp, grind =]
lemma isProblemACost_iff {c : J → ℝ} :
    IsProblemACost c ↔ ∀ j, c j = 1 := Iff.rfl

/-- Every Problem A cost vector satisfies the Section 3 normalization condition `0 < c j ≤ 1`. -/
theorem IsProblemACost.isNormalizedCost {c : J → ℝ} (hc : IsProblemACost c) :
    IsNormalizedCost c := fun j ↦ by
  rw [hc j]
  exact ⟨zero_lt_one, le_rfl⟩

/-- Under Problem A (`c j = 1`), the objective value of `indicatorVec K` equals the cardinality
`(K.card : ℝ)` of selected columns (number of crew members). -/
theorem IsProblemACost.dotProduct_indicatorVec [Fintype J] {c : J → ℝ} (hc : IsProblemACost c)
    (K : Finset J) : c ⬝ᵥ indicatorVec K = (K.card : ℝ) := by
  rw [Papers.arxiv_2503_16652.dotProduct_indicatorVec]
  simp only [isProblemACost_iff.mp hc, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Problem B** (`Subsection 4.2`): each cost coefficient `c j` is selected from the decile grid
`{0.1 · k | k ∈ ℕ, 1 ≤ k ≤ 10}`. -/
def IsProblemBCost (c : J → ℝ) : Prop :=
  ∀ j, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧ c j = (k : ℝ) / 10

lemma isProblemBCost_def (c : J → ℝ) :
    IsProblemBCost c = (∀ j, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧ c j = (k : ℝ) / 10) := rfl

@[simp, grind =]
lemma isProblemBCost_iff {c : J → ℝ} :
    IsProblemBCost c ↔ ∀ j, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧ c j = (k : ℝ) / 10 := Iff.rfl

/-- Every Problem B cost vector satisfies the Section 3 normalization condition `0 < c j ≤ 1`. -/
theorem IsProblemBCost.isNormalizedCost {c : J → ℝ} (hc : IsProblemBCost c) :
    IsNormalizedCost c := fun j ↦ by
  obtain ⟨k, hk1, hk10, hcj⟩ := hc j
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk10' : (k : ℝ) ≤ 10 := by exact_mod_cast hk10
  rw [hcj]
  exact ⟨by linarith, by linarith⟩

/-- Every Problem A cost vector (`c j = 1 = 10 / 10`) is also a Problem B cost vector. -/
theorem IsProblemACost.to_isProblemBCost {c : J → ℝ} (hc : IsProblemACost c) :
    IsProblemBCost c := fun j ↦ ⟨10, by decide, le_rfl, by rw [hc j]; norm_num⟩

end CostFormulations

/-! ### Exact Solution (`ES`) and Approximation Ratio (`AR`, `Subsection 4.3`) -/

section EvaluationCriteria

variable {I J : Type*} [Fintype J]

/-- **Exact Solution** criterion (`Subsection 4.3`, line 287): `x` is feasible for the 0-1 Set
Partitioning Problem and achieves objective value equal to the true optimal value
`sppOptVal A c` (`B = A`). -/
def IsExactSolution (A : Matrix I J ℝ) (c x : J → ℝ) : Prop :=
  IsSPPFeasible A x ∧ c ⬝ᵥ x = sppOptVal A c

lemma isExactSolution_def (A : Matrix I J ℝ) (c x : J → ℝ) :
    IsExactSolution A c x = (IsSPPFeasible A x ∧ c ⬝ᵥ x = sppOptVal A c) := rfl

@[simp, grind =]
lemma isExactSolution_iff {A : Matrix I J ℝ} {c x : J → ℝ} :
    IsExactSolution A c x ↔ IsSPPFeasible A x ∧ c ⬝ᵥ x = sppOptVal A c := Iff.rfl

/-- A vector `x` satisfies the Exact Solution criterion `IsExactSolution A c x` if and only if it is
globally optimal (`IsSPPOptimal A c x`). -/
theorem isExactSolution_iff_isSPPOptimal {A : Matrix I J ℝ} {c x : J → ℝ} :
    IsExactSolution A c x ↔ IsSPPOptimal A c x := by
  rw [isExactSolution_iff, isSPPOptimal_iff]
  refine and_congr_right fun hx ↦ ?_
  refine ⟨fun hEq x' hx' ↦ ?_, fun hMin ↦ ?_⟩
  · rw [hEq]
    exact sppOptVal_le_of_isSPPFeasible hx'
  · exact (show IsSPPOptimal A c x from isSPPOptimal_iff.mpr ⟨hx, hMin⟩).dotProduct_eq_sppOptVal

/-- **Approximation Ratio** (`Subsection 4.3`, line 291): `(obtainedVal - optVal) / optVal`. -/
noncomputable def approxRatio (optVal obtainedVal : ℝ) : ℝ :=
  (obtainedVal - optVal) / optVal

lemma approxRatio_def (optVal obtainedVal : ℝ) :
    approxRatio optVal obtainedVal = (obtainedVal - optVal) / optVal := rfl

@[simp, grind =]
lemma approxRatio_apply (optVal obtainedVal : ℝ) :
    approxRatio optVal obtainedVal = (obtainedVal - optVal) / optVal := rfl

/-- When `0 < optVal` and `optVal ≤ obtainedVal`, `approxRatio optVal obtainedVal` is nonnegative.
-/
theorem approxRatio_nonneg {optVal obtainedVal : ℝ} (hPos : 0 < optVal)
    (hLe : optVal ≤ obtainedVal) : 0 ≤ approxRatio optVal obtainedVal :=
  div_nonneg (sub_nonneg.mpr hLe) hPos.le

/-- When `0 < optVal`, `approxRatio optVal obtainedVal = 0` holds if and only if
`obtainedVal = optVal`. -/
theorem approxRatio_eq_zero_iff {optVal obtainedVal : ℝ} (hPos : 0 < optVal) :
    approxRatio optVal obtainedVal = 0 ↔ obtainedVal = optVal := by
  rw [approxRatio_apply, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hPos.ne', fun h ↦ Or.inl h⟩

/-- Monotonicity of `approxRatio` in the obtained objective value when `0 < optVal`. -/
theorem approxRatio_mono {optVal obtained₁ obtained₂ : ℝ} (hPos : 0 < optVal)
    (hLe : obtained₁ ≤ obtained₂) :
    approxRatio optVal obtained₁ ≤ approxRatio optVal obtained₂ :=
  div_le_div_of_nonneg_right (sub_le_sub_right hLe optVal) hPos.le

/-- Instance-level Approximation Ratio `approxRatio (sppOptVal A c) (c ⬝ᵥ x)` for a candidate
solution `x` on `(A, c)`. -/
noncomputable def sppApproxRatio (A : Matrix I J ℝ) (c x : J → ℝ) : ℝ :=
  approxRatio (sppOptVal A c) (c ⬝ᵥ x)

lemma sppApproxRatio_def (A : Matrix I J ℝ) (c x : J → ℝ) :
    sppApproxRatio A c x = approxRatio (sppOptVal A c) (c ⬝ᵥ x) := rfl

@[simp, grind =]
lemma sppApproxRatio_apply (A : Matrix I J ℝ) (c x : J → ℝ) :
    sppApproxRatio A c x = approxRatio (sppOptVal A c) (c ⬝ᵥ x) := rfl

/-- For any feasible 0-1 Set Partitioning solution `x` with strictly positive costs on a nonempty
ground set `I`, `0 ≤ sppApproxRatio A c x`. -/
theorem sppApproxRatio_nonneg [Nonempty I] {A : Matrix I J ℝ} {c x : J → ℝ}
    (hc : ∀ j, 0 < c j) (hx : IsSPPFeasible A x) :
    0 ≤ sppApproxRatio A c x :=
  approxRatio_nonneg (sppOptVal_pos_of_feasible hc ⟨x, hx⟩) (sppOptVal_le_of_isSPPFeasible hx)

/-- Under `[Nonempty I]`, `∀ j, 0 < c j`, and `IsSPPFeasible A x`, `sppApproxRatio A c x = 0` holds
if and only if `IsExactSolution A c x`. -/
theorem sppApproxRatio_eq_zero_iff_isExactSolution [Nonempty I] {A : Matrix I J ℝ} {c x : J → ℝ}
    (hc : ∀ j, 0 < c j) (hx : IsSPPFeasible A x) :
    sppApproxRatio A c x = 0 ↔ IsExactSolution A c x := by
  rw [sppApproxRatio_apply, approxRatio_eq_zero_iff (sppOptVal_pos_of_feasible hc ⟨x, hx⟩),
    isExactSolution_iff]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- Under `[Nonempty I]`, `∀ j, 0 < c j`, and `IsSPPFeasible A x`, `sppApproxRatio A c x = 0` holds
if and only if `IsSPPOptimal A c x`. -/
theorem sppApproxRatio_eq_zero_iff_isSPPOptimal [Nonempty I] {A : Matrix I J ℝ} {c x : J → ℝ}
    (hc : ∀ j, 0 < c j) (hx : IsSPPFeasible A x) :
    sppApproxRatio A c x = 0 ↔ IsSPPOptimal A c x :=
  (sppApproxRatio_eq_zero_iff_isExactSolution hc hx).trans isExactSolution_iff_isSPPOptimal

/-- Monotonicity of `sppApproxRatio` in the objective value `c ⬝ᵥ x`. -/
theorem sppApproxRatio_mono [Nonempty I] {A : Matrix I J ℝ} {c x₁ x₂ : J → ℝ}
    (hc : ∀ j, 0 < c j) (hFeas : ∃ x, IsSPPFeasible A x) (hLe : c ⬝ᵥ x₁ ≤ c ⬝ᵥ x₂) :
    sppApproxRatio A c x₁ ≤ sppApproxRatio A c x₂ :=
  approxRatio_mono (sppOptVal_pos_of_feasible hc hFeas) hLe

/-- Conventional Column Generation (`colGenSolve`) never worsens the Approximation Ratio of the
initial feasible solution `z`. -/
theorem sppApproxRatio_colGenSolve_le [Nonempty I] [Fintype I]
    {A : Matrix I J ℝ} {c z : J → ℝ} (hc : ∀ j, 0 < c j) (hz : IsSPPFeasible A z) :
    sppApproxRatio A c (colGenSolve A c z) ≤ sppApproxRatio A c z :=
  sppApproxRatio_mono hc ⟨z, hz⟩ (dotProduct_colGenSolve_le_init hz fun j ↦ (hc j).le)

/-- Proposed Column Generation and Elimination (`colGenEliSolve`) never worsens the Approximation
Ratio of the initial feasible solution `z`. -/
theorem sppApproxRatio_colGenEliSolve_le [Nonempty I] [Fintype I] [DecidableEq J]
    {A : Matrix I J ℝ} {c z : J → ℝ} (hc : ∀ j, 0 < c j) (hz : IsSPPFeasible A z) :
    sppApproxRatio A c (colGenEliSolve A c z) ≤ sppApproxRatio A c z :=
  sppApproxRatio_mono hc ⟨z, hz⟩ (dotProduct_colGenEliSolve_le_init hz)

end EvaluationCriteria

/-! ### Compression Ratio (`Subsection 4.4`) -/

section CompressionRatio

variable {J : Type*} [Fintype J]

/-- **Compression Ratio** (`Subsection 4.4`, line 364): `(K.card : ℝ) / (Fintype.card J : ℝ)`.
-/
noncomputable def compressionRatio (K : Finset J) : ℝ :=
  (K.card : ℝ) / (Fintype.card J : ℝ)

lemma compressionRatio_def (K : Finset J) :
    compressionRatio K = (K.card : ℝ) / (Fintype.card J : ℝ) := rfl

@[simp, grind =]
lemma compressionRatio_apply (K : Finset J) :
    compressionRatio K = (K.card : ℝ) / (Fintype.card J : ℝ) := rfl

/-- `compressionRatio K` is always nonnegative. -/
theorem compressionRatio_nonneg (K : Finset J) : 0 ≤ compressionRatio K := by
  rw [compressionRatio_apply]
  positivity

/-- `compressionRatio K` never exceeds `1`. -/
theorem compressionRatio_le_one (K : Finset J) : compressionRatio K ≤ 1 := by
  rw [compressionRatio_apply]
  by_cases hJ : Fintype.card J = 0
  · simp [hJ]
  · have hPos : (0 : ℝ) < (Fintype.card J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJ
    rw [div_le_one hPos]
    exact_mod_cast Finset.card_le_univ K

/-- Monotonicity of `compressionRatio`: `K₁ ⊆ K₂` implies
`compressionRatio K₁ ≤ compressionRatio K₂`. -/
theorem compressionRatio_mono {K₁ K₂ : Finset J} (hSub : K₁ ⊆ K₂) :
    compressionRatio K₁ ≤ compressionRatio K₂ := by
  rw [compressionRatio_apply, compressionRatio_apply]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hSub) (Nat.cast_nonneg _)

/-- On a nonempty column type `J`, `compressionRatio K = 0` if and only if `K = ∅`. -/
theorem compressionRatio_eq_zero_iff [Nonempty J] {K : Finset J} :
    compressionRatio K = 0 ↔ K = ∅ := by
  have hPos : (0 : ℝ) < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  rw [compressionRatio_apply, div_eq_zero_iff, Nat.cast_eq_zero, Finset.card_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hPos.ne', fun h ↦ Or.inl h⟩

/-- On a nonempty column type `J`, `compressionRatio K = 1` if and only if `K = Finset.univ`. -/
theorem compressionRatio_eq_one_iff [Nonempty J] {K : Finset J} :
    compressionRatio K = 1 ↔ K = Finset.univ := by
  have hPos : (0 : ℝ) < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  rw [compressionRatio_apply, div_eq_one_iff_eq hPos.ne', Nat.cast_inj,
    Finset.card_eq_iff_eq_univ]

/-- The final column set of Algorithm 1 has compression ratio at most `1`. -/
theorem compressionRatio_colGenFinalCols_le_one {I : Type*} [Fintype I]
    (A : Matrix I J ℝ) (c z : J → ℝ) :
    compressionRatio (colGenFinalCols A c z) ≤ 1 :=
  compressionRatio_le_one _

/-- The final column set of Algorithm 2 has compression ratio at most `1`. -/
theorem compressionRatio_colGenEliFinalCols_le_one {I : Type*} [Fintype I] [DecidableEq J]
    (A : Matrix I J ℝ) (c z : J → ℝ) :
    compressionRatio (colGenEliFinalCols A c z) ≤ 1 :=
  compressionRatio_le_one _

end CompressionRatio

/-! ### Concrete `Fin 3` benchmark witnesses -/

section BenchmarkWitnesses

/-- Positive `Fin 3` witness for Problem A (`IsProblemACost`), Exact Solution (`IsExactSolution`),
and zero Approximation Ratio (`sppApproxRatio = 0`). -/
theorem exists_problemA_exactSolution_fin3 :
    ∃ (U : Fin 3 → Set (Fin 3)) (c x : Fin 3 → ℝ),
      IsProblemACost c ∧ IsExactSolution (incidenceMatrix U) c x ∧
        sppApproxRatio (incidenceMatrix U) c x = 0 := by
  let U : Fin 3 → Set (Fin 3) := fun j ↦ match j with | 0 => {0, 1} | 1 => {2} | 2 => Set.univ
  let c : Fin 3 → ℝ := fun _ ↦ 1
  let x : Fin 3 → ℝ := indicatorVec ({2} : Finset (Fin 3))
  have hxFeas : IsSPPFeasible (incidenceMatrix U) x := by
    rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
    intro i; refine ⟨2, ⟨by decide, by simp [U]⟩, ?_⟩
    rintro j ⟨hjK, -⟩; fin_cases j <;> simp at hjK ⊢
  have hxOpt : IsSPPOptimal (incidenceMatrix U) c x := by
    rw [isSPPOptimal_indicatorVec_iff]
    refine ⟨(isSetPartition_iff_isSPPFeasible_indicatorVec.mpr hxFeas), fun K' hK' ↦ ?_⟩
    have hK'Ne : K'.Nonempty := by
      obtain ⟨j, hjK', -⟩ := isSetCover_iff_forall_exists_mem.mp hK'.1 0
      exact ⟨j, hjK'⟩
    have hCard : (1 : ℝ) ≤ (K'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hK'Ne
    simpa [c] using hCard
  have hxExact : IsExactSolution (incidenceMatrix U) c x :=
    isExactSolution_iff_isSPPOptimal.mpr hxOpt
  refine ⟨U, c, x, fun _ ↦ rfl, hxExact, ?_⟩
  exact (sppApproxRatio_eq_zero_iff_isExactSolution (fun _ ↦ zero_lt_one) hxFeas).mpr hxExact

/-- Concrete `Fin 3` witness for Problem B (`IsProblemBCost`) with strictly positive
Approximation Ratio `0 < sppApproxRatio` on a suboptimal feasible partition. -/
theorem exists_problemB_approxRatio_pos_fin3 :
    ∃ (U : Fin 3 → Set (Fin 3)) (c x : Fin 3 → ℝ),
      IsProblemBCost c ∧ IsSPPFeasible (incidenceMatrix U) x ∧
        0 < sppApproxRatio (incidenceMatrix U) c x := by
  let U : Fin 3 → Set (Fin 3) := fun j ↦ match j with | 0 => {0, 1} | 1 => {2} | 2 => Set.univ
  let c : Fin 3 → ℝ := fun j ↦ match j with | 0 => 3 / 10 | 1 => 3 / 10 | 2 => 1 / 10
  let x : Fin 3 → ℝ := indicatorVec ({0, 1} : Finset (Fin 3))
  let xOpt : Fin 3 → ℝ := indicatorVec ({2} : Finset (Fin 3))
  have hxFeas : IsSPPFeasible (incidenceMatrix U) x := by
    rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
    intro i; fin_cases i
    · refine ⟨0, ⟨by decide, by simp [U]⟩, ?_⟩
      rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [U] at hjK hiU ⊢
    · refine ⟨0, ⟨by decide, by simp [U]⟩, ?_⟩
      rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [U] at hjK hiU ⊢
    · refine ⟨1, ⟨by decide, by simp [U]⟩, ?_⟩
      rintro j ⟨hjK, hiU⟩; fin_cases j <;> simp [U] at hjK hiU ⊢
  have hxOptFeas : IsSPPFeasible (incidenceMatrix U) xOpt := by
    rw [← isSetPartition_iff_isSPPFeasible_indicatorVec, isSetPartition_iff_forall_existsUnique]
    intro i; refine ⟨2, ⟨by decide, by simp [U]⟩, ?_⟩
    rintro j ⟨hjK, -⟩; fin_cases j <;> simp at hjK ⊢
  have hcB : IsProblemBCost c := fun j ↦ by
    fin_cases j
    · exact ⟨3, by decide, by decide, by norm_num [c]⟩
    · exact ⟨3, by decide, by decide, by norm_num [c]⟩
    · exact ⟨1, by decide, by decide, by norm_num [c]⟩
  have hNotExact : ¬ IsExactSolution (incidenceMatrix U) c x := by
    intro hEx
    have hOpt := isExactSolution_iff_isSPPOptimal.mp hEx
    have hLe := hOpt.le_dotProduct hxOptFeas
    simp only [x, xOpt, dotProduct_indicatorVec] at hLe
    norm_num [c] at hLe
  have hNonneg := sppApproxRatio_nonneg (A := incidenceMatrix U)
    (fun j ↦ hcB.isNormalizedCost.pos j) hxFeas
  have hNeZero : sppApproxRatio (incidenceMatrix U) c x ≠ 0 := fun h0 ↦
    hNotExact ((sppApproxRatio_eq_zero_iff_isExactSolution
      (fun j ↦ hcB.isNormalizedCost.pos j) hxFeas).mp h0)
  exact ⟨U, c, x, hcB, hxFeas, lt_of_le_of_ne hNonneg hNeZero.symm⟩

end BenchmarkWitnesses

end Papers.arxiv_2503_16652
