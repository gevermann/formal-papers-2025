module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05026.ProjectedRichardson

/-!
# Geometric Multigrid with Monotone Restriction ($\mathrm{VCMR}$)

This module formalizes Subsection 4.2 and the V-cycle
operator decomposition in Appendix A of Martin Eigel, Cosmas Heiß, and Janina E. Schütte,
*Multi-level Neural Networks for high-dimensional parametric obstacle problems*
(`arXiv:2504.05026v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Nested P1 finite element hierarchy and prolongation matrices** (Definition: Prolongation
   matrices):
   * `prolongationMatrix`: matrix representation `(P)_{j, i} = basis_f.coord j (incl (basis_c i))`
     of the canonical embedding `incl : V_coarse →ₗ[ℝ] V_fine` between nested finite element spaces.
   * `feExpand_prolongationMatrix_mulVec`: exact algebraic characterization
     `feExpand basis_f (P *ᵥ v) = incl (feExpand basis_c v)`.
   * `prolongationMatrix_transpose_mul_stiffness_mul` and
     `transpose_prolongationMatrix_mulVec_residual`: Galerkin variational coarsening of the
     stiffness matrix `Pᵀ * A_fine * P = A_coarse` and residual restriction `Pᵀ *ᵥ (f - A *ᵥ u)`.
2. **Monotone restriction operator $R_\ell^{\max}$**:
   * `monotoneRestriction`: componentwise maximum
     `(R_ℓ^{\max} u)_i = max { u_j : supp λ_j^{(ℓ+1)} ⊂ supp λ_i^{(ℓ)} }`.
   * Exact order characterization (`le_monotoneRestriction_of_subSupp`,
     `monotoneRestriction_le_iff`), monotonicity (`monotone_monotoneRestriction`), subadditivity
     (`monotoneRestriction_add_le`), translation equivariance (`monotoneRestriction_const_add`),
     and zero preservation (`monotoneRestriction_zero`).
3. **Obstacle feasibility preservation under prolongation**:
   * `IsCompatibleProlongation`: nonnegativity, row partition of unity, and support compatibility
     between `P` and the fine-to-coarse support inclusion relation.
   * `prolongation_ge_of_ge_monotoneRestriction` and
     `add_prolongation_feasible_of_coarse_obstacle`: proof that prolongating any coarse correction
     above `R_ℓ^{\max}(obs - u)` preserves fine-grid obstacle admissibility `obs ≤ u + P *ᵥ e_c`.
   * `exists_compatibleProlongation_witness`: concrete 1D dyadic P1 hat-function witness on `[0, 1]`
     demonstrating compatibility and obstacle preservation for a mid-interval obstacle peak.
4. **Multigrid V-cycle with monotone restriction $\mathrm{VCMR}_{k,k_0,\ell}^m$**:
   * `k`-fold projected Richardson smoothing `projectedRichardsonSmooth` built from
     `projectedRichardsonStep`.
   * Multilevel hierarchy `MultigridHierarchy`, recursive V-cycle `vcmrStep`, $m$-fold iteration
     `vcmrIter`, and obstacle admissibility preservation (`vcmrStep_feasible`, `vcmrIter_feasible`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2504_05026

/-! ### 1. Nested P1 Finite Element Hierarchy and Prolongation Matrices -/

section Prolongation

variable {N_c N_f : ℕ} {V_coarse V_fine : Type*}

/-- Prolongation matrix `P : Matrix (Fin N_f) (Fin N_c) ℝ` representing the canonical linear
embedding `incl : V_coarse →ₗ[ℝ] V_fine` with respect to nodal bases `basis_c` and `basis_f`,
defined entrywise by `P j i = basis_f.coord j (incl (basis_c i))`. -/
noncomputable def prolongationMatrix
    [AddCommGroup V_coarse] [Module ℝ V_coarse]
    [AddCommGroup V_fine] [Module ℝ V_fine]
    (incl : V_coarse →ₗ[ℝ] V_fine)
    (basis_c : Module.Basis (Fin N_c) ℝ V_coarse)
    (basis_f : Module.Basis (Fin N_f) ℝ V_fine) :
    Matrix (Fin N_f) (Fin N_c) ℝ :=
  Matrix.of fun j i ↦ basis_f.coord j (incl (basis_c i))

/-- Definitional unfolding of `prolongationMatrix`. -/
theorem prolongationMatrix_def
    [AddCommGroup V_coarse] [Module ℝ V_coarse]
    [AddCommGroup V_fine] [Module ℝ V_fine]
    (incl : V_coarse →ₗ[ℝ] V_fine)
    (basis_c : Module.Basis (Fin N_c) ℝ V_coarse)
    (basis_f : Module.Basis (Fin N_f) ℝ V_fine) :
    prolongationMatrix incl basis_c basis_f =
      Matrix.of fun j i ↦ basis_f.coord j (incl (basis_c i)) :=
  rfl

/-- Entrywise evaluation of `prolongationMatrix`. -/
@[simp, grind =]
theorem prolongationMatrix_apply
    [AddCommGroup V_coarse] [Module ℝ V_coarse]
    [AddCommGroup V_fine] [Module ℝ V_fine]
    (incl : V_coarse →ₗ[ℝ] V_fine)
    (basis_c : Module.Basis (Fin N_c) ℝ V_coarse)
    (basis_f : Module.Basis (Fin N_f) ℝ V_fine)
    (j : Fin N_f) (i : Fin N_c) :
    prolongationMatrix incl basis_c basis_f j i = basis_f.coord j (incl (basis_c i)) :=
  rfl

/-- Exact algebraic characterization of canonical embedding: expanding the prolonged coefficient
vector `P *ᵥ v` in `basis_f` equals `incl (feExpand basis_c v)`. -/
theorem feExpand_prolongationMatrix_mulVec
    [AddCommGroup V_coarse] [Module ℝ V_coarse]
    [AddCommGroup V_fine] [Module ℝ V_fine]
    (incl : V_coarse →ₗ[ℝ] V_fine)
    (basis_c : Module.Basis (Fin N_c) ℝ V_coarse)
    (basis_f : Module.Basis (Fin N_f) ℝ V_fine)
    (v : Fin N_c → ℝ) :
    feExpand basis_f (prolongationMatrix incl basis_c basis_f *ᵥ v) =
      incl (feExpand basis_c v) := by
  calc feExpand basis_f (prolongationMatrix incl basis_c basis_f *ᵥ v)
      = ∑ j : Fin N_f,
          (∑ i : Fin N_c, basis_f.coord j (incl (basis_c i)) * v i) • basis_f j := by
        simp [feExpand_def, mulVec, dotProduct, prolongationMatrix_apply]
    _ = ∑ i : Fin N_c, v i •
          ∑ j : Fin N_f, basis_f.coord j (incl (basis_c i)) • basis_f j := by
        simp_rw [Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
    _ = ∑ i : Fin N_c, v i • incl (basis_c i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← feExpand_def, feExpand_coord]
    _ = incl (feExpand basis_c v) := by
        simp [feExpand_def, map_sum, map_smul]

/-- Galerkin variational coarsening identity (`Pᵀ * A_fine * P = A_coarse`): restricting the fine
stiffness matrix by the prolongation matrix `P` yields the stiffness matrix of the pulled-back
bilinear form `(a_y.compl₂ incl).comp incl` on `V_coarse`. -/
theorem prolongationMatrix_transpose_mul_stiffness_mul
    [AddCommGroup V_coarse] [Module ℝ V_coarse]
    [AddCommGroup V_fine] [Module ℝ V_fine]
    (a_y : V_fine →ₗ[ℝ] V_fine →ₗ[ℝ] ℝ)
    (incl : V_coarse →ₗ[ℝ] V_fine)
    (basis_c : Module.Basis (Fin N_c) ℝ V_coarse)
    (basis_f : Module.Basis (Fin N_f) ℝ V_fine) :
    (prolongationMatrix incl basis_c basis_f)ᵀ *
        stiffnessMatrix a_y basis_f *
        prolongationMatrix incl basis_c basis_f =
      stiffnessMatrix ((a_y.compl₂ incl).comp incl) basis_c := by
  ext i k
  let P := prolongationMatrix incl basis_c basis_f
  have hcol_k : (fun j ↦ P j k) = P *ᵥ Pi.single k 1 := by
    ext j
    simp [mulVec, dotProduct, Pi.single_apply]
  have hcol_i : (fun j ↦ P j i) = P *ᵥ Pi.single i 1 := by
    ext j
    simp [mulVec, dotProduct, Pi.single_apply]
  have hbasis_k : feExpand basis_f (fun j ↦ P j k) = incl (basis_c k) := by
    rw [hcol_k, feExpand_prolongationMatrix_mulVec]
    simp [feExpand_def]
  have hbasis_i : feExpand basis_f (fun j ↦ P j i) = incl (basis_c i) := by
    rw [hcol_i, feExpand_prolongationMatrix_mulVec]
    simp [feExpand_def]
  have hentry : (Pᵀ * stiffnessMatrix a_y basis_f * P) i k =
      dotProduct (fun j ↦ P j i) (stiffnessMatrix a_y basis_f *ᵥ fun j ↦ P j k) := by
    simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₂ _ ↦ mul_assoc _ _ _
  rw [hentry, stiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness,
    ← feExpand_def, ← feExpand_def, hbasis_k, hbasis_i]
  rfl

/-- Variational residual restriction identity (`Pᵀ *ᵥ (f_fine - A_fine *ᵥ u)`): restricting a
fine residual vector via `Pᵀ` evaluates the variational residual against each coarse basis
function `incl (basis_c i)`. -/
theorem transpose_prolongationMatrix_mulVec_residual
    [AddCommGroup V_coarse] [Module ℝ V_coarse]
    [AddCommGroup V_fine] [Module ℝ V_fine]
    (a_y : V_fine →ₗ[ℝ] V_fine →ₗ[ℝ] ℝ)
    (f : V_fine →ₗ[ℝ] ℝ)
    (incl : V_coarse →ₗ[ℝ] V_fine)
    (basis_c : Module.Basis (Fin N_c) ℝ V_coarse)
    (basis_f : Module.Basis (Fin N_f) ℝ V_fine)
    (u : Fin N_f → ℝ) (i : Fin N_c) :
    ((prolongationMatrix incl basis_c basis_f)ᵀ *ᵥ
        ((fun j ↦ f (basis_f j)) - stiffnessMatrix a_y basis_f *ᵥ u)) i =
      (f.comp incl) (basis_c i) - a_y (feExpand basis_f u) (incl (basis_c i)) := by
  let P := prolongationMatrix incl basis_c basis_f
  have hP_basis : feExpand basis_f (fun j ↦ P j i) = incl (basis_c i) := by
    simp [P, feExpand_def, prolongationMatrix_apply]
  have hf_part : (Pᵀ *ᵥ fun j ↦ f (basis_f j)) i = (f.comp incl) (basis_c i) := by
    have h1 : (Pᵀ *ᵥ fun j ↦ f (basis_f j)) i = f (feExpand basis_f (fun j ↦ P j i)) := by
      simp [mulVec, dotProduct, feExpand_def, map_sum, map_smul, smul_eq_mul]
    rw [h1, hP_basis, LinearMap.comp_apply]
  have hA_part : (Pᵀ *ᵥ (stiffnessMatrix a_y basis_f *ᵥ u)) i =
      a_y (feExpand basis_f u) (incl (basis_c i)) := by
    have h1 : (Pᵀ *ᵥ (stiffnessMatrix a_y basis_f *ᵥ u)) i =
        dotProduct (fun j ↦ P j i) (stiffnessMatrix a_y basis_f *ᵥ u) := by
      simp [mulVec, dotProduct]
    rw [h1, stiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness,
      ← feExpand_def, ← feExpand_def, hP_basis]
  rw [mulVec_sub, Pi.sub_apply, hf_part, hA_part]

/-- Coarse-state specialization of residual restriction: when `u = P *ᵥ u_c` lies in the coarse
subspace, `Pᵀ *ᵥ (f_fine - A_fine *ᵥ (P *ᵥ u_c))` equals the coarse residual
`f_coarse - A_coarse *ᵥ u_c`. -/
theorem transpose_prolongationMatrix_mulVec_residual_coarse
    [AddCommGroup V_coarse] [Module ℝ V_coarse]
    [AddCommGroup V_fine] [Module ℝ V_fine]
    (a_y : V_fine →ₗ[ℝ] V_fine →ₗ[ℝ] ℝ)
    (f : V_fine →ₗ[ℝ] ℝ)
    (incl : V_coarse →ₗ[ℝ] V_fine)
    (basis_c : Module.Basis (Fin N_c) ℝ V_coarse)
    (basis_f : Module.Basis (Fin N_f) ℝ V_fine)
    (u_c : Fin N_c → ℝ) :
    (prolongationMatrix incl basis_c basis_f)ᵀ *ᵥ
        ((fun j ↦ f (basis_f j)) -
          stiffnessMatrix a_y basis_f *ᵥ
            (prolongationMatrix incl basis_c basis_f *ᵥ u_c)) =
      (fun i ↦ (f.comp incl) (basis_c i)) -
        stiffnessMatrix ((a_y.compl₂ incl).comp incl) basis_c *ᵥ u_c := by
  ext i
  rw [transpose_prolongationMatrix_mulVec_residual, feExpand_prolongationMatrix_mulVec]
  simp only [Pi.sub_apply, stiffnessMatrix_def, Matrix.mulVec_galerkinStiffness_apply,
    ← feExpand_def]
  rfl

end Prolongation

/-! ### 2. Monotone Restriction Operator $R_\ell^{\max}$ -/

section MonotoneRestriction

variable {N_c N_f : ℕ}

/-- Monotone restriction operator `R_ℓ^{\max} : (Fin N_f → ℝ) → (Fin N_c → ℝ)`, mapping a fine
coefficient vector `u` to the coarse vector whose
`i`-th entry is the maximum of `u j` over all fine indices `j` satisfying `subSupp j i`
(modeling `supp λ_j^{(ℓ+1)} ⊂ supp λ_i^{(ℓ)}`). -/
noncomputable def monotoneRestriction
    (subSupp : Fin N_f → Fin N_c → Prop)
    (hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i)
    (u : Fin N_f → ℝ) : Fin N_c → ℝ :=
  fun i ↦ by
    classical
    exact (Finset.univ.filter (fun j ↦ subSupp j i)).sup'
      (let ⟨j, hj⟩ := hNonempty i; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) u

/-- Definitional unfolding of `monotoneRestriction`. -/
theorem monotoneRestriction_def
    (subSupp : Fin N_f → Fin N_c → Prop)
    (hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i)
    (u : Fin N_f → ℝ) :
    monotoneRestriction subSupp hNonempty u =
      fun i ↦ by
        classical
        exact (Finset.univ.filter (fun j ↦ subSupp j i)).sup'
          (let ⟨j, hj⟩ := hNonempty i; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) u :=
  rfl

/-- Lower bound: if `subSupp j i`, then `u j ≤ monotoneRestriction subSupp hNonempty u i`. -/
theorem le_monotoneRestriction_of_subSupp
    {subSupp : Fin N_f → Fin N_c → Prop}
    {hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i}
    (u : Fin N_f → ℝ) {j : Fin N_f} {i : Fin N_c} (hji : subSupp j i) :
    u j ≤ monotoneRestriction subSupp hNonempty u i := by
  classical
  dsimp only [monotoneRestriction]
  exact Finset.le_sup' u (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)

/-- Upper-bound characterization of `monotoneRestriction`:
`(R_ℓ^{\max} u)_i ≤ c ↔ ∀ j, subSupp j i → u j ≤ c`. -/
theorem monotoneRestriction_le_iff
    {subSupp : Fin N_f → Fin N_c → Prop}
    {hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i}
    (u : Fin N_f → ℝ) {i : Fin N_c} {c : ℝ} :
    monotoneRestriction subSupp hNonempty u i ≤ c ↔
      ∀ j : Fin N_f, subSupp j i → u j ≤ c := by
  classical
  constructor
  · intro hle j hji
    exact (le_monotoneRestriction_of_subSupp u hji).trans hle
  · intro hall
    dsimp only [monotoneRestriction]
    exact Finset.sup'_le _ u fun j hj ↦ hall j (Finset.mem_filter.mp hj).2

/-- Order monotonicity of `monotoneRestriction`: `u ≤ v → R_ℓ^{\max} u ≤ R_ℓ^{\max} v`. -/
theorem monotone_monotoneRestriction
    (subSupp : Fin N_f → Fin N_c → Prop)
    (hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i) :
    Monotone (monotoneRestriction subSupp hNonempty) := by
  intro u v huv i
  rw [monotoneRestriction_le_iff]
  intro j hji
  exact (huv j).trans (le_monotoneRestriction_of_subSupp v hji)

/-- Subadditivity of `monotoneRestriction`:
`R_ℓ^{\max} (u + v) i ≤ R_ℓ^{\max} u i + R_ℓ^{\max} v i`. -/
theorem monotoneRestriction_add_le
    (subSupp : Fin N_f → Fin N_c → Prop)
    (hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i)
    (u v : Fin N_f → ℝ) (i : Fin N_c) :
    monotoneRestriction subSupp hNonempty (u + v) i ≤
      monotoneRestriction subSupp hNonempty u i + monotoneRestriction subSupp hNonempty v i := by
  rw [monotoneRestriction_le_iff]
  intro j hji
  exact add_le_add (le_monotoneRestriction_of_subSupp u hji)
    (le_monotoneRestriction_of_subSupp v hji)

/-- Translation equivariance of `monotoneRestriction` under additive constants:
`R_ℓ^{\max} (fun j ↦ c + u j) i = c + R_ℓ^{\max} u i`. -/
theorem monotoneRestriction_const_add
    (subSupp : Fin N_f → Fin N_c → Prop)
    (hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i)
    (c : ℝ) (u : Fin N_f → ℝ) (i : Fin N_c) :
    monotoneRestriction subSupp hNonempty (fun j ↦ c + u j) i =
      c + monotoneRestriction subSupp hNonempty u i := by
  refine le_antisymm ?_ ?_
  · rw [monotoneRestriction_le_iff]
    intro j hji
    exact add_le_add_right (le_monotoneRestriction_of_subSupp u hji) c
  · refine (le_sub_iff_add_le').mp ?_
    rw [monotoneRestriction_le_iff]
    intro j hji
    refine (le_sub_iff_add_le').mpr ?_
    exact le_monotoneRestriction_of_subSupp (fun k ↦ c + u k) hji

/-- Zero preservation of `monotoneRestriction`: `R_ℓ^{\max} 0 = 0`. -/
@[simp, grind =]
theorem monotoneRestriction_zero
    (subSupp : Fin N_f → Fin N_c → Prop)
    (hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i) :
    monotoneRestriction subSupp hNonempty 0 = 0 := by
  ext i
  refine le_antisymm ?_ ?_
  · exact (monotoneRestriction_le_iff (0 : Fin N_f → ℝ)).mpr fun _ _ ↦ le_rfl
  · obtain ⟨j, hji⟩ := hNonempty i
    exact le_monotoneRestriction_of_subSupp (0 : Fin N_f → ℝ) hji

end MonotoneRestriction

/-! ### 3. Obstacle Feasibility Preservation under Prolongation -/

section FeasibilityPreservation

variable {N_c N_f : ℕ}

/-- Compatibility between a prolongation matrix `P : Matrix (Fin N_f) (Fin N_c) ℝ` and a
fine-to-coarse support inclusion relation `subSupp : Fin N_f → Fin N_c → Prop`:
1. `0 ≤ P j i` (nonnegative prolongation weights),
2. `∑ i, P j i = 1` (coarse nodal partition of unity at every fine node `j`),
3. `0 < P j i → subSupp j i` (every coarse basis function with positive weight at `j` contains
   `supp λ_j^{(ℓ+1)}` in its support). -/
def IsCompatibleProlongation
    (P : Matrix (Fin N_f) (Fin N_c) ℝ)
    (subSupp : Fin N_f → Fin N_c → Prop) : Prop :=
  (∀ (j : Fin N_f) (i : Fin N_c), 0 ≤ P j i) ∧
    (∀ j : Fin N_f, ∑ i : Fin N_c, P j i = 1) ∧
    (∀ (j : Fin N_f) (i : Fin N_c), 0 < P j i → subSupp j i)

/-- Definitional unfolding of `IsCompatibleProlongation`. -/
theorem isCompatibleProlongation_def
    (P : Matrix (Fin N_f) (Fin N_c) ℝ)
    (subSupp : Fin N_f → Fin N_c → Prop) :
    IsCompatibleProlongation P subSupp ↔
      (∀ (j : Fin N_f) (i : Fin N_c), 0 ≤ P j i) ∧
        (∀ j : Fin N_f, ∑ i : Fin N_c, P j i = 1) ∧
        (∀ (j : Fin N_f) (i : Fin N_c), 0 < P j i → subSupp j i) :=
  Iff.rfl

/-- Logical equivalence unfolding `IsCompatibleProlongation`. -/
@[simp, grind =]
theorem isCompatibleProlongation_iff
    {P : Matrix (Fin N_f) (Fin N_c) ℝ}
    {subSupp : Fin N_f → Fin N_c → Prop} :
    IsCompatibleProlongation P subSupp ↔
      (∀ (j : Fin N_f) (i : Fin N_c), 0 ≤ P j i) ∧
        (∀ j : Fin N_f, ∑ i : Fin N_c, P j i = 1) ∧
        (∀ (j : Fin N_f) (i : Fin N_c), 0 < P j i → subSupp j i) :=
  Iff.rfl

/-- Sub-compatible prolongation (`∑ i, P j i ≤ 1`, valid near Dirichlet boundaries where fine
boundary adjacent nodes interpolate with boundary value `0`), preserving `w j ≤ (P *ᵥ e_c) j`
whenever `w ≤ 0` componentwise (`\label{fig:restriction}`, Dirichlet interior grids). -/
def IsSubCompatibleProlongation
    (P : Matrix (Fin N_f) (Fin N_c) ℝ)
    (subSupp : Fin N_f → Fin N_c → Prop) : Prop :=
  (∀ (j : Fin N_f) (i : Fin N_c), 0 ≤ P j i) ∧
    (∀ j : Fin N_f, ∑ i : Fin N_c, P j i ≤ 1) ∧
    (∀ (j : Fin N_f) (i : Fin N_c), 0 < P j i → subSupp j i)

/-- Definitional unfolding of `IsSubCompatibleProlongation`. -/
theorem isSubCompatibleProlongation_def
    (P : Matrix (Fin N_f) (Fin N_c) ℝ)
    (subSupp : Fin N_f → Fin N_c → Prop) :
    IsSubCompatibleProlongation P subSupp ↔
      (∀ (j : Fin N_f) (i : Fin N_c), 0 ≤ P j i) ∧
        (∀ j : Fin N_f, ∑ i : Fin N_c, P j i ≤ 1) ∧
        (∀ (j : Fin N_f) (i : Fin N_c), 0 < P j i → subSupp j i) :=
  Iff.rfl

/-- Logical equivalence unfolding `IsSubCompatibleProlongation`. -/
@[simp, grind =]
theorem isSubCompatibleProlongation_iff
    {P : Matrix (Fin N_f) (Fin N_c) ℝ}
    {subSupp : Fin N_f → Fin N_c → Prop} :
    IsSubCompatibleProlongation P subSupp ↔
      (∀ (j : Fin N_f) (i : Fin N_c), 0 ≤ P j i) ∧
        (∀ j : Fin N_f, ∑ i : Fin N_c, P j i ≤ 1) ∧
        (∀ (j : Fin N_f) (i : Fin N_c), 0 < P j i → subSupp j i) :=
  Iff.rfl

/-- Every `IsCompatibleProlongation` satisfies `IsSubCompatibleProlongation`. -/
theorem IsCompatibleProlongation.toSubCompatible
    {P : Matrix (Fin N_f) (Fin N_c) ℝ} {subSupp : Fin N_f → Fin N_c → Prop}
    (h : IsCompatibleProlongation P subSupp) : IsSubCompatibleProlongation P subSupp :=
  ⟨h.1, fun j ↦ (h.2.1 j).le, h.2.2⟩

/-- Key obstacle domination inequality for sub-compatible prolongation (`∑ P j i ≤ 1`): when
`w ≤ 0` componentwise (such as `w = obs - u₁` after smoothing `obs ≤ u₁`) and
`e_coarse ≥ R_ℓ^{\max} w`, we still have `w j ≤ (P *ᵥ e_coarse) j` at every fine node `j`. -/
theorem prolongation_ge_of_ge_monotoneRestriction_of_nonpos
    {P : Matrix (Fin N_f) (Fin N_c) ℝ}
    {subSupp : Fin N_f → Fin N_c → Prop}
    {hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i}
    (hCompat : IsSubCompatibleProlongation P subSupp)
    {w : Fin N_f → ℝ} (hw : ∀ j : Fin N_f, w j ≤ 0) {e_coarse : Fin N_c → ℝ}
    (he : ∀ i : Fin N_c, monotoneRestriction subSupp hNonempty w i ≤ e_coarse i)
    (j : Fin N_f) :
    w j ≤ (P *ᵥ e_coarse) j := by
  obtain ⟨hnonneg, hrow, hsupp⟩ := hCompat
  have h1 : w j ≤ (∑ i : Fin N_c, P j i) * w j := by
    have hge : 0 ≤ (1 - ∑ i : Fin N_c, P j i) * (-w j) :=
      mul_nonneg (sub_nonneg.mpr (hrow j)) (neg_nonneg.mpr (hw j))
    linarith
  calc w j ≤ (∑ i : Fin N_c, P j i) * w j := h1
    _ = ∑ i : Fin N_c, P j i * w j := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin N_c, P j i * e_coarse i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases eq_or_lt_of_le (hnonneg j i) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            ((le_monotoneRestriction_of_subSupp w (hsupp j i hpos)).trans (he i)) hpos.le
    _ = (P *ᵥ e_coarse) j := by simp [mulVec, dotProduct]

/-- Fine-grid obstacle admissibility under sub-compatible prolongation (`∑ P j i ≤ 1`) whenever
`obs ≤ u` componentwise and `e_coarse ≥ R_ℓ^{\max}(obs - u)`. -/
theorem add_prolongation_feasible_of_subCompatible
    {P : Matrix (Fin N_f) (Fin N_c) ℝ}
    {subSupp : Fin N_f → Fin N_c → Prop}
    {hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i}
    (hCompat : IsSubCompatibleProlongation P subSupp)
    {u obs : Fin N_f → ℝ} (hu : ∀ j : Fin N_f, obs j ≤ u j) {e_coarse : Fin N_c → ℝ}
    (he : ∀ i : Fin N_c, monotoneRestriction subSupp hNonempty (obs - u) i ≤ e_coarse i)
    (j : Fin N_f) :
    obs j ≤ (u + P *ᵥ e_coarse) j := by
  have hw := prolongation_ge_of_ge_monotoneRestriction_of_nonpos hCompat
    (fun k ↦ sub_nonpos.mpr (hu k)) he j
  simp only [Pi.add_apply] at hw ⊢
  linarith

/-- Key obstacle domination inequality: if `P` and `subSupp` satisfy
`IsCompatibleProlongation P subSupp` and `e_coarse ≥ R_ℓ^{\max} w` componentwise, then
`w j ≤ (P *ᵥ e_coarse) j` at every fine node `j`. -/
theorem prolongation_ge_of_ge_monotoneRestriction
    {P : Matrix (Fin N_f) (Fin N_c) ℝ}
    {subSupp : Fin N_f → Fin N_c → Prop}
    {hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i}
    (hCompat : IsCompatibleProlongation P subSupp)
    {w : Fin N_f → ℝ} {e_coarse : Fin N_c → ℝ}
    (he : ∀ i : Fin N_c, monotoneRestriction subSupp hNonempty w i ≤ e_coarse i)
    (j : Fin N_f) :
    w j ≤ (P *ᵥ e_coarse) j := by
  obtain ⟨hnonneg, hrow, hsupp⟩ := hCompat
  calc w j = (∑ i : Fin N_c, P j i) * w j := by rw [hrow j, one_mul]
    _ = ∑ i : Fin N_c, P j i * w j := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin N_c, P j i * e_coarse i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases eq_or_lt_of_le (hnonneg j i) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            ((le_monotoneRestriction_of_subSupp w (hsupp j i hpos)).trans (he i)) hpos.le
    _ = (P *ᵥ e_coarse) j := by simp [mulVec, dotProduct]

/-- Fine-grid obstacle admissibility under coarse correction: if
`e_coarse ≥ R_ℓ^{\max} (obs - u)` componentwise, then the prolongated coarse correction
`u + P *ᵥ e_coarse` lies above or equal to the fine obstacle `obs` at every fine node. -/
theorem add_prolongation_feasible_of_coarse_obstacle
    {P : Matrix (Fin N_f) (Fin N_c) ℝ}
    {subSupp : Fin N_f → Fin N_c → Prop}
    {hNonempty : ∀ i : Fin N_c, ∃ j : Fin N_f, subSupp j i}
    (hCompat : IsCompatibleProlongation P subSupp)
    {u obs : Fin N_f → ℝ} {e_coarse : Fin N_c → ℝ}
    (he : ∀ i : Fin N_c, monotoneRestriction subSupp hNonempty (obs - u) i ≤ e_coarse i)
    (j : Fin N_f) :
    obs j ≤ (u + P *ᵥ e_coarse) j := by
  have hw := prolongation_ge_of_ge_monotoneRestriction hCompat he j
  simp only [Pi.sub_apply, Pi.add_apply] at hw ⊢
  linarith

/-- Concrete 1D dyadic P1 finite element witness on `[0, 1]` (`N_c = 3` coarse nodes at
`{0, 1/2, 1}` refined to `N_f = 5` fine nodes at `{0, 1/4, 1/2, 3/4, 1}`), matching Figure 2:
* the standard piecewise-linear dyadic prolongation matrix `P` is compatible with the geometric
  support inclusion `supp_f j ⊆ supp_c i` of the P1 hat functions (`IsCompatibleProlongation`), and
* for a fine obstacle `obs = ![0, 1, 0, 0, 0]` peaking at the midpoint `x = 1/4` above `u = 0`,
  `obs ≤ P *ᵥ (R_ℓ^{\max} obs)` holds at every fine node. -/
theorem exists_compatibleProlongation_witness :
    ∃ (P : Matrix (Fin 5) (Fin 3) ℝ) (subSupp : Fin 5 → Fin 3 → Prop)
      (hNonempty : ∀ i : Fin 3, ∃ j : Fin 5, subSupp j i),
      IsCompatibleProlongation P subSupp ∧
      let obs : Fin 5 → ℝ := ![0, 1, 0, 0, 0]
      ∀ j : Fin 5, obs j ≤ (P *ᵥ monotoneRestriction subSupp hNonempty obs) j := by
  let supp_c : Fin 3 → Set ℝ := ![Set.Icc 0 (1 / 2), Set.Icc 0 1, Set.Icc (1 / 2) 1]
  let supp_f : Fin 5 → Set ℝ :=
    ![Set.Icc 0 (1 / 4), Set.Icc 0 (1 / 2), Set.Icc (1 / 4) (3 / 4),
      Set.Icc (1 / 2) 1, Set.Icc (3 / 4) 1]
  let subSupp : Fin 5 → Fin 3 → Prop := fun j i ↦ supp_f j ⊆ supp_c i
  let P : Matrix (Fin 5) (Fin 3) ℝ :=
    Matrix.of
      ![![1, 0, 0],
        ![1 / 2, 1 / 2, 0],
        ![0, 1, 0],
        ![0, 1 / 2, 1 / 2],
        ![0, 0, 1]]
  have hNonempty : ∀ i : Fin 3, ∃ j : Fin 5, subSupp j i := by
    intro i
    fin_cases i
    · exact ⟨0, Set.Icc_subset_Icc_right (by norm_num)⟩
    · exact ⟨2, Set.Icc_subset_Icc (by norm_num) (by norm_num)⟩
    · exact ⟨4, Set.Icc_subset_Icc_left (by norm_num)⟩
  have hCompat : IsCompatibleProlongation P subSupp := by
    refine ⟨?_, ?_, ?_⟩
    · intro j i
      fin_cases j <;> fin_cases i <;> norm_num [P]
    · intro j
      fin_cases j <;> norm_num [P, Fin.sum_univ_three]
    · intro j i hpos
      fin_cases j <;> fin_cases i <;> norm_num [P] at hpos <;>
        simp only [subSupp, supp_f, supp_c]
      · exact Set.Icc_subset_Icc_right (by norm_num)
      · exact Set.Subset.rfl
      · exact Set.Icc_subset_Icc_right (by norm_num)
      · exact Set.Icc_subset_Icc (by norm_num) (by norm_num)
      · exact Set.Icc_subset_Icc_left (by norm_num)
      · exact Set.Subset.rfl
      · exact Set.Icc_subset_Icc_left (by norm_num)
  refine ⟨P, subSupp, hNonempty, hCompat, fun j ↦ ?_⟩
  let obs : Fin 5 → ℝ := ![0, 1, 0, 0, 0]
  have hfeas := add_prolongation_feasible_of_coarse_obstacle hCompat (u := 0) (obs := obs)
    (e_coarse := monotoneRestriction subSupp hNonempty obs)
    (fun i ↦ by rw [sub_zero]) j
  simpa using hfeas

/-- Witness matching Figure 2: applying the linear weighted restriction
`R = (1 / 2) • Pᵀ` on the 1D dyadic P1 hierarchy fails obstacle admissibility `obs ≤ P *ᵥ (R obs)`
at the fine midpoint node `j = 1` (`1 > 1/2`), demonstrating why monotone restriction `R_ℓ^{\max}`
is needed. -/
theorem weightedRestriction_violates_obstacle_witness :
    let P : Matrix (Fin 5) (Fin 3) ℝ :=
      Matrix.of
        ![![1, 0, 0],
          ![1 / 2, 1 / 2, 0],
          ![0, 1, 0],
          ![0, 1 / 2, 1 / 2],
          ![0, 0, 1]]
    let obs : Fin 5 → ℝ := ![0, 1, 0, 0, 0]
    (P *ᵥ ((1 / 2 : ℝ) • (Pᵀ *ᵥ obs))) 1 = 1 / 4 ∧
      ¬ (obs 1 ≤ (P *ᵥ ((1 / 2 : ℝ) • (Pᵀ *ᵥ obs))) 1) := by
  intro P obs
  have hval : (P *ᵥ ((1 / 2 : ℝ) • (Pᵀ *ᵥ obs))) 1 = 1 / 4 := by
    simp [P, obs, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num [obs]

end FeasibilityPreservation

/-! ### 4. Multigrid V-Cycle with Monotone Restriction $\mathrm{VCMR}_{k,k_0,\ell}^m$ -/

section VCMRAlgorithm

/-- `k`-fold projected Richardson smoothing iteration `(projectedRichardsonStep A f obs ω)^[k] u`
started from an arbitrary initial iterate `u`. -/
def projectedRichardsonSmooth {N : ℕ} (k : ℕ) (ω : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (f obs u : Fin N → ℝ) : Fin N → ℝ :=
  (projectedRichardsonStep A f obs ω)^[k] u

/-- Definitional unfolding of `projectedRichardsonSmooth`. -/
theorem projectedRichardsonSmooth_def {N : ℕ} (k : ℕ) (ω : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (f obs u : Fin N → ℝ) :
    projectedRichardsonSmooth k ω A f obs u =
      (projectedRichardsonStep A f obs ω)^[k] u :=
  rfl

/-- `projectedRichardsonSmooth` preserves obstacle admissibility `obs ≤ u` for any step count
`k`. -/
theorem le_projectedRichardsonSmooth_of_le {N : ℕ} (k : ℕ) (ω : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (f obs u : Fin N → ℝ)
    (hu : ∀ i : Fin N, obs i ≤ u i) (i : Fin N) :
    obs i ≤ projectedRichardsonSmooth k ω A f obs u i := by
  induction k generalizing u with
  | zero => exact hu i
  | succ k ih =>
    rw [projectedRichardsonSmooth_def, Function.iterate_succ_apply]
    exact ih (projectedRichardsonStep A f obs ω u)
      (obstacle_le_projectedRichardsonStep A f obs ω u)

/-- Multilevel finite element hierarchy of depth `L` (`L + 1` levels indexed by `Fin (L + 1)`),
bundling level dimensions `N`, prolongation matrices `P`, and restriction operators `R`. -/
structure MultigridHierarchy (L : ℕ) where
  /-- Number of finite-element degrees of freedom on each grid level `ℓ`. -/
  N : Fin (L + 1) → ℕ
  /-- Prolongation matrix from coarse level `ℓ` to fine level `ℓ + 1`. -/
  P : (ℓ : Fin L) → Matrix (Fin (N ℓ.succ)) (Fin (N ℓ.castSucc)) ℝ
  /-- Restriction operator from fine level `ℓ + 1` to coarse level `ℓ`. -/
  R : (ℓ : Fin L) → (Fin (N ℓ.succ) → ℝ) → (Fin (N ℓ.castSucc) → ℝ)

/-- Monotone compatibility of a `MultigridHierarchy`: at each refinement level `ℓ : Fin L`,
`H.P ℓ` and `H.R ℓ` are induced by a common support-inclusion relation `subSupp` satisfying
`IsCompatibleProlongation (H.P ℓ) subSupp` and `H.R ℓ = monotoneRestriction subSupp hNonempty`. -/
def MultigridHierarchy.IsMonotoneCompatible {L : ℕ} (H : MultigridHierarchy L) : Prop :=
  ∀ ℓ : Fin L,
    ∃ (subSupp : Fin (H.N ℓ.succ) → Fin (H.N ℓ.castSucc) → Prop)
      (hNonempty : ∀ i : Fin (H.N ℓ.castSucc), ∃ j : Fin (H.N ℓ.succ), subSupp j i),
      IsCompatibleProlongation (H.P ℓ) subSupp ∧
        H.R ℓ = monotoneRestriction subSupp hNonempty

/-- Sub-monotone compatibility of a `MultigridHierarchy`: at each refinement level `ℓ : Fin L`,
`H.P ℓ` and `H.R ℓ` are induced by a common support-inclusion relation `subSupp` satisfying
`IsSubCompatibleProlongation (H.P ℓ) subSupp` and
`H.R ℓ = monotoneRestriction subSupp hNonempty`. -/
def MultigridHierarchy.IsSubMonotoneCompatible {L : ℕ} (H : MultigridHierarchy L) : Prop :=
  ∀ ℓ : Fin L,
    ∃ (subSupp : Fin (H.N ℓ.succ) → Fin (H.N ℓ.castSucc) → Prop)
      (hNonempty : ∀ i : Fin (H.N ℓ.castSucc), ∃ j : Fin (H.N ℓ.succ), subSupp j i),
      IsSubCompatibleProlongation (H.P ℓ) subSupp ∧
        H.R ℓ = monotoneRestriction subSupp hNonempty

/-- Every `IsMonotoneCompatible` hierarchy satisfies `IsSubMonotoneCompatible`. -/
theorem MultigridHierarchy.IsMonotoneCompatible.toSub {L : ℕ} {H : MultigridHierarchy L}
    (h : H.IsMonotoneCompatible) : H.IsSubMonotoneCompatible := by
  intro ℓ
  obtain ⟨subSupp, hNe, hP, hR⟩ := h ℓ
  exact ⟨subSupp, hNe, hP.toSubCompatible, hR⟩

/-- Recursive level-indexed kernel for `vcmrStep`. -/
def vcmrStepLevel {L : ℕ} (H : MultigridHierarchy L) (k k₀ : ℕ) (ω : ℝ)
    (ℓVal : ℕ) (hℓ : ℓVal < L + 1)
    (u f : Fin (H.N ⟨ℓVal, hℓ⟩) → ℝ)
    (A : Matrix (Fin (H.N ⟨ℓVal, hℓ⟩)) (Fin (H.N ⟨ℓVal, hℓ⟩)) ℝ)
    (obs : Fin (H.N ⟨ℓVal, hℓ⟩) → ℝ) :
    Fin (H.N ⟨ℓVal, hℓ⟩) → ℝ :=
  match ℓVal, hℓ, u, f, A, obs with
  | 0, _, u, f, A, obs =>
      let u₁ := projectedRichardsonSmooth k ω A f obs u
      let u₂ := projectedRichardsonSmooth k₀ ω A f obs u₁
      projectedRichardsonSmooth k ω A f obs u₂
  | ℓ + 1, hℓ, u, f, A, obs =>
      let ℓFin : Fin L := ⟨ℓ, Nat.lt_of_succ_lt_succ hℓ⟩
      let hEq : H.N ⟨ℓ + 1, hℓ⟩ = H.N ℓFin.succ := rfl
      let u₁ : Fin (H.N ℓFin.succ) → ℝ :=
        projectedRichardsonSmooth k ω (hEq ▸ A) (hEq ▸ f) (hEq ▸ obs) (hEq ▸ u)
      let obs_c := H.R ℓFin ((hEq ▸ obs) - u₁)
      let r_c := (H.P ℓFin)ᵀ *ᵥ ((hEq ▸ f) - (hEq ▸ A) *ᵥ u₁)
      let A_c := (H.P ℓFin)ᵀ * (hEq ▸ A) * H.P ℓFin
      let e_c := vcmrStepLevel H k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ) 0 r_c A_c obs_c
      let u₂ : Fin (H.N ℓFin.succ) → ℝ := u₁ + H.P ℓFin *ᵥ e_c
      hEq.symm ▸ projectedRichardsonSmooth k ω (hEq ▸ A) (hEq ▸ f) (hEq ▸ obs) u₂

/-- Definitional unfolding of `vcmrStepLevel` at base level `0`. -/
theorem vcmrStepLevel_zero_def {L : ℕ} (H : MultigridHierarchy L) (k k₀ : ℕ) (ω : ℝ)
    (hℓ : 0 < L + 1) (u f : Fin (H.N ⟨0, hℓ⟩) → ℝ)
    (A : Matrix (Fin (H.N ⟨0, hℓ⟩)) (Fin (H.N ⟨0, hℓ⟩)) ℝ)
    (obs : Fin (H.N ⟨0, hℓ⟩) → ℝ) :
    vcmrStepLevel H k k₀ ω 0 hℓ u f A obs =
      projectedRichardsonSmooth k ω A f obs
        (projectedRichardsonSmooth k₀ ω A f obs (projectedRichardsonSmooth k ω A f obs u)) := by
  rfl

/-- Definitional unfolding of `vcmrStepLevel` at recursive level `ℓ + 1`. -/
theorem vcmrStepLevel_succ_def {L : ℕ} (H : MultigridHierarchy L) (k k₀ : ℕ) (ω : ℝ)
    (ℓ : ℕ) (hℓ : ℓ + 1 < L + 1)
    (u f : Fin (H.N ⟨ℓ + 1, hℓ⟩) → ℝ)
    (A : Matrix (Fin (H.N ⟨ℓ + 1, hℓ⟩)) (Fin (H.N ⟨ℓ + 1, hℓ⟩)) ℝ)
    (obs : Fin (H.N ⟨ℓ + 1, hℓ⟩) → ℝ) :
    let ℓFin : Fin L := ⟨ℓ, Nat.lt_of_succ_lt_succ hℓ⟩
    let hEq : H.N ⟨ℓ + 1, hℓ⟩ = H.N ℓFin.succ := rfl
    let u₁ : Fin (H.N ℓFin.succ) → ℝ :=
      projectedRichardsonSmooth k ω (hEq ▸ A) (hEq ▸ f) (hEq ▸ obs) (hEq ▸ u)
    let obs_c := H.R ℓFin ((hEq ▸ obs) - u₁)
    let r_c := (H.P ℓFin)ᵀ *ᵥ ((hEq ▸ f) - (hEq ▸ A) *ᵥ u₁)
    let A_c := (H.P ℓFin)ᵀ * (hEq ▸ A) * H.P ℓFin
    let e_c := vcmrStepLevel H k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ) 0 r_c A_c obs_c
    let u₂ : Fin (H.N ℓFin.succ) → ℝ := u₁ + H.P ℓFin *ᵥ e_c
    vcmrStepLevel H k k₀ ω (ℓ + 1) hℓ u f A obs =
      hEq.symm ▸ projectedRichardsonSmooth k ω (hEq ▸ A) (hEq ▸ f) (hEq ▸ obs) u₂ := by
  rfl

/-- Single multigrid V-cycle with monotone restriction `\mathrm{VC}_{k_0, k}^\ell`
(`\label{alg: vcmr}` and Appendix A): applies `k` pre-smoothing steps, solves on level `0` via
`k₀` smoothing steps or recursively solves the restricted defect problem on level `ℓ - 1`, adds
the prolongated coarse correction, and applies `k` post-smoothing steps. -/
def vcmrStep {L : ℕ} (H : MultigridHierarchy L) (k k₀ : ℕ) (ω : ℝ)
    (ℓ : Fin (L + 1)) (u f : Fin (H.N ℓ) → ℝ)
    (A : Matrix (Fin (H.N ℓ)) (Fin (H.N ℓ)) ℝ) (obs : Fin (H.N ℓ) → ℝ) :
    Fin (H.N ℓ) → ℝ :=
  vcmrStepLevel H k k₀ ω ℓ.1 ℓ.2 u f A obs

/-- `m`-fold iteration of the multigrid V-cycle with monotone restriction
`\mathrm{VCMR}_{k,k_0,\ell}^m`. -/
def vcmrIter {L : ℕ} (H : MultigridHierarchy L) (m k k₀ : ℕ) (ω : ℝ)
    (ℓ : Fin (L + 1)) (u f : Fin (H.N ℓ) → ℝ)
    (A : Matrix (Fin (H.N ℓ)) (Fin (H.N ℓ)) ℝ) (obs : Fin (H.N ℓ) → ℝ) :
    Fin (H.N ℓ) → ℝ :=
  (fun v ↦ vcmrStep H k k₀ ω ℓ v f A obs)^[m] u

/-- Definitional unfolding of `vcmrIter`. -/
theorem vcmrIter_def {L : ℕ} (H : MultigridHierarchy L) (m k k₀ : ℕ) (ω : ℝ)
    (ℓ : Fin (L + 1)) (u f : Fin (H.N ℓ) → ℝ)
    (A : Matrix (Fin (H.N ℓ)) (Fin (H.N ℓ)) ℝ) (obs : Fin (H.N ℓ) → ℝ) :
    vcmrIter H m k k₀ ω ℓ u f A obs =
      (fun v ↦ vcmrStep H k k₀ ω ℓ v f A obs)^[m] u :=
  rfl

private theorem vcmrStepLevel_feasible_of_sub {L : ℕ} {H : MultigridHierarchy L}
    (hCompat : H.IsSubMonotoneCompatible) (k k₀ : ℕ) (ω : ℝ) :
    ∀ (ℓVal : ℕ) (hℓ : ℓVal < L + 1)
      (u f : Fin (H.N ⟨ℓVal, hℓ⟩) → ℝ)
      (A : Matrix (Fin (H.N ⟨ℓVal, hℓ⟩)) (Fin (H.N ⟨ℓVal, hℓ⟩)) ℝ)
      (obs : Fin (H.N ⟨ℓVal, hℓ⟩) → ℝ),
      (∀ j : Fin (H.N ⟨ℓVal, hℓ⟩), obs j ≤ u j) →
      ∀ j : Fin (H.N ⟨ℓVal, hℓ⟩), obs j ≤ vcmrStepLevel H k k₀ ω ℓVal hℓ u f A obs j
  | 0, _, u, f, A, obs, hu, j => by
    dsimp only [vcmrStepLevel]
    have hu₁ := le_projectedRichardsonSmooth_of_le k ω A f obs u hu
    have hu₂ := le_projectedRichardsonSmooth_of_le k₀ ω A f obs _ hu₁
    exact le_projectedRichardsonSmooth_of_le k ω A f obs _ hu₂ j
  | ℓ + 1, hℓ, u, f, A, obs, hu, j => by
    dsimp only [vcmrStepLevel]
    let ℓFin : Fin L := ⟨ℓ, Nat.lt_of_succ_lt_succ hℓ⟩
    let hEq : H.N ⟨ℓ + 1, hℓ⟩ = H.N ℓFin.succ := rfl
    let u₁ : Fin (H.N ℓFin.succ) → ℝ :=
      projectedRichardsonSmooth k ω (hEq ▸ A) (hEq ▸ f) (hEq ▸ obs) (hEq ▸ u)
    have hu₁ : ∀ j' : Fin (H.N ℓFin.succ), (hEq ▸ obs) j' ≤ u₁ j' :=
      le_projectedRichardsonSmooth_of_le k ω (hEq ▸ A) (hEq ▸ f) (hEq ▸ obs) (hEq ▸ u)
        (fun j' ↦ hu j')
    obtain ⟨subSupp, hNonempty, hPCompat, hReq⟩ := hCompat ℓFin
    let obs_c := H.R ℓFin ((hEq ▸ obs) - u₁)
    let r_c := (H.P ℓFin)ᵀ *ᵥ ((hEq ▸ f) - (hEq ▸ A) *ᵥ u₁)
    let A_c := (H.P ℓFin)ᵀ * (hEq ▸ A) * H.P ℓFin
    have hobs_c_nonpos : ∀ i : Fin (H.N ℓFin.castSucc),
        obs_c i ≤ (0 : Fin (H.N ℓFin.castSucc) → ℝ) i := by
      intro i
      dsimp only [obs_c]
      rw [hReq, monotoneRestriction_le_iff]
      intro j' _
      simp only [Pi.sub_apply, Pi.zero_apply, sub_nonpos]
      exact hu₁ j'
    have he_c : ∀ i : Fin (H.N ℓFin.castSucc),
        monotoneRestriction subSupp hNonempty ((hEq ▸ obs) - u₁) i ≤
          vcmrStepLevel H k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ) 0 r_c A_c obs_c i := by
      intro i
      rw [← hReq]
      exact vcmrStepLevel_feasible_of_sub hCompat k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ)
        0 r_c A_c obs_c hobs_c_nonpos i
    have hu₂ : ∀ j' : Fin (H.N ℓFin.succ),
        (hEq ▸ obs) j' ≤
          (u₁ + H.P ℓFin *ᵥ
            vcmrStepLevel H k k₀ ω ℓ (Nat.lt_of_succ_lt hℓ) 0 r_c A_c obs_c) j' :=
      add_prolongation_feasible_of_subCompatible hPCompat hu₁ he_c
    exact le_projectedRichardsonSmooth_of_le k ω (hEq ▸ A) (hEq ▸ f) (hEq ▸ obs) _ hu₂ j

/-- Obstacle admissibility preservation of a single V-cycle `vcmrStep` under sub-monotone
compatibility (`∑ P j i ≤ 1`). -/
theorem vcmrStep_feasible_of_subCompatible {L : ℕ} {H : MultigridHierarchy L}
    (hCompat : H.IsSubMonotoneCompatible) (k k₀ : ℕ) (ω : ℝ)
    (ℓ : Fin (L + 1)) (u f : Fin (H.N ℓ) → ℝ)
    (A : Matrix (Fin (H.N ℓ)) (Fin (H.N ℓ)) ℝ) (obs : Fin (H.N ℓ) → ℝ)
    (hu : ∀ j : Fin (H.N ℓ), obs j ≤ u j) (j : Fin (H.N ℓ)) :
    obs j ≤ vcmrStep H k k₀ ω ℓ u f A obs j :=
  vcmrStepLevel_feasible_of_sub hCompat k k₀ ω ℓ.1 ℓ.2 u f A obs hu j

/-- Obstacle admissibility preservation of `vcmrIter` under sub-monotone compatibility
(`∑ P j i ≤ 1`). -/
theorem vcmrIter_feasible_of_subCompatible {L : ℕ} {H : MultigridHierarchy L}
    (hCompat : H.IsSubMonotoneCompatible) (m k k₀ : ℕ) (ω : ℝ)
    (ℓ : Fin (L + 1)) (u f : Fin (H.N ℓ) → ℝ)
    (A : Matrix (Fin (H.N ℓ)) (Fin (H.N ℓ)) ℝ) (obs : Fin (H.N ℓ) → ℝ)
    (hu : ∀ j : Fin (H.N ℓ), obs j ≤ u j) (j : Fin (H.N ℓ)) :
    obs j ≤ vcmrIter H m k k₀ ω ℓ u f A obs j := by
  induction m generalizing u with
  | zero => exact hu j
  | succ m ih =>
    rw [vcmrIter_def, Function.iterate_succ_apply]
    exact ih (vcmrStep H k k₀ ω ℓ u f A obs)
      (vcmrStep_feasible_of_subCompatible hCompat k k₀ ω ℓ u f A obs hu)

/-- Obstacle admissibility preservation of a single V-cycle `vcmrStep`: if `H` is monotone
compatible and `obs ≤ u` componentwise, then `obs ≤ vcmrStep H k k₀ ω ℓ u f A obs`. -/
theorem vcmrStep_feasible {L : ℕ} {H : MultigridHierarchy L}
    (hCompat : H.IsMonotoneCompatible) (k k₀ : ℕ) (ω : ℝ)
    (ℓ : Fin (L + 1)) (u f : Fin (H.N ℓ) → ℝ)
    (A : Matrix (Fin (H.N ℓ)) (Fin (H.N ℓ)) ℝ) (obs : Fin (H.N ℓ) → ℝ)
    (hu : ∀ j : Fin (H.N ℓ), obs j ≤ u j) (j : Fin (H.N ℓ)) :
    obs j ≤ vcmrStep H k k₀ ω ℓ u f A obs j :=
  vcmrStep_feasible_of_subCompatible hCompat.toSub k k₀ ω ℓ u f A obs hu j

/-- Obstacle admissibility preservation of the `m`-fold multigrid V-cycle `vcmrIter`: if `H` is
monotone compatible and `obs ≤ u` componentwise, then `obs ≤ vcmrIter H m k k₀ ω ℓ u f A obs`. -/
theorem vcmrIter_feasible {L : ℕ} {H : MultigridHierarchy L}
    (hCompat : H.IsMonotoneCompatible) (m k k₀ : ℕ) (ω : ℝ)
    (ℓ : Fin (L + 1)) (u f : Fin (H.N ℓ) → ℝ)
    (A : Matrix (Fin (H.N ℓ)) (Fin (H.N ℓ)) ℝ) (obs : Fin (H.N ℓ) → ℝ)
    (hu : ∀ j : Fin (H.N ℓ), obs j ≤ u j) (j : Fin (H.N ℓ)) :
    obs j ≤ vcmrIter H m k k₀ ω ℓ u f A obs j :=
  vcmrIter_feasible_of_subCompatible hCompat.toSub m k k₀ ω ℓ u f A obs hu j

end VCMRAlgorithm

end Papers.arxiv_2504_05026
