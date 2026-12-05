module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, "Network Behavioral-Feedback SIR Epidemic Model",
   arXiv:2507.03852, https://arxiv.org/abs/2507.03852. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Network Behavioral-Feedback SIR Epidemic Model: Well-Posedness and Basic Properties

This module formalizes the Network Behavioral-Feedback Susceptible-Infected-Recovered (NBF-SIR)
epidemic model, its state-space regions, local rank-one and behavioral-feedback interaction
matrices, and global well-posedness and qualitative properties under standard Lean axioms.

Matrix-valued smoothness `ContDiffOn ℝ n A (unitCube ι)` uses Mathlib's scoped entrywise supremum
norm `Matrix.Norms.Elementwise` from `Mathlib.Analysis.Matrix.Normed`.

## Main declarations

* `unitBox`, `unitCube`, `feasibleSet`, `equilibriaSet`: the unit box $[0, 1]^n$, the unit cube
  $[0, 1]^{2n}$, the feasible epidemic region $\mathcal{S} = \{(x, y) \in [0, 1]^{2n} : x + y \le
  \mathbf{1}\}$, and the disease-free equilibria $\mathcal{S}^* = \{(x^*, \mathbf{0}) : x^* \in
  [0, 1]^n\}$, together with compactness, convexity, and unique-differentiability lemmas.
* `scaledMatrix`, `nbfField`: left diagonal scaling $[x] M$ and the NBF-SIR vector field
  $(-[x] A(x, y) y,\, [x] A(x, y) y - \gamma y)$, with regularity and Lipschitz bounds on
  `unitCube ι`.
* `localRankOneMatrix`, `feedbackMatrix`: local rank-one interaction matrices
  $A_{ij}(x, y) = g_i(x_i) f_j(y_j)$ and behavioral-feedback matrices
  $A_{ij}(x, y) = g_i(x_i) / (1 + \alpha y_j)$.
* `nbf_exists_globalForwardODESol`, `nbf_eqOn_Ici_of_isGlobalForwardODESol`,
  `nbf_existsUnique_globalForwardODESol`, `nbfSolution`: global forward existence, uniqueness, and
  `ContDiffOn ℝ 1` regularity inside `feasibleSet ι` via global Lipschitz clamping and Lyapunov
  invariance.
* `nbf_x_antitoneOn`, `nbf_x_eq_mul_exp_neg_integral`, `nbf_x_pos_iff`, `nbf_forall_x_pos_iff`,
  `nbf_y_ge_mul_exp_neg`, `nbf_y_pos_of_pos`, `nbf_equilibria_iff`, `nbf_tendsto_zero_snd`,
  `nbf_exists_tendsto_equilibrium`: monotonicity, integral representation, positivity preservation,
  disease-free equilibrium characterization, and asymptotic convergence.
* `nbf_feedback_finTwo_sanity`: non-vacuity witness for a two-node behavioral-feedback system.

## Source correspondence

* Section `\label{sec:2}`: `unitBox`, `unitCube`, `feasibleSet`, `equilibriaSet`, `scaledMatrix`,
  `nbfField`.
* Example `\label{ex1}`: `localRankOneMatrix`, `feedbackMatrix`, and their nonnegativity and
  regularity properties.
* Proposition `\label{prop:basic}` and Appendix `\label{app}`:
  - Part (i): `nbf_exists_globalForwardODESol`, `nbf_eqOn_Ici_of_isGlobalForwardODESol`,
    `nbf_existsUnique_globalForwardODESol`, `nbfSolution`.
  - Part (ii): `nbf_x_antitoneOn`, `nbf_x_eq_mul_exp_neg_integral`, `nbf_x_pos_iff`,
    `nbf_forall_x_pos_iff`.
  - Part (iii): `nbf_y_ge_mul_exp_neg`, `nbf_y_pos_of_pos`.
  - Part (iv): `nbf_equilibria_iff`.
  - Part (v): `nbf_tendsto_zero_snd`, `nbf_exists_tendsto_equilibrium`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise NNReal Topology

namespace Papers.arxiv_2507_03852

/-! ## 1. State-Space Regions and Matrix Diagonal Scaling -/

section Regions

/-- The closed unit box `[0, 1]^ι` of susceptible or infected subpopulation fractions. -/
def unitBox (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, x i ∈ Icc 0 1}

/-- Defining equality for `unitBox`. -/
theorem unitBox_def (ι : Type*) : unitBox ι = {x : ι → ℝ | ∀ i, x i ∈ Icc 0 1} :=
  rfl

/-- Coordinatewise membership characterization for `unitBox`. -/
@[simp, grind =]
theorem mem_unitBox {ι : Type*} {x : ι → ℝ} : x ∈ unitBox ι ↔ ∀ i, x i ∈ Icc 0 1 :=
  Iff.rfl

private theorem unitBox_eq_univ_pi (ι : Type*) :
    unitBox ι = univ.pi (fun _ : ι ↦ Icc (0 : ℝ) 1) := by
  ext x
  simp only [mem_unitBox, mem_univ_pi]

/-- The unit box `unitBox ι` is compact in the product topology. -/
theorem isCompact_unitBox (ι : Type*) : IsCompact (unitBox ι) := by
  rw [unitBox_eq_univ_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The unit box `unitBox ι` is convex. -/
theorem convex_unitBox (ι : Type*) : Convex ℝ (unitBox ι) := by
  rw [unitBox_eq_univ_pi]
  exact convex_pi fun _ _ ↦ convex_Icc 0 1

/-- The unit box `unitBox ι` has the unique differentiability property. -/
theorem uniqueDiffOn_unitBox (ι : Type*) : UniqueDiffOn ℝ (unitBox ι) := by
  rw [unitBox_eq_univ_pi]
  exact UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc_zero_one

/-- The unit cube `[0, 1]^ι × [0, 1]^ι` on which the interaction matrix `A(x, y)` is defined. -/
def unitCube (ι : Type*) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {z | z.1 ∈ unitBox ι ∧ z.2 ∈ unitBox ι}

/-- Defining equality for `unitCube`. -/
theorem unitCube_def (ι : Type*) :
    unitCube ι = {z : (ι → ℝ) × (ι → ℝ) | z.1 ∈ unitBox ι ∧ z.2 ∈ unitBox ι} :=
  rfl

/-- Membership characterization for `unitCube`. -/
@[simp, grind =]
theorem mem_unitCube {ι : Type*} {z : (ι → ℝ) × (ι → ℝ)} :
    z ∈ unitCube ι ↔ z.1 ∈ unitBox ι ∧ z.2 ∈ unitBox ι :=
  Iff.rfl

/-- Product decomposition `unitCube ι = unitBox ι ×ˢ unitBox ι`. -/
theorem unitCube_eq_prod (ι : Type*) : unitCube ι = unitBox ι ×ˢ unitBox ι :=
  rfl

/-- The unit cube `unitCube ι` is compact. -/
theorem isCompact_unitCube (ι : Type*) : IsCompact (unitCube ι) :=
  (isCompact_unitBox ι).prod (isCompact_unitBox ι)

/-- The unit cube `unitCube ι` is convex. -/
theorem convex_unitCube (ι : Type*) : Convex ℝ (unitCube ι) :=
  (convex_unitBox ι).prod (convex_unitBox ι)

/-- The unit cube `unitCube ι` has the unique differentiability property. -/
theorem uniqueDiffOn_unitCube (ι : Type*) : UniqueDiffOn ℝ (unitCube ι) :=
  (uniqueDiffOn_unitBox ι).prod (uniqueDiffOn_unitBox ι)

/-- The feasible epidemic state space `{(x, y) ∈ [0, 1]^ι × [0, 1]^ι | ∀ i, x i + y i ≤ 1}`. -/
def feasibleSet (ι : Type*) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {z ∈ unitCube ι | ∀ i, z.1 i + z.2 i ≤ 1}

/-- Defining equality for `feasibleSet`. -/
theorem feasibleSet_def (ι : Type*) :
    feasibleSet ι = {z ∈ unitCube ι | ∀ i, z.1 i + z.2 i ≤ 1} :=
  rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet {ι : Type*} {z : (ι → ℝ) × (ι → ℝ)} :
    z ∈ feasibleSet ι ↔ z ∈ unitCube ι ∧ ∀ i, z.1 i + z.2 i ≤ 1 :=
  Iff.rfl

/-- Every feasible state lies in the unit cube `unitCube ι`. -/
theorem feasibleSet_subset_unitCube (ι : Type*) : feasibleSet ι ⊆ unitCube ι :=
  fun _ hz ↦ hz.1

/-- The feasible state space `feasibleSet ι` is compact. -/
theorem isCompact_feasibleSet (ι : Type*) : IsCompact (feasibleSet ι) := by
  have hcl : IsClosed {z : (ι → ℝ) × (ι → ℝ) | ∀ i, z.1 i + z.2 i ≤ 1} := by
    have heq : {z : (ι → ℝ) × (ι → ℝ) | ∀ i, z.1 i + z.2 i ≤ 1} =
        ⋂ i : ι, (fun z : (ι → ℝ) × (ι → ℝ) ↦ z.1 i + z.2 i) ⁻¹' Iic 1 := by
      ext z; simp
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_Iic.preimage ?_
    exact ((continuous_apply i).comp continuous_fst).add
      ((continuous_apply i).comp continuous_snd)
  exact (isCompact_unitCube ι).inter_right hcl

/-- The feasible state space `feasibleSet ι` is convex. -/
theorem convex_feasibleSet (ι : Type*) : Convex ℝ (feasibleSet ι) := by
  have hlin : Convex ℝ {z : (ι → ℝ) × (ι → ℝ) | ∀ i, z.1 i + z.2 i ≤ 1} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab i
    calc
      (a • z₁ + b • z₂).1 i + (a • z₁ + b • z₂).2 i
        = a * (z₁.1 i + z₁.2 i) + b * (z₂.1 i + z₂.2 i) := by
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hz₁ i) ha) (mul_le_mul_of_nonneg_left (hz₂ i) hb)
      _ = 1 := by linarith
  exact (convex_unitCube ι).inter hlin

/-- The disease-free equilibrium manifold `{(x, 0) | x ∈ unitBox ι}`. -/
def equilibriaSet (ι : Type*) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {z | z.1 ∈ unitBox ι ∧ z.2 = 0}

/-- Defining equality for `equilibriaSet`. -/
theorem equilibriaSet_def (ι : Type*) :
    equilibriaSet ι = {z : (ι → ℝ) × (ι → ℝ) | z.1 ∈ unitBox ι ∧ z.2 = 0} :=
  rfl

/-- Membership characterization for `equilibriaSet`. -/
@[simp, grind =]
theorem mem_equilibriaSet {ι : Type*} {z : (ι → ℝ) × (ι → ℝ)} :
    z ∈ equilibriaSet ι ↔ z.1 ∈ unitBox ι ∧ z.2 = 0 :=
  Iff.rfl

/-- Every disease-free equilibrium in `equilibriaSet ι` is a feasible state. -/
theorem equilibriaSet_subset_feasibleSet (ι : Type*) : equilibriaSet ι ⊆ feasibleSet ι := by
  rintro ⟨x, y⟩ ⟨hx, rfl⟩
  exact ⟨⟨hx, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩, fun i ↦ by simpa using (hx i).2⟩

/-- The disease-free equilibrium set `equilibriaSet ι` is compact. -/
theorem isCompact_equilibriaSet (ι : Type*) : IsCompact (equilibriaSet ι) := by
  have heq : equilibriaSet ι = unitBox ι ×ˢ {(0 : ι → ℝ)} := by
    ext ⟨x, y⟩; simp
  rw [heq]
  exact (isCompact_unitBox ι).prod isCompact_singleton

/-- Left diagonal scaling `[x] M` of a matrix `M` by a vector `x`, with `(i, j)`-entry
`x i * M i j`. -/
def scaledMatrix {ι : Type*} (x : ι → ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ x i * M i j

/-- Defining equality for `scaledMatrix`. -/
theorem scaledMatrix_def {ι : Type*} (x : ι → ℝ) (M : Matrix ι ι ℝ) :
    scaledMatrix x M = Matrix.of fun i j ↦ x i * M i j :=
  rfl

/-- Entrywise evaluation formula for `scaledMatrix`. -/
@[simp, grind =]
theorem scaledMatrix_apply {ι : Type*} (x : ι → ℝ) (M : Matrix ι ι ℝ) (i j : ι) :
    scaledMatrix x M i j = x i * M i j :=
  rfl

/-- Left diagonal scaling equals matrix multiplication by `Matrix.diagonal x`. -/
theorem scaledMatrix_eq_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (M : Matrix ι ι ℝ) : scaledMatrix x M = Matrix.diagonal x * M := by
  ext i j
  rw [scaledMatrix_apply, Matrix.diagonal_mul]

/-- Matrix-vector action of `scaledMatrix x M` on `y`. -/
theorem scaledMatrix_mulVec {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (M : Matrix ι ι ℝ) (y : ι → ℝ) (i : ι) :
    (scaledMatrix x M *ᵥ y) i = x i * (M *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct, scaledMatrix_apply, Finset.mul_sum, mul_assoc]

/-- Entrywise nonnegativity of `scaledMatrix x M` when `x` and `M` are entrywise nonnegative. -/
theorem scaledMatrix_nonneg {ι : Type*} {x : ι → ℝ} {M : Matrix ι ι ℝ}
    (hx : ∀ i, 0 ≤ x i) (hM : ∀ i j, 0 ≤ M i j) (i j : ι) :
    0 ≤ scaledMatrix x M i j :=
  mul_nonneg (hx i) (hM i j)

end Regions

/-! ## 2. NBF-SIR Vector Field and Example 1 Interaction Matrices -/

section VectorField

/-- The autonomous NBF-SIR vector field `(-(scaledMatrix z.1 (A z) *ᵥ z.2),
scaledMatrix z.1 (A z) *ᵥ z.2 - γ • z.2)` associated with interaction matrix map `A` and
recovery rate `γ`. -/
def nbfField {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (-(scaledMatrix z.1 (A z) *ᵥ z.2), scaledMatrix z.1 (A z) *ᵥ z.2 - γ • z.2)

/-- Defining equality for `nbfField`. -/
theorem nbfField_def {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    nbfField A γ z =
      (-(scaledMatrix z.1 (A z) *ᵥ z.2), scaledMatrix z.1 (A z) *ᵥ z.2 - γ • z.2) :=
  rfl

/-- Coordinatewise first (`ẋ_i`) component of `nbfField`. -/
@[simp, grind =]
theorem nbfField_fst_apply {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (z : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    (nbfField A γ z).1 i = -(z.1 i * ∑ j, A z i j * z.2 j) := by
  rw [nbfField_def]
  dsimp only
  rw [Pi.neg_apply, scaledMatrix_mulVec, Matrix.mulVec, dotProduct]

/-- Coordinatewise second (`ẏ_i`) component of `nbfField`. -/
@[simp, grind =]
theorem nbfField_snd_apply {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (z : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    (nbfField A γ z).2 i = z.1 i * ∑ j, A z i j * z.2 j - γ * z.2 i := by
  rw [nbfField_def]
  dsimp only
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scaledMatrix_mulVec, Matrix.mulVec, dotProduct]

/-- The NBF-SIR vector field preserves `ContDiffOn ℝ n` regularity of `A` on `unitCube ι`. -/
theorem contDiffOn_nbfField {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {n : WithTop ℕ∞}
    (hAn : ContDiffOn ℝ n A (unitCube ι)) :
    ContDiffOn ℝ n (nbfField A γ) (unitCube ι) := by
  have hA_ij : ∀ i j : ι, ContDiffOn ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ A z i j) (unitCube ι) :=
    fun i j ↦ (contDiffOn_pi.mp ((contDiffOn_pi.mp hAn) i)) j
  have hx_i : ∀ i : ι, ContDiffOn ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ z.1 i) (unitCube ι) :=
    fun i ↦ ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))).contDiff.contDiffOn
  have hy_j : ∀ j : ι, ContDiffOn ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ z.2 j) (unitCube ι) :=
    fun j ↦ ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))).contDiff.contDiffOn
  have hterm : ∀ i : ι, ContDiffOn ℝ n
      (fun z : (ι → ℝ) × (ι → ℝ) ↦ z.1 i * ∑ j : ι, A z i j * z.2 j) (unitCube ι) :=
    fun i ↦ (hx_i i).mul (ContDiffOn.sum fun j _ ↦ (hA_ij i j).mul (hy_j j))
  refine ContDiffOn.prodMk (contDiffOn_pi' fun i ↦ ?_) (contDiffOn_pi' fun i ↦ ?_)
  · exact (hterm i).neg.congr fun z _ ↦ nbfField_fst_apply A γ z i
  · exact ((hterm i).sub (contDiffOn_const.mul (hy_j i))).congr fun z _ ↦
      nbfField_snd_apply A γ z i

/-- Since `unitCube ι` is compact and convex, `C^1` regularity of `A` on `unitCube ι` implies
`nbfField A γ` is Lipschitz on `unitCube ι`. -/
theorem lipschitzOnWith_nbfField {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (nbfField A γ) (unitCube ι) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ by
      simp [Subsingleton.elim z₁ z₂]⟩
  · exact (contDiffOn_nbfField hAc1).exists_lipschitzOnWith one_ne_zero
      (convex_unitCube ι) (isCompact_unitCube ι)

/-- Local rank-one interaction matrix `A_{ij}(x, y) = g_i(x_i) f_j(y_j)`. -/
def localRankOneMatrix {ι : Type*} (g f : ι → ℝ → ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ g i (z.1 i) * f j (z.2 j)

/-- Defining equality for `localRankOneMatrix`. -/
theorem localRankOneMatrix_def {ι : Type*} (g f : ι → ℝ → ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    localRankOneMatrix g f z = Matrix.of fun i j ↦ g i (z.1 i) * f j (z.2 j) :=
  rfl

/-- Entrywise evaluation formula for `localRankOneMatrix`. -/
@[simp, grind =]
theorem localRankOneMatrix_apply {ι : Type*} (g f : ι → ℝ → ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) (i j : ι) :
    localRankOneMatrix g f z i j = g i (z.1 i) * f j (z.2 j) :=
  rfl

/-- Nonnegativity of `localRankOneMatrix g f` on `unitCube ι` when each `g_i` and `f_j` is
nonnegative on `[0, 1]`. -/
theorem localRankOneMatrix_nonneg {ι : Type*} {g f : ι → ℝ → ℝ}
    (hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s)
    (hf : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f j s) :
    ∀ z ∈ unitCube ι, ∀ i j, 0 ≤ localRankOneMatrix g f z i j :=
  fun _ hz i j ↦ mul_nonneg (hg i _ (hz.1 i)) (hf j _ (hz.2 j))

/-- Regularity of `localRankOneMatrix g f` on `unitCube ι` from coordinatewise `ContDiffOn`
regularity of `g_i` and `f_j` on `[0, 1]`. -/
theorem contDiffOn_localRankOneMatrix {ι : Type*} [Fintype ι] {g f : ι → ℝ → ℝ}
    {n : WithTop ℕ∞}
    (hg : ∀ i, ContDiffOn ℝ n (g i) (Icc 0 1))
    (hf : ∀ j, ContDiffOn ℝ n (f j) (Icc 0 1)) :
    ContDiffOn ℝ n (localRankOneMatrix g f) (unitCube ι) := by
  refine contDiffOn_pi' fun i ↦ contDiffOn_pi' fun j ↦ ?_
  have hx_i : ContDiffOn ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ z.1 i) (unitCube ι) :=
    ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))).contDiff.contDiffOn
  have hy_j : ContDiffOn ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ z.2 j) (unitCube ι) :=
    ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))).contDiff.contDiffOn
  have hg_i : ContDiffOn ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ g i (z.1 i)) (unitCube ι) :=
    (hg i).comp hx_i fun _ hz ↦ hz.1 i
  have hf_j : ContDiffOn ℝ n (fun z : (ι → ℝ) × (ι → ℝ) ↦ f j (z.2 j)) (unitCube ι) :=
    (hf j).comp hy_j fun _ hz ↦ hz.2 j
  simpa only [localRankOneMatrix_apply] using hg_i.mul hf_j

/-- Behavioral-feedback interaction matrix `A_{ij}(x, y) = g_i(x_i) / (1 + α y_j)`. -/
noncomputable def feedbackMatrix {ι : Type*} (g : ι → ℝ → ℝ) (α : ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ g i (z.1 i) / (1 + α * z.2 j)

/-- Defining equality for `feedbackMatrix`. -/
theorem feedbackMatrix_def {ι : Type*} (g : ι → ℝ → ℝ) (α : ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    feedbackMatrix g α z = Matrix.of fun i j ↦ g i (z.1 i) / (1 + α * z.2 j) :=
  rfl

/-- Entrywise evaluation formula for `feedbackMatrix`. -/
@[simp, grind =]
theorem feedbackMatrix_apply {ι : Type*} (g : ι → ℝ → ℝ) (α : ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) (i j : ι) :
    feedbackMatrix g α z i j = g i (z.1 i) / (1 + α * z.2 j) :=
  rfl

/-- `feedbackMatrix g α` is a special case of `localRankOneMatrix` with
`f_j(y) = (1 + α * y)⁻¹`. -/
theorem feedbackMatrix_eq_localRankOneMatrix {ι : Type*} (g : ι → ℝ → ℝ) (α : ℝ)
    (z : (ι → ℝ) × (ι → ℝ)) :
    feedbackMatrix g α z = localRankOneMatrix g (fun _ y ↦ (1 + α * y)⁻¹) z := by
  ext i j; simp [div_eq_mul_inv]

/-- Nonnegativity of `feedbackMatrix g α` on `unitCube ι` for `0 ≤ α` and nonnegative `g_i`. -/
theorem feedbackMatrix_nonneg {ι : Type*} {g : ι → ℝ → ℝ} {α : ℝ}
    (hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g i s) (hα : 0 ≤ α) :
    ∀ z ∈ unitCube ι, ∀ i j, 0 ≤ feedbackMatrix g α z i j := fun z hz i j ↦
  div_nonneg (hg i _ (hz.1 i)) (by linarith [mul_nonneg hα (hz.2 j).1])

/-- Regularity of `feedbackMatrix g α` on `unitCube ι` for `0 ≤ α` and `ContDiffOn` maps `g_i`
on `[0, 1]`. -/
theorem contDiffOn_feedbackMatrix {ι : Type*} [Fintype ι] {g : ι → ℝ → ℝ} {α : ℝ}
    {n : WithTop ℕ∞} (hg : ∀ i, ContDiffOn ℝ n (g i) (Icc 0 1)) (hα : 0 ≤ α) :
    ContDiffOn ℝ n (feedbackMatrix g α) (unitCube ι) := by
  refine (contDiffOn_localRankOneMatrix hg (fun _ ↦ ?_)).congr fun z _ ↦
    feedbackMatrix_eq_localRankOneMatrix g α z
  exact (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).inv
    fun y hy ↦ by dsimp; linarith [mul_nonneg hα hy.1]

end VectorField

/-! ## 3. Global Well-Posedness, Regularity, and Basic Qualitative Properties -/

section BasicProperties

private noncomputable def clampUnitCube (ι : Type*)
    (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun i ↦ (projIcc (0 : ℝ) 1 zero_le_one (z.1 i) : ℝ),
   fun i ↦ (projIcc (0 : ℝ) 1 zero_le_one (z.2 i) : ℝ))

private lemma clampUnitCube_mem_unitCube {ι : Type*} (z : (ι → ℝ) × (ι → ℝ)) :
    clampUnitCube ι z ∈ unitCube ι :=
  ⟨fun i ↦ (projIcc (0 : ℝ) 1 zero_le_one (z.1 i)).2,
   fun i ↦ (projIcc (0 : ℝ) 1 zero_le_one (z.2 i)).2⟩

private lemma clampUnitCube_eq_self {ι : Type*} {z : (ι → ℝ) × (ι → ℝ)}
    (hz : z ∈ unitCube ι) : clampUnitCube ι z = z := by
  ext i
  · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (hz.1 i))
  · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (hz.2 i))

private lemma lipschitzWith_one_clampUnitCube (ι : Type*) [Fintype ι] :
    LipschitzWith 1 (clampUnitCube ι) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    have hp := (LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).dist_le_mul
      (z₁.1 i) (z₂.1 i)
    simp only [NNReal.coe_one, one_mul, Subtype.dist_eq] at hp
    exact hp.trans ((dist_le_pi_dist z₁.1 z₂.1 i).trans (le_max_left _ _))
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    have hp := (LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).dist_le_mul
      (z₁.2 i) (z₂.2 i)
    simp only [NNReal.coe_one, one_mul, Subtype.dist_eq] at hp
    exact hp.trans ((dist_le_pi_dist z₁.2 z₂.2 i).trans (le_max_right _ _))

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact ((hasDerivAt_pow 2 r).congr_deriv (by ring)).congr_of_eventuallyEq hev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc
      |h|⁻¹ * (|min h 0| * |min h 0|)
        ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
            (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _))
            (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_fst_apply {ι : Type*} [Finite ι]
    {z' : (ι → ℝ) × (ι → ℝ)} {f : ℝ → (ι → ℝ) × (ι → ℝ)} {t : ℝ}
    (hf : HasDerivAt f z' t) (i : ι) :
    HasDerivAt (fun s ↦ (f s).1 i) (z'.1 i) t := by
  have := Fintype.ofFinite ι
  exact ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_snd_apply {ι : Type*} [Finite ι]
    {z' : (ι → ℝ) × (ι → ℝ)} {f : ℝ → (ι → ℝ) × (ι → ℝ)} {t : ℝ}
    (hf : HasDerivAt f z' t) (i : ι) :
    HasDerivAt (fun s ↦ (f s).2 i) (z'.2 i) t := by
  have := Fintype.ofFinite ι
  exact ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))).hasFDerivAt.comp_hasDerivAt t hf

/-- **Existence of a global forward solution in `feasibleSet ι`** for the NBF-SIR system when `A`
is `C^1` and entrywise nonnegative on `unitCube ι`, `γ > 0`, and `z₀ ∈ feasibleSet ι`. -/
theorem nbf_exists_globalForwardODESol {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι))
    (hAnn : ∀ z ∈ unitCube ι, ∀ i j, 0 ≤ A z i j)
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) :
    ∃ z : ℝ → (ι → ℝ) × (ι → ℝ), ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_nbfField (γ := γ) hAc1
  let vClamp : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ) :=
    fun z ↦ nbfField A γ (clampUnitCube ι z)
  have hvLip : LipschitzWith K vClamp := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    calc
      dist (vClamp z₁) (vClamp z₂)
        ≤ (K : ℝ) * dist (clampUnitCube ι z₁) (clampUnitCube ι z₂) :=
          hK.dist_le_mul _ (clampUnitCube_mem_unitCube z₁) _ (clampUnitCube_mem_unitCube z₂)
      _ ≤ (K : ℝ) * dist z₁ z₂ := by
          gcongr
          simpa using (lipschitzWith_one_clampUnitCube ι).dist_le_mul z₁ z₂
  let z : ℝ → (ι → ℝ) × (ι → ℝ) := ODE.globalSolution vClamp hvLip z₀
  have hz_zero : z 0 = z₀ := ODE.globalSolution_zero vClamp hvLip z₀
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (vClamp (z t)) t :=
    ODE.hasDerivAt_globalSolution vClamp hvLip z₀
  let E : ℝ → ℝ := fun t ↦ ∑ i : ι, ((min ((z t).1 i) 0) ^ 2 + (min ((z t).2 i) 0) ^ 2)
  have hE_deriv : ∀ t : ℝ, HasDerivAt E
      (∑ i : ι, (2 * min ((z t).1 i) 0 * (vClamp (z t)).1 i +
        2 * min ((z t).2 i) 0 * (vClamp (z t)).2 i)) t := fun t ↦
    HasDerivAt.fun_sum fun i _ ↦ by
      simpa only [Function.comp_def] using
        ((hasDerivAt_sq_min_zero ((z t).1 i)).comp t
          (hasDerivAt_fst_apply (hz_deriv t) i)).fun_add
          ((hasDerivAt_sq_min_zero ((z t).2 i)).comp t
            (hasDerivAt_snd_apply (hz_deriv t) i))
  have hE_nonpos : ∀ t : ℝ,
      ∑ i : ι, (2 * min ((z t).1 i) 0 * (vClamp (z t)).1 i +
        2 * min ((z t).2 i) 0 * (vClamp (z t)).2 i) ≤ 0 := fun t ↦ by
    refine Finset.sum_nonpos fun i _ ↦ add_nonpos ?_ ?_
    · rcases le_total ((z t).1 i) 0 with hle | hge
      · have hcx0 : (clampUnitCube ι (z t)).1 i = 0 :=
          congrArg Subtype.val (projIcc_of_le_left zero_le_one hle)
        have hv0 : (vClamp (z t)).1 i = 0 := by
          simp [vClamp, nbfField_fst_apply, hcx0]
        rw [hv0, mul_zero]
      · rw [min_eq_right hge, mul_zero, zero_mul]
    · rcases le_total ((z t).2 i) 0 with hle | hge
      · have hcy0 : (clampUnitCube ι (z t)).2 i = 0 :=
          congrArg Subtype.val (projIcc_of_le_left zero_le_one hle)
        have hmem := clampUnitCube_mem_unitCube (z t)
        have hv_nonneg : 0 ≤ (vClamp (z t)).2 i := by
          dsimp [vClamp]
          rw [nbfField_snd_apply, hcy0, mul_zero, sub_zero]
          refine mul_nonneg (hmem.1 i).1 (Finset.sum_nonneg fun j _ ↦ ?_)
          exact mul_nonneg (hAnn _ hmem i j) (hmem.2 j).1
        have hmin_nonpos : 2 * min ((z t).2 i) 0 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos zero_le_two (min_le_right _ _)
        exact mul_nonpos_of_nonpos_of_nonneg hmin_nonpos hv_nonneg
      · rw [min_eq_right hge, mul_zero, zero_mul]
  have hE_anti : Antitone E := antitone_of_hasDerivAt_nonpos hE_deriv hE_nonpos
  have hE_zero : E 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have hmem := feasibleSet_subset_unitCube ι hz₀
    rw [hz_zero, min_eq_right (hmem.1 i).1, min_eq_right (hmem.2 i).1]
    norm_num
  have h_nonneg : ∀ t ≥ 0, ∀ i : ι, 0 ≤ (z t).1 i ∧ 0 ≤ (z t).2 i := fun t ht i ↦ by
    have hEt_le : E t ≤ 0 := hE_zero ▸ hE_anti ht
    have hEt_ge : 0 ≤ E t := Finset.sum_nonneg fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hEt : E t = 0 := le_antisymm hEt_le hEt_ge
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hEt i (Finset.mem_univ i)
    have hx_sq : (min ((z t).1 i) 0) ^ 2 = 0 := by
      linarith [sq_nonneg (min ((z t).1 i) 0), sq_nonneg (min ((z t).2 i) 0)]
    have hy_sq : (min ((z t).2 i) 0) ^ 2 = 0 := by
      linarith [sq_nonneg (min ((z t).1 i) 0), sq_nonneg (min ((z t).2 i) 0)]
    exact ⟨min_eq_right_iff.mp (sq_eq_zero_iff.mp hx_sq),
      min_eq_right_iff.mp (sq_eq_zero_iff.mp hy_sq)⟩
  have hS_anti : ∀ i : ι, Antitone (fun t ↦ (z t).1 i + (z t).2 i) := fun i ↦ by
    refine antitone_of_hasDerivAt_nonpos
      (fun t ↦ (hasDerivAt_fst_apply (hz_deriv t) i).add (hasDerivAt_snd_apply (hz_deriv t) i))
      (fun t ↦ ?_)
    have hsum : (vClamp (z t)).1 i + (vClamp (z t)).2 i =
        -(γ * (clampUnitCube ι (z t)).2 i) := by
      dsimp [vClamp]
      rw [nbfField_fst_apply, nbfField_snd_apply]
      ring
    rw [hsum]
    have hcy_nonneg : 0 ≤ (clampUnitCube ι (z t)).2 i :=
      (clampUnitCube_mem_unitCube (z t)).2 i |>.1
    exact neg_nonpos.mpr (mul_nonneg hγ.le hcy_nonneg)
  have hz_feasible : ∀ t ∈ Ici 0, z t ∈ feasibleSet ι := fun t ht ↦ by
    have hsum_le : ∀ i : ι, (z t).1 i + (z t).2 i ≤ 1 := fun i ↦ by
      have h1 : (z t).1 i + (z t).2 i ≤ (z 0).1 i + (z 0).2 i := hS_anti i ht
      rw [hz_zero] at h1
      exact h1.trans (hz₀.2 i)
    refine ⟨⟨fun i ↦ ⟨(h_nonneg t ht i).1, ?_⟩, fun i ↦ ⟨(h_nonneg t ht i).2, ?_⟩⟩, hsum_le⟩
    · linarith [(h_nonneg t ht i).2, hsum_le i]
    · linarith [(h_nonneg t ht i).1, hsum_le i]
  refine ⟨z, hz_zero, hz_feasible, fun t ht ↦ ?_⟩
  have hcl : clampUnitCube ι (z t) = z t :=
    clampUnitCube_eq_self (feasibleSet_subset_unitCube ι (hz_feasible t ht))
  simpa only [vClamp, hcl] using (hz_deriv t).hasDerivWithinAt

/-- **Uniqueness of global forward solutions in `feasibleSet ι`** when `A` is `C^1` on
`unitCube ι`. -/
theorem nbf_eqOn_Ici_of_isGlobalForwardODESol {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z₁ z₂ : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι))
    (hz₁ : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z₁)
    (hz₂ : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z₂) :
    EqOn z₁ z₂ (Ici 0) := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_nbfField (γ := γ) hAc1
  have hloc : LocallyLipschitzOn (feasibleSet ι) (nbfField A γ) := fun _ _ ↦
    ⟨K, unitCube ι, nhdsWithin_mono _ (feasibleSet_subset_unitCube ι) self_mem_nhdsWithin, hK⟩
  exact ODE.eqOn_Ici_of_locallyLipschitzOn hloc hz₁ hz₂

private lemma contDiffOn_of_isGlobalForwardODESol {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι))
    (hz : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z) :
    ContDiffOn ℝ 1 z (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (hz.hasDerivWithinAt ht).differentiableWithinAt, ?_⟩
  have hcont_field : ContinuousOn (nbfField A γ) (unitCube ι) :=
    (contDiffOn_nbfField hAc1).continuousOn
  have hcont_comp : ContinuousOn (fun t ↦ nbfField A γ (z t)) (Ici 0) :=
    hcont_field.comp hz.continuousOn fun t ht ↦ feasibleSet_subset_unitCube ι (hz.mem_domain ht)
  refine hcont_comp.congr fun t ht ↦ ?_
  exact (hz.hasDerivWithinAt ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)

/-- **Global existence, `C^1` regularity, and uniqueness** for the NBF-SIR model in
`feasibleSet ι`. -/
theorem nbf_existsUnique_globalForwardODESol {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι))
    (hAnn : ∀ z ∈ unitCube ι, ∀ i j, 0 ≤ A z i j)
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) :
    ∃ z : ℝ → (ι → ℝ) × (ι → ℝ),
      ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z ∧
      ContDiffOn ℝ 1 z (Ici 0) ∧
      ∀ w : ℝ → (ι → ℝ) × (ι → ℝ),
        ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ w → EqOn w z (Ici 0) := by
  obtain ⟨z, hz⟩ := nbf_exists_globalForwardODESol hAc1 hAnn hγ hz₀
  exact ⟨z, hz, contDiffOn_of_isGlobalForwardODESol hAc1 hz,
    fun w hw ↦ nbf_eqOn_Ici_of_isGlobalForwardODESol hAc1 hw hz⟩

/-- Canonical global forward solution of the NBF-SIR ODE starting at `z₀`, selected by
`Classical.epsilon`. -/
noncomputable def nbfSolution {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ)
    (z₀ : (ι → ℝ) × (ι → ℝ)) : ℝ → (ι → ℝ) × (ι → ℝ) :=
  Classical.epsilon (ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀)

/-- Defining equality for `nbfSolution`. -/
theorem nbfSolution_def {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ) (γ : ℝ) (z₀ : (ι → ℝ) × (ι → ℝ)) :
    nbfSolution A γ z₀ =
      Classical.epsilon (ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀) :=
  rfl

/-- `nbfSolution A γ z₀` is a global forward ODE solution inside `feasibleSet ι`. -/
theorem nbfSolution_spec {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι))
    (hAnn : ∀ z ∈ unitCube ι, ∀ i j, 0 ≤ A z i j)
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) :
    ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ (nbfSolution A γ z₀) :=
  Classical.epsilon_spec (nbf_exists_globalForwardODESol hAc1 hAnn hγ hz₀)

/-- `nbfSolution A γ z₀` is `C^1` on `[0, ∞)`. -/
theorem nbfSolution_contDiffOn {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι))
    (hAnn : ∀ z ∈ unitCube ι, ∀ i j, 0 ≤ A z i j)
    (hγ : 0 < γ) (hz₀ : z₀ ∈ feasibleSet ι) :
    ContDiffOn ℝ 1 (nbfSolution A γ z₀) (Ici 0) :=
  contDiffOn_of_isGlobalForwardODESol hAc1 (nbfSolution_spec hAc1 hAnn hγ hz₀)

/-- Any global forward solution in `feasibleSet ι` agrees with `nbfSolution A γ z₀` on
`[0, ∞)`. -/
theorem nbfSolution_eqOn_Ici {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {w : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hAc1 : ContDiffOn ℝ 1 A (unitCube ι))
    (hw : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ w) :
    EqOn w (nbfSolution A γ z₀) (Ici 0) :=
  nbf_eqOn_Ici_of_isGlobalForwardODESol hAc1 hw (Classical.epsilon_spec ⟨w, hw⟩)

/-- **Susceptible fractions are nonincreasing** along any global forward solution in
`feasibleSet ι` when `A` is nonnegative on `unitCube ι`. -/
theorem nbf_x_antitoneOn {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hAnn : ∀ w ∈ unitCube ι, ∀ i j, 0 ≤ A w i j)
    (hz : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z) (i : ι) :
    AntitoneOn (fun t ↦ (z t).1 i) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ (nbfField A γ (z t)).1 i)
    (convex_Ici 0)
    ((continuousOn_pi.mp (continuous_fst.comp_continuousOn hz.continuousOn)) i)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_fst_apply (hz.hasDerivAt ht) i).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hmem : z t ∈ unitCube ι := feasibleSet_subset_unitCube ι (hz.mem_domain ht.le)
    rw [nbfField_fst_apply]
    refine neg_nonpos.mpr (mul_nonneg (hmem.1 i).1 (Finset.sum_nonneg fun j _ ↦ ?_))
    exact mul_nonneg (hAnn _ hmem i j) (hmem.2 j).1

/-- **Exponential integral formula for susceptible fractions** along any global forward solution in
`feasibleSet ι` when `A` is continuous on `unitCube ι` (implied by `ContDiffOn ℝ 1 A (unitCube ι)`
via `.continuousOn`). -/
theorem nbf_x_eq_mul_exp_neg_integral {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hAc : ContinuousOn A (unitCube ι))
    (hz : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z)
    (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    (z t).1 i = z₀.1 i * Real.exp (-(∫ τ in (0 : ℝ)..t, ∑ j, A (z τ) i j * (z τ).2 j)) := by
  let q : ℝ → ℝ := fun τ ↦ ∑ j, A (z τ) i j * (z τ).2 j
  let Q : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, q τ
  have hA_comp : ContinuousOn (fun τ ↦ A (z τ)) (Ici 0) :=
    hAc.comp hz.continuousOn fun s hs ↦ feasibleSet_subset_unitCube ι (hz.mem_domain hs)
  have hq_cont : ContinuousOn q (Ici 0) := by
    have hterm : ∀ j : ι, ContinuousOn (fun τ ↦ A (z τ) i j * (z τ).2 j) (Ici 0) := fun j ↦ by
      have hAij : ContinuousOn (fun τ ↦ A (z τ) i j) (Ici 0) :=
        (continuousOn_pi.mp ((continuousOn_pi.mp hA_comp) i)) j
      have hyj : ContinuousOn (fun τ ↦ (z τ).2 j) (Ici 0) :=
        (continuousOn_pi.mp (continuous_snd.comp_continuousOn hz.continuousOn)) j
      exact hAij.mul hyj
    change ContinuousOn (fun τ ↦ ∑ j : ι, A (z τ) i j * (z τ).2 j) (Ici 0)
    fun_prop
  have hq_int : IntervalIntegrable q volume 0 t :=
    (hq_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hQ_cont : ContinuousOn Q (Icc 0 t) := by
    simpa only [Q, uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' hq_int left_mem_uIcc
  have hQ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt Q (q s) s := fun s hs ↦ by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · refine (hq_cont.mono ?_).intervalIntegrable
      rw [uIcc_of_le hs.1.le]
      exact Icc_subset_Ici_self
    · exact (hq_cont.mono
        (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).stronglyMeasurableAtFilter
        isOpen_Ioo s hs
    · exact (hq_cont.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).continuousAt
        (isOpen_Ioo.mem_nhds hs)
  let F : ℝ → ℝ := fun τ ↦ (z τ).1 i * Real.exp (Q τ)
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    ((continuousOn_pi.mp (continuous_fst.comp_continuousOn hz.continuousOn)) i
      |>.mono Icc_subset_Ici_self).mul (Real.continuous_exp.comp_continuousOn hQ_cont)
  have hF_deriv : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt F 0 (interior (Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hxs : HasDerivAt (fun τ ↦ (z τ).1 i) (-(z s).1 i * q s) s := by
      simpa only [nbfField_fst_apply, neg_mul] using hasDerivAt_fst_apply (hz.hasDerivAt hs.1) i
    have hprod := hxs.mul (hQ_deriv s hs).exp
    have hzero : (-(z s).1 i * q s) * Real.exp (Q s) +
        (z s).1 i * (Real.exp (Q s) * q s) = 0 := by ring
    exact (hprod.congr_deriv hzero).hasDerivWithinAt
  have hF_mono : MonotoneOn F (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hF_cont hF_deriv fun _ _ ↦ le_rfl
  have hF_anti : AntitoneOn F (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hF_cont hF_deriv fun _ _ ↦ le_rfl
  have hFt : F t = F 0 :=
    le_antisymm (hF_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (hF_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
  have hF0 : F 0 = z₀.1 i := by
    simp [F, Q, hz.apply_zero]
  rw [hF0] at hFt
  calc
    (z t).1 i = F t * Real.exp (-Q t) := by
        dsimp [F]
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = z₀.1 i * Real.exp (-Q t) := by rw [hFt]

/-- **Strict positivity equivalence for susceptible fractions** at any time `t ≥ 0` when `A` is
continuous on `unitCube ι`. -/
theorem nbf_x_pos_iff {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hAc : ContinuousOn A (unitCube ι))
    (hz : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z)
    (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    0 < (z t).1 i ↔ 0 < z₀.1 i := by
  rw [nbf_x_eq_mul_exp_neg_integral hAc hz i ht]
  exact mul_pos_iff_of_pos_right (Real.exp_pos _)

/-- **Global strict positivity equivalence for susceptible fractions** across all `t ≥ 0` when `A`
is continuous on `unitCube ι`. -/
theorem nbf_forall_x_pos_iff {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hAc : ContinuousOn A (unitCube ι))
    (hz : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z) (i : ι) :
    (∀ t : ℝ, 0 ≤ t → 0 < (z t).1 i) ↔ 0 < z₀.1 i :=
  ⟨fun h ↦ by simpa [hz.apply_zero] using h 0 le_rfl,
   fun hz₀ t ht ↦ (nbf_x_pos_iff hAc hz i ht).mpr hz₀⟩

/-- **Exponential lower bound for infected fractions**: `(z t).2 i ≥ z₀.2 i * exp (-γ * t)` for
all `t ≥ 0` when `A` is nonnegative on `unitCube ι`. -/
theorem nbf_y_ge_mul_exp_neg {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hAnn : ∀ w ∈ unitCube ι, ∀ i j, 0 ≤ A w i j)
    (hz : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z)
    (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    z₀.2 i * Real.exp (-γ * t) ≤ (z t).2 i := by
  let g : ℝ → ℝ := fun τ ↦ (z τ).2 i * Real.exp (γ * τ)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((continuousOn_pi.mp (continuous_snd.comp_continuousOn hz.continuousOn)) i
      |>.mono Icc_subset_Ici_self).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_deriv : ∀ s ∈ interior (Icc 0 t),
      HasDerivWithinAt g
        (((z s).1 i * ∑ j, A (z s) i j * (z s).2 j) * Real.exp (γ * s))
        (interior (Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hys : HasDerivAt (fun τ ↦ (z τ).2 i)
        ((z s).1 i * ∑ j, A (z s) i j * (z s).2 j - γ * (z s).2 i) s := by
      simpa only [nbfField_snd_apply] using hasDerivAt_snd_apply (hz.hasDerivAt hs.1) i
    have hexp : HasDerivAt (fun τ ↦ Real.exp (γ * τ)) (γ * Real.exp (γ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul γ).exp
    have hprod := hys.mul hexp
    have hd : ((z s).1 i * ∑ j, A (z s) i j * (z s).2 j - γ * (z s).2 i) * Real.exp (γ * s) +
        (z s).2 i * (γ * Real.exp (γ * s)) =
        ((z s).1 i * ∑ j, A (z s) i j * (z s).2 j) * Real.exp (γ * s) := by ring
    exact (hprod.congr_deriv hd).hasDerivWithinAt
  have hg_mono : MonotoneOn g (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hg_cont hg_deriv fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hmem := feasibleSet_subset_unitCube ι (hz.mem_domain hs.1.le)
    exact mul_nonneg (mul_nonneg (hmem.1 i).1
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hAnn _ hmem i j) (hmem.2 j).1))
      (Real.exp_pos _).le
  have hle : g 0 ≤ g t := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [g] at hle
  rw [hz.apply_zero, mul_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-γ * t)).le
  calc
    z₀.2 i * Real.exp (-γ * t)
      ≤ (z t).2 i * Real.exp (γ * t) * Real.exp (-γ * t) := hmul
    _ = (z t).2 i := by
        rw [mul_assoc, ← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero, mul_one]

/-- **Positivity preservation for infected fractions**: if `0 < z₀.2 i`, then `0 < (z t).2 i` for
all `t ≥ 0`. -/
theorem nbf_y_pos_of_pos {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hAnn : ∀ w ∈ unitCube ι, ∀ i j, 0 ≤ A w i j)
    (hz : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z)
    {i : ι} (hy₀ : 0 < z₀.2 i) {t : ℝ} (ht : 0 ≤ t) :
    0 < (z t).2 i :=
  lt_of_lt_of_le (mul_pos hy₀ (Real.exp_pos _)) (nbf_y_ge_mul_exp_neg hAnn hz i ht)

/-- **Characterization of equilibria in `feasibleSet ι`**: for `γ > 0`, a feasible point `z` is an
equilibrium of `nbfField A γ` if and only if `z ∈ equilibriaSet ι`. -/
theorem nbf_equilibria_iff {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} (hγ : 0 < γ)
    {z : (ι → ℝ) × (ι → ℝ)} :
    (z ∈ feasibleSet ι ∧ nbfField A γ z = 0) ↔ z ∈ equilibriaSet ι := by
  constructor
  · rintro ⟨hz, hfield⟩
    refine ⟨hz.1.1, ?_⟩
    ext i
    have h1 : (nbfField A γ z).1 i = 0 := by rw [hfield]; rfl
    have h2 : (nbfField A γ z).2 i = 0 := by rw [hfield]; rfl
    rw [nbfField_fst_apply] at h1
    rw [nbfField_snd_apply] at h2
    have hγy : γ * z.2 i = 0 := by linarith
    exact (mul_eq_zero.mp hγy).resolve_left hγ.ne'
  · intro hz
    refine ⟨equilibriaSet_subset_feasibleSet ι hz, ?_⟩
    rcases hz with ⟨_, hy⟩
    ext i
    · simp [nbfField_fst_apply, hy]
    · simp [nbfField_snd_apply, hy]

private lemma antitoneOn_Ici_tendsto {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Ici 0)) (hbdd : ∀ t ≥ 0, 0 ≤ f t) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ f 0 ∧ Tendsto f atTop (𝓝 l) := by
  let g : ℝ → ℝ := fun t ↦ f (max t 0)
  have hg_anti : Antitone g := fun s t hst ↦ hanti (le_max_right _ _) (le_max_right _ _)
    (max_le_max hst le_rfl)
  have hg_bdd : BddBelow (range g) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hbdd _ (le_max_right _ _)⟩
  have hlim_g : Tendsto g atTop (𝓝 (⨅ t, g t)) := tendsto_atTop_ciInf hg_anti hg_bdd
  have hlim_f : Tendsto f atTop (𝓝 (⨅ t, g t)) := by
    refine hlim_g.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [g, max_eq_left ht]
  refine ⟨⨅ t, g t, le_ciInf fun t ↦ hbdd _ (le_max_right _ _), ?_, hlim_f⟩
  have h0 : g 0 = f 0 := by simp [g]
  exact h0 ▸ ciInf_le hg_bdd 0

/-- **Convergence of the infected state to zero**: for `γ > 0` and nonnegative `A` on `unitCube ι`,
any global forward solution in `feasibleSet ι` satisfies `(z t).2 → 0` as `t → +∞`. -/
theorem nbf_tendsto_zero_snd {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hAnn : ∀ w ∈ unitCube ι, ∀ i j, 0 ≤ A w i j)
    (hγ : 0 < γ) (hz : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z) :
    Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  obtain ⟨xStar, -, -, hx_lim⟩ := antitoneOn_Ici_tendsto (nbf_x_antitoneOn hAnn hz i)
    fun t ht ↦ ((feasibleSet_subset_unitCube ι (hz.mem_domain ht)).1 i).1
  let S : ℝ → ℝ := fun t ↦ (z t).1 i + (z t).2 i
  have hS_cont : ContinuousOn S (Ici 0) :=
    ((continuousOn_pi.mp (continuous_fst.comp_continuousOn hz.continuousOn)) i).add
      ((continuousOn_pi.mp (continuous_snd.comp_continuousOn hz.continuousOn)) i)
  have hS_deriv : ∀ t ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt S (-γ * (z t).2 i) (interior (Ici 0)) t := fun t ht ↦ by
    rw [interior_Ici] at ht
    have hd := (hasDerivAt_fst_apply (hz.hasDerivAt ht) i).add
      (hasDerivAt_snd_apply (hz.hasDerivAt ht) i)
    have heq : (nbfField A γ (z t)).1 i + (nbfField A γ (z t)).2 i = -γ * (z t).2 i := by
      rw [nbfField_fst_apply, nbfField_snd_apply]; ring
    exact (hd.congr_deriv heq).hasDerivWithinAt
  have hS_anti : AntitoneOn S (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ -γ * (z t).2 i)
      (convex_Ici 0) hS_cont hS_deriv fun t ht ↦ by
      rw [interior_Ici] at ht
      have hmem := feasibleSet_subset_unitCube ι (hz.mem_domain ht.le)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (hmem.2 i).1
  have hS_nonneg : ∀ t ≥ 0, 0 ≤ S t := fun t ht ↦ by
    have hmem := feasibleSet_subset_unitCube ι (hz.mem_domain ht)
    exact add_nonneg (hmem.1 i).1 (hmem.2 i).1
  obtain ⟨xiStar, -, -, hS_lim⟩ := antitoneOn_Ici_tendsto hS_anti hS_nonneg
  have hy_lim : Tendsto (fun t ↦ (z t).2 i) atTop (𝓝 (xiStar - xStar)) := by
    have heq : (fun t ↦ (z t).2 i) = fun t ↦ S t - (z t).1 i := by
      ext t; simp [S]
    rw [heq]
    exact hS_lim.sub hx_lim
  have hy_nn : 0 ≤ xiStar - xStar := ge_of_tendsto hy_lim <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ((feasibleSet_subset_unitCube ι (hz.mem_domain ht)).2 i).1
  rcases eq_or_lt_of_le hy_nn with hzero | hpos
  · simpa [← hzero] using hy_lim
  · exfalso
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hy_lim _ (half_pos hpos)
    let T₀ : ℝ := max T 0
    have hT₀_ge : 0 ≤ T₀ := le_max_right T 0
    have hy_lower : ∀ s ≥ T₀, (xiStar - xStar) / 2 ≤ (z s).2 i := fun s hs ↦ by
      have hsT : T ≤ s := (le_max_left T 0).trans hs
      have hd := hT s hsT
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    let t₁ : ℝ := T₀ + (S T₀ + 1) / (γ * ((xiStar - xStar) / 2))
    have hstep_pos : 0 < (S T₀ + 1) / (γ * ((xiStar - xStar) / 2)) :=
      div_pos (by linarith [hS_nonneg T₀ hT₀_ge]) (mul_pos hγ (half_pos hpos))
    have hT₀_lt : T₀ < t₁ := lt_add_of_pos_right T₀ hstep_pos
    have hS_diff : DifferentiableOn ℝ S (interior (Icc T₀ t₁)) := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs_int : s ∈ interior (Ici (0 : ℝ)) := by
        rw [interior_Ici]
        exact hT₀_ge.trans_lt hs.1
      exact (hS_deriv s hs_int).differentiableWithinAt.mono fun u hu ↦ by
        rw [interior_Ici]
        rw [interior_Icc] at hu
        exact hT₀_ge.trans_lt hu.1
    have hS_le : ∀ s ∈ interior (Icc T₀ t₁),
        deriv S s ≤ -(γ * ((xiStar - xStar) / 2)) := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs_int : s ∈ interior (Ici (0 : ℝ)) := by
        rw [interior_Ici]
        exact hT₀_ge.trans_lt hs.1
      have hd := (hS_deriv s hs_int).hasDerivAt (isOpen_interior.mem_nhds hs_int)
      rw [hd.deriv]
      have hys := hy_lower s hs.1.le
      nlinarith [hγ]
    have hmvt := (convex_Icc T₀ t₁).image_sub_le_mul_sub_of_deriv_le
      (hS_cont.mono fun _ hs ↦ hT₀_ge.trans hs.1) hS_diff hS_le
      T₀ ⟨le_rfl, hT₀_lt.le⟩ t₁ ⟨hT₀_lt.le, le_rfl⟩ hT₀_lt.le
    have hprod : -(γ * ((xiStar - xStar) / 2)) * (t₁ - T₀) = -(S T₀ + 1) := by
      have hden : γ * ((xiStar - xStar) / 2) ≠ 0 := (mul_pos hγ (half_pos hpos)).ne'
      dsimp [t₁]
      field_simp [hden]
      ring
    have hSt₁_neg : S t₁ ≤ -1 := by linarith [hmvt, hprod]
    linarith [hS_nonneg t₁ (hT₀_ge.trans hT₀_lt.le)]

/-- **Convergence to a disease-free equilibrium**: for `γ > 0` and nonnegative `A` on `unitCube ι`,
every global forward solution `z` in `feasibleSet ι` converges as `t → +∞` to some `(x*, 0)` with
`x* ∈ unitBox ι` and `x* ≤ z₀.1` entrywise. -/
theorem nbf_exists_tendsto_equilibrium {ι : Type*} [Fintype ι]
    {A : (ι → ℝ) × (ι → ℝ) → Matrix ι ι ℝ} {γ : ℝ} {z₀ : (ι → ℝ) × (ι → ℝ)}
    {z : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hAnn : ∀ w ∈ unitCube ι, ∀ i j, 0 ≤ A w i j)
    (hγ : 0 < γ) (hz : ODE.IsGlobalForwardODESol (nbfField A γ) (feasibleSet ι) z₀ z) :
    ∃ xStar ∈ unitBox ι, (∀ i, xStar i ≤ z₀.1 i) ∧ Tendsto z atTop (𝓝 (xStar, 0)) := by
  have hex : ∀ i : ι, ∃ l : ℝ, 0 ≤ l ∧ l ≤ z₀.1 i ∧ Tendsto (fun t ↦ (z t).1 i) atTop (𝓝 l) :=
    fun i ↦ by
      obtain ⟨l, hl0, hlz, hlim⟩ := antitoneOn_Ici_tendsto (nbf_x_antitoneOn hAnn hz i)
        fun t ht ↦ ((feasibleSet_subset_unitCube ι (hz.mem_domain ht)).1 i).1
      rw [hz.apply_zero] at hlz
      exact ⟨l, hl0, hlz, hlim⟩
  choose xStar hx_nn hx_le hx_lim using hex
  have hxStar_mem : xStar ∈ unitBox ι := fun i ↦ by
    have hz0_le : z₀.1 i ≤ 1 := by
      simpa [hz.apply_zero] using
        ((feasibleSet_subset_unitCube ι (hz.mem_domain le_rfl)).1 i).2
    exact ⟨hx_nn i, (hx_le i).trans hz0_le⟩
  refine ⟨xStar, hxStar_mem, hx_le, ?_⟩
  have hfst : Tendsto (fun t ↦ (z t).1) atTop (𝓝 xStar) := tendsto_pi_nhds.mpr hx_lim
  exact hfst.prodMk_nhds (nbf_tendsto_zero_snd hAnn hγ hz)

/-! ## 4. Non-Vacuity Witness on a Two-Node Behavioral-Feedback Model -/

/-- Non-vacuity witness on `Fin 2`: for the local behavioral-feedback interaction matrix
`A_{ij}(x, y) = (1 + x_i) / (1 + y_j)` with `γ = 1` and strictly positive feasible initial state
`z₀ = (fun _ ↦ 1 / 2, fun _ ↦ 1 / 4)`, `nbfSolution A 1 z₀` exists globally in
`feasibleSet (Fin 2)`, remains strictly positive in every coordinate, and converges to a
disease-free equilibrium `(x*, 0)` with `x* ≤ z₀.1`. -/
theorem nbf_feedback_finTwo_sanity :
    let A : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      feedbackMatrix (fun _ x ↦ 1 + x) 1
    let z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 1 / 2, fun _ ↦ 1 / 4)
    let z := nbfSolution A 1 z₀
    ODE.IsGlobalForwardODESol (nbfField A 1) (feasibleSet (Fin 2)) z₀ z ∧
    ContDiffOn ℝ 1 z (Ici 0) ∧
    (∀ t ≥ 0, ∀ i : Fin 2, 0 < (z t).1 i ∧ 0 < (z t).2 i) ∧
    ∃ xStar ∈ unitBox (Fin 2), (∀ i, xStar i ≤ z₀.1 i) ∧ Tendsto z atTop (𝓝 (xStar, 0)) := by
  intro A z₀ z
  have hg_c1 : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun x : ℝ ↦ 1 + x) (Icc 0 1) :=
    fun _ ↦ contDiffOn_const.add contDiffOn_id
  have hg_nn : ∀ i : Fin 2, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (1 : ℝ) + s :=
    fun _ _ hs ↦ by linarith [hs.1]
  have hAc1 : ContDiffOn ℝ 1 A (unitCube (Fin 2)) :=
    contDiffOn_feedbackMatrix hg_c1 zero_le_one
  have hAnn : ∀ w ∈ unitCube (Fin 2), ∀ i j, 0 ≤ A w i j :=
    feedbackMatrix_nonneg hg_nn zero_le_one
  have hz₀ : z₀ ∈ feasibleSet (Fin 2) :=
    ⟨⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩,
     fun _ ↦ by norm_num⟩
  have hz_sol : ODE.IsGlobalForwardODESol (nbfField A 1) (feasibleSet (Fin 2)) z₀ z :=
    nbfSolution_spec hAc1 hAnn zero_lt_one hz₀
  refine ⟨hz_sol, nbfSolution_contDiffOn hAc1 hAnn zero_lt_one hz₀, fun t ht i ↦ ⟨?_, ?_⟩,
    nbf_exists_tendsto_equilibrium hAnn zero_lt_one hz_sol⟩
  · exact (nbf_x_pos_iff hAc1.continuousOn hz_sol i ht).mpr (by norm_num)
  · exact nbf_y_pos_of_pos hAnn hz_sol (by norm_num) ht

end BasicProperties

end Papers.arxiv_2507_03852
