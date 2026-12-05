module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward M. Terrell, Boyce E. Griffith, "An
   efficient and accurate semi-implicit time integration scheme for dynamics in nearly- and
   fully-incompressible hyperelastic solids", arXiv:2502.14284 (v1),
   https://arxiv.org/abs/2502.14284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2502_14284.ContinuumMechanics

/-!
# Mass Lumping, Taylor-Hood Elements, and Schur Complement Preconditioner (Section 5)

Formalizes the consistent and row-sum lumped velocity mass matrices
(`Eq. \ref{Mass matrix lumping}`), the partition-of-unity diagonal reduction and positive-definite
invertibility of `M^{LM}_V`, Taylor-Hood `Q₂/Q₁` and bubble-enriched `P₂⁺/P₁` finite element
degree-of-freedom counts and simplex quadrature weight positivity, and the weighted
Helmholtz/Poisson Schur complement preconditioner `P^n` (`Eq. \ref{Preconditioner}`) from Section 5
of Terrell and Griffith (`arXiv:2502.14284v1`).
-/

public section

namespace Papers.arxiv_2502_14284

open Matrix MeasureTheory Filter Topology

/-! ### 1. Consistent and Lumped Velocity Mass Matrices (`\ref{Mass matrix lumping}`) -/

/-- Consistent velocity mass matrix entry `M_{V,ij} = ρ₀ ∫_{Ω₀} φ_{V,i}(X) φ_{V,j}(X) dV`. -/
noncomputable def consistentMassEntry {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (ρ₀ : ℝ) (φ : ℕ → XSpace → ℝ) (i j : ℕ) : ℝ :=
  ρ₀ * ∫ X, φ i X * φ j X ∂μ₀

/-- Consistent velocity mass matrix `M_V` on `N` velocity nodes. -/
noncomputable def consistentMassMatrix {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (ρ₀ : ℝ) (N : ℕ) (φ : Fin N → XSpace → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ρ₀ * ∫ X, φ i X * φ j X ∂μ₀

/-- Row-sum lumped diagonal entries `M^{LM}_{V,ii} = ρ₀ ∑_j ∫_{Ω₀} φ_{V,i}(X) φ_{V,j}(X) dV`
(Eq. `Mass matrix lumping`). -/
noncomputable def lumpedMassDiag {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (ρ₀ : ℝ) (N : ℕ) (φ : Fin N → XSpace → ℝ) (i : Fin N) : ℝ :=
  ρ₀ * ∑ j : Fin N, ∫ X, φ i X * φ j X ∂μ₀

/-- Diagonal lumped velocity mass matrix `M^{LM}_V = diagonal(M^{LM}_{V,ii})`. -/
noncomputable def lumpedMassMatrix {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (ρ₀ : ℝ) (N : ℕ) (φ : Fin N → XSpace → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (lumpedMassDiag μ₀ ρ₀ N φ)

/-- Consistent mass matrix is symmetric (`M_{V,ij} = M_{V,ji}`). -/
theorem consistentMassMatrix_isSymm {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (ρ₀ : ℝ) (N : ℕ) (φ : Fin N → XSpace → ℝ) :
    (consistentMassMatrix μ₀ ρ₀ N φ).IsSymm := by
  ext i j
  simp only [consistentMassMatrix, Matrix.transpose_apply, Matrix.of_apply, mul_comm]

/-- Partition-of-unity reduction (Section 5, line 451): when `∑_j φ_j(X) = 1` on `Ω₀`,
each lumped mass diagonal entry simplifies to `M^{LM}_{V,ii} = ρ₀ ∫_{Ω₀} φ_i(X) dV`. -/
theorem lumpedMassDiag_eq_integral_of_partitionOfUnity {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (ρ₀ : ℝ) (N : ℕ) (φ : Fin N → XSpace → ℝ)
    (hint : ∀ i j : Fin N, Integrable (fun X => φ i X * φ j X) μ₀)
    (hpou : ∀ X : XSpace, ∑ j : Fin N, φ j X = 1) (i : Fin N) :
    lumpedMassDiag μ₀ ρ₀ N φ i = ρ₀ * ∫ X, φ i X ∂μ₀ := by
  unfold lumpedMassDiag
  congr 1
  have hsum : ∀ s : Finset (Fin N),
      Integrable (fun X => ∑ j ∈ s, φ i X * φ j X) μ₀ ∧
      ∑ j ∈ s, ∫ X, φ i X * φ j X ∂μ₀ = ∫ X, ∑ j ∈ s, φ i X * φ j X ∂μ₀ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hint_ins : Integrable (fun X => ∑ j ∈ insert a s, φ i X * φ j X) μ₀ := by
        have h1 := (hint i a).add ih.1
        refine h1.congr ?_
        filter_upwards with X
        simp [Finset.sum_insert ha]
      refine ⟨hint_ins, ?_⟩
      rw [Finset.sum_insert ha, ih.2, ← integral_add (hint i a) ih.1]
      congr 1
      ext X
      rw [Finset.sum_insert ha]
  rw [(hsum Finset.univ).2]
  congr 1
  ext X
  rw [← Finset.mul_sum, hpou X, mul_one]

/-- Strictly positive lumped diagonal entries imply `M^{LM}_V` is invertible with trivial
diagonal inverse `(M^{LM}_V)⁻¹ = diagonal((M^{LM}_{V,ii})⁻¹)` (line 459). -/
theorem lumpedMassMatrix_isUnit_and_inv {N : ℕ} (d : Fin N → ℝ) (hd : ∀ i : Fin N, 0 < d i) :
    IsUnit (Matrix.diagonal d).det ∧
      (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
  have hne : ∀ i : Fin N, d i ≠ 0 := fun i => (hd i).ne'
  have hdet : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ => hne i
  refine ⟨hdet, ?_⟩
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (hne i)]
  · simp [hij]

/-! ### 2. Taylor-Hood `Q₂/Q₁`, `P₂/P₁`, and Bubble-Enriched `P₂⁺/P₁` Element Spaces (Line 457) -/

/-- Local velocity and pressure degrees of freedom per element for Taylor-Hood `Q₂/Q₁`
on `d`-dimensional hypercubes: `(3^d, 2^d)`. -/
def taylorHoodCubeDofs (d : ℕ) : ℕ × ℕ :=
  (3 ^ d, 2 ^ d)

/-- Local velocity and pressure degrees of freedom per element for standard `P₂/P₁`
on `d`-dimensional simplices: `(Nat.choose (d + 2) 2, d + 1)`. -/
def taylorHoodSimplexDofs (d : ℕ) : ℕ × ℕ :=
  (Nat.choose (d + 2) 2, d + 1)

/-- Local velocity and pressure degrees of freedom per element for bubble-enriched `P₂⁺/P₁`
on `d`-dimensional simplices (adding centroid and facet bubble nodes, line 457):
in `d = 2`, `(7, 3)` (6 `P₂` nodes + 1 cell centroid bubble);
in `d = 3`, `(15, 4)` (10 `P₂` nodes + 4 face bubbles + 1 cell centroid bubble). -/
def enrichedTaylorHoodSimplexDofs : ℕ → ℕ × ℕ
  | 2 => (7, 3)
  | 3 => (15, 4)
  | d => (Nat.choose (d + 2) 2 + 1, d + 1)

theorem taylorHood_dof_counts :
    taylorHoodCubeDofs 2 = (9, 4) ∧
    taylorHoodCubeDofs 3 = (27, 8) ∧
    taylorHoodSimplexDofs 2 = (6, 3) ∧
    taylorHoodSimplexDofs 3 = (10, 4) ∧
    enrichedTaylorHoodSimplexDofs 2 = (7, 3) ∧
    enrichedTaylorHoodSimplexDofs 3 = (15, 4) := by
  decide

/-- Standard Newton-Cotes / Lagrange `P₂` vertex lumped mass weight on a `d`-simplex:
`w_{vertex}(d) = (2 - d) / ((d + 1)(d + 2))` (in units of simplex volume), which vanishes in `d = 2`
and is strictly negative (`-1/20`) in `d = 3`, causing non-positive lumped mass on simplices
unless enriched with bubble functions (`P₂⁺/P₁`, line 457). -/
noncomputable def simplexP2VertexWeight (d : ℕ) : ℝ :=
  ((2 : ℝ) - (d : ℝ)) / (((d : ℝ) + 1) * ((d : ℝ) + 2))

theorem simplexP2VertexWeight_nonpos_for_ge_two {d : ℕ} (hd : 2 ≤ d) :
    simplexP2VertexWeight d ≤ 0 := by
  unfold simplexP2VertexWeight
  have hd' : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem simplexP2VertexWeight_three :
    simplexP2VertexWeight 3 = -(1 / 20 : ℝ) := by
  unfold simplexP2VertexWeight
  norm_num

/-! ### 3. Weighted Helmholtz/Poisson Schur Complement Preconditioner (Eq. `Preconditioner`) -/

/-- Weighted Helmholtz/Poisson preconditioning matrix entry (Eq. `Preconditioner`):
`P^n_{ij} = ∫_{Ω₀} (1 / κ) φ_{p,i} φ_{p,j}`
`           - (2 Δt / 3) (H̃^{n,n-1} ∇₀ φ_{p,i}) · (H^n ∇₀ φ_{p,j}) dV`. -/
noncomputable def schurPreconditionerEntry {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (κ Δt : ℝ) (φp : ℕ → XSpace → ℝ)
    (stiffnessIntegrand : ℕ → ℕ → XSpace → ℝ) (i j : ℕ) : ℝ :=
  ∫ X, (1 / κ) * (φp i X * φp j X) - ((2 * Δt) / 3) * stiffnessIntegrand i j X ∂μ₀

/-- As `Δt → 0` for fixed `κ ≠ 0`, `P^n_{ij}` reduces to the scaled pressure mass matrix
`(1 / κ) ∫_{Ω₀} φ_{p,i} φ_{p,j} dV`. -/
theorem tendsto_schurPreconditionerEntry_dt_zero {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (κ : ℝ) (φp : ℕ → XSpace → ℝ)
    (stiffnessIntegrand : ℕ → ℕ → XSpace → ℝ) (i j : ℕ)
    (hmass : Integrable (fun X => φp i X * φp j X) μ₀)
    (hstiff : Integrable (stiffnessIntegrand i j) μ₀) :
    Tendsto (fun Δt : ℝ => schurPreconditionerEntry μ₀ κ Δt φp stiffnessIntegrand i j)
      (𝓝 0) (𝓝 ((1 / κ) * ∫ X, φp i X * φp j X ∂μ₀)) := by
  have hrewrite :
      (fun Δt : ℝ => schurPreconditionerEntry μ₀ κ Δt φp stiffnessIntegrand i j) =
        fun Δt : ℝ =>
          (1 / κ) * (∫ X, φp i X * φp j X ∂μ₀) -
            ((2 * Δt) / 3) * (∫ X, stiffnessIntegrand i j X ∂μ₀) := by
    ext Δt
    unfold schurPreconditionerEntry
    rw [integral_sub (hmass.const_mul (1 / κ)) (hstiff.const_mul ((2 * Δt) / 3)),
      integral_const_mul, integral_const_mul]
  rw [hrewrite]
  have hcont : Continuous
      (fun Δt : ℝ =>
        (1 / κ) * (∫ X, φp i X * φp j X ∂μ₀) -
          ((2 * Δt) / 3) * (∫ X, stiffnessIntegrand i j X ∂μ₀)) := by
    fun_prop
  simpa using hcont.tendsto (0 : ℝ)

/-- In the incompressible limit `κ → ∞` for fixed `Δt`, `P^n_{ij}` converges to the
weighted Poisson operator `-(2 Δt / 3) ∫_{Ω₀} (H̃^{n,n-1} ∇₀ φ_{p,i}) · (H^n ∇₀ φ_{p,j}) dV`
(line 463). -/
theorem tendsto_schurPreconditionerEntry_incompressible {XSpace : Type*} [MeasurableSpace XSpace]
    (μ₀ : Measure XSpace) (Δt : ℝ) (φp : ℕ → XSpace → ℝ)
    (stiffnessIntegrand : ℕ → ℕ → XSpace → ℝ) (i j : ℕ)
    (hmass : Integrable (fun X => φp i X * φp j X) μ₀)
    (hstiff : Integrable (stiffnessIntegrand i j) μ₀) :
    Tendsto (fun κ : ℝ => schurPreconditionerEntry μ₀ κ Δt φp stiffnessIntegrand i j)
      atTop (𝓝 (-(((2 * Δt) / 3) * ∫ X, stiffnessIntegrand i j X ∂μ₀))) := by
  have hrewrite :
      (fun κ : ℝ => schurPreconditionerEntry μ₀ κ Δt φp stiffnessIntegrand i j) =
        fun κ : ℝ =>
          (1 / κ) * (∫ X, φp i X * φp j X ∂μ₀) -
            ((2 * Δt) / 3) * (∫ X, stiffnessIntegrand i j X ∂μ₀) := by
    ext κ
    unfold schurPreconditionerEntry
    rw [integral_sub (hmass.const_mul (1 / κ)) (hstiff.const_mul ((2 * Δt) / 3)),
      integral_const_mul, integral_const_mul]
  rw [hrewrite]
  have h1 : Tendsto (fun κ : ℝ => (1 / κ) * ∫ X, φp i X * φp j X ∂μ₀) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero.mul_const (∫ X, φp i X * φp j X ∂μ₀)
  simpa using h1.sub_const (((2 * Δt) / 3) * ∫ X, stiffnessIntegrand i j X ∂μ₀)

end Papers.arxiv_2502_14284
