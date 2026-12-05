module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moysey Brio, Jean-Guy Caputo, "Numerical
   analysis of scattering on combinatorial graphs", arXiv:2508.20781 (v1),
   https://arxiv.org/abs/2508.20781v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2508_20781.ScatteringFormalism

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Complex

/-!
# Unidirectional Scattering on the Complete Triangle Graph `K_3`

This module formalizes the worked two-lead scattering example on the complete graph `K_3`
from Moysey Brio and Jean-Guy Caputo, "Numerical analysis of scattering on combinatorial graphs"
(`arXiv:2508.20781v1`).

## Main declarations

- `Papers.arxiv_2508_20781.triangleGraph`, `Papers.arxiv_2508_20781.triangleAttach`:
  complete graph `K_3` on `Fin 3` and injective attachment of the transmitted lead (`0 ↦ 2`) and
  incident/reflected lead (`1 ↦ 0`).
- `Papers.arxiv_2508_20781.sysEXMatrix`, `Papers.arxiv_2508_20781.sysEXRhs`,
  `Papers.arxiv_2508_20781.sysEX_eq_scatSys`,
  `Papers.arxiv_2508_20781.sysEX_iff_scalar_equations`: explicit 5-by-5 linear system,
  identification with `scatteringBlockMatrix` / `scatteringBlockRhs`, and equivalence with the
  five scalar Helmholtz and lead equations.
- `Papers.arxiv_2508_20781.triangleDenom`, `Papers.arxiv_2508_20781.triangleA`,
  `Papers.arxiv_2508_20781.triangleB`, `Papers.arxiv_2508_20781.trianglePsi`,
  `Papers.arxiv_2508_20781.triangle_solves_scatSys`,
  `Papers.arxiv_2508_20781.triangle_scatSys_iff`,
  `Papers.arxiv_2508_20781.triangle_scatteringMatrix_eq`: nonvanishing denominator on `[0, 2]`,
  closed-form solution on `[0, 2]`, uniqueness on `(0, 2)`, and agreement with `scatteringMatrix`
  away from interior resonances.
- `Papers.arxiv_2508_20781.triangle_energy_conservation`,
  `Papers.arxiv_2508_20781.triangle_total_reflection_sqrt_three`,
  `Papers.arxiv_2508_20781.triangle_kZero_and_kTwo_transparency`: rational formulas for
  `|a|^2` and `|b|^2`, total reflection at `k = √3` matching the multiplicity-2 eigenvalue `3` of
  `K_3`, transparency at `k = 0` and `k = 2`, one-sided limits along `(0, 2)`, and explicit
  1-dimensional kernels and solution families at `k = 0` and `k = 2`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_20781

open Filter
open scoped Matrix Topology

/-! ## Graph, Lead Attachment, and Explicit Linear System `sysEX` -/

/-- Complete graph `K_3` on three vertices (`0`, `1`, `2` corresponding to `1`, `2`, `3`). -/
def triangleGraph : SimpleGraph (Fin 3) :=
  ⊤

/-- Definitional unfolding of `triangleGraph`. -/
theorem triangleGraph_def : triangleGraph = (⊤ : SimpleGraph (Fin 3)) := by rfl

/-- Adjacency characterization of `triangleGraph`. -/
@[simp]
theorem triangleGraph_adj (i j : Fin 3) : triangleGraph.Adj i j ↔ i ≠ j := by rfl

/-- Computable decidability of adjacency on `triangleGraph`. -/
instance instDecidableRelTriangleGraphAdj : DecidableRel triangleGraph.Adj :=
  fun a b ↦ decidable_of_iff (a ≠ b) (triangleGraph_adj a b).symm

/-- Lead attachment map for `K_3`: lead `0` (right/transmitted `a`) attaches at vertex `2`, and
lead `1` (left/incident+reflected `b`) attaches at vertex `0`. -/
def triangleAttach : Fin 2 → Fin 3 :=
  ![2, 0]

/-- Definitional unfolding of `triangleAttach`. -/
theorem triangleAttach_def : triangleAttach = ![2, 0] := by rfl

/-- Pointwise evaluation of `triangleAttach`. -/
theorem triangleAttach_apply (l : Fin 2) : triangleAttach l = ![2, 0] l := by rfl

/-- Attachment vertex for lead `0`. -/
@[simp]
theorem triangleAttach_zero : triangleAttach 0 = 2 := by rfl

/-- Attachment vertex for lead `1`. -/
@[simp]
theorem triangleAttach_one : triangleAttach 1 = 0 := by rfl

/-- The two leads attach to distinct vertices of `K_3`. -/
theorem triangleAttach_injective : Function.Injective triangleAttach := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Explicit entries of the graph Laplacian `K_3.lapMatrix ℝ`. -/
theorem lapMatrix_triangleGraph :
    triangleGraph.lapMatrix ℝ = !![(2 : ℝ), -1, -1; -1, 2, -1; -1, -1, 2] := by
  have hdeg : ∀ v : Fin 3, triangleGraph.degree v = 2 := fun v ↦ by fin_cases v <;> decide
  ext i j
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, triangleGraph_adj]
  fin_cases i <;> fin_cases j <;> simp [hdeg]

/-- Explicit entries of the internal graph Laplacian `L₀ = -K_3.lapMatrix ℝ`. -/
theorem internalLap_triangleGraph :
    internalLap triangleGraph = !![(-2 : ℝ), 1, 1; 1, -2, 1; 1, 1, -2] := by
  rw [internalLap_def, lapMatrix_triangleGraph]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit entries of the lead attachment matrix `W = leadMatrix triangleAttach`. -/
theorem leadMatrix_triangleAttach :
    leadMatrix triangleAttach = !![(0 : ℝ), 1; 0, 0; 1, 0] := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [leadMatrix_apply]

/-- Explicit entries of the diagonal lead-degree matrix `D̃ = W * Wᵀ` for `triangleAttach`. -/
theorem leadDegreeMatrix_triangleAttach :
    leadDegreeMatrix triangleAttach = !![(1 : ℝ), 0, 0; 0, 0, 0; 0, 0, 1] := by
  rw [leadDegreeMatrix_def, leadMatrix_triangleAttach]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit 5-by-5 block matrix for the `K_3` two-lead scattering system `sysEX`. -/
noncomputable def sysEXMatrix (k : ℝ) : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ :=
  let c : ℂ := -Complex.exp (-Complex.I * dispersionAlpha k)
  Matrix.fromBlocks
    !![(k : ℂ) ^ 2 - 3, 1, 1;
       1, (k : ℂ) ^ 2 - 2, 1;
       1, 1, (k : ℂ) ^ 2 - 3]
    !![(0 : ℂ), 1; 0, 0; 1, 0]
    !![(0 : ℂ), 0, 1; 1, 0, 0]
    !![c, 0; 0, c]

/-- Definitional unfolding of `sysEXMatrix`. -/
theorem sysEXMatrix_def (k : ℝ) :
    sysEXMatrix k =
      Matrix.fromBlocks
        !![(k : ℂ) ^ 2 - 3, 1, 1;
           1, (k : ℂ) ^ 2 - 2, 1;
           1, 1, (k : ℂ) ^ 2 - 3]
        !![(0 : ℂ), 1; 0, 0; 1, 0]
        !![(0 : ℂ), 0, 1; 1, 0, 0]
        !![-Complex.exp (-Complex.I * dispersionAlpha k), 0;
           0, -Complex.exp (-Complex.I * dispersionAlpha k)] := by rfl

/-- Explicit right-hand side vector for the `K_3` two-lead scattering system `sysEX`. -/
noncomputable def sysEXRhs (k : ℝ) : Fin 3 ⊕ Fin 2 → ℂ :=
  Sum.elim ![-1, 0, 0] ![0, Complex.exp (Complex.I * dispersionAlpha k)]

/-- Definitional unfolding of `sysEXRhs`. -/
theorem sysEXRhs_def (k : ℝ) :
    sysEXRhs k = Sum.elim ![-1, 0, 0] ![0, Complex.exp (Complex.I * dispersionAlpha k)] := by
  rfl

/-- Interior component of `sysEXRhs`. -/
@[simp]
theorem sysEXRhs_inl (k : ℝ) (i : Fin 3) : sysEXRhs k (Sum.inl i) = ![-1, 0, 0] i := by rfl

/-- Lead component of `sysEXRhs`. -/
@[simp]
theorem sysEXRhs_inr (k : ℝ) (l : Fin 2) :
    sysEXRhs k (Sum.inr l) = ![0, Complex.exp (Complex.I * dispersionAlpha k)] l := by rfl

/-- The explicit `sysEX` linear system equals `scatteringBlockMatrix` and `scatteringBlockRhs`
for `triangleGraph`, `triangleAttach`, unit impedance `v = 1`, and incident wave `![0, 1]`. -/
theorem sysEX_eq_scatSys (k : ℝ) :
    sysEXMatrix k = scatteringBlockMatrix triangleGraph triangleAttach 1 k ∧
      sysEXRhs k = scatteringBlockRhs triangleAttach k ![0, 1] := by
  constructor
  · rw [sysEXMatrix_def, scatteringBlockMatrix_def]
    congr 1
    · rw [internalHelmholtz_def, internalLap_triangleGraph, leadDegreeMatrix_triangleAttach]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · rw [leadMatrix_triangleAttach]
      ext i l
      fin_cases i <;> fin_cases l <;> simp
    · rw [leadMatrix_triangleAttach]
      ext l i
      fin_cases l <;> fin_cases i <;> simp
    · ext l₁ l₂
      fin_cases l₁ <;> fin_cases l₂ <;> simp
  · rw [sysEXRhs_def, scatteringBlockRhs_def]
    ext x
    rcases x with i | l
    · fin_cases i <;>
        simp [leadMatrix_triangleAttach, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases l <;> simp

/-- Componentwise characterization of `sysEXMatrix k *ᵥ Sum.elim ψ ![a, b] = r`. -/
private theorem sysEXMatrix_mulVec_eq_iff (k : ℝ) (ψ : Fin 3 → ℂ) (a b : ℂ)
    (r : Fin 3 ⊕ Fin 2 → ℂ) :
    sysEXMatrix k *ᵥ Sum.elim ψ ![a, b] = r ↔
      ((k : ℂ) ^ 2 - 3) * ψ 0 + ψ 1 + ψ 2 + b = r (Sum.inl 0) ∧
        ψ 0 + ((k : ℂ) ^ 2 - 2) * ψ 1 + ψ 2 = r (Sum.inl 1) ∧
        ψ 0 + ψ 1 + ((k : ℂ) ^ 2 - 3) * ψ 2 + a = r (Sum.inl 2) ∧
        ψ 2 - Complex.exp (-Complex.I * dispersionAlpha k) * a = r (Sum.inr 0) ∧
        ψ 0 - Complex.exp (-Complex.I * dispersionAlpha k) * b = r (Sum.inr 1) := by
  rw [sysEXMatrix_def, Matrix.fromBlocks_mulVec]
  have hsum : ∀ (u : Fin 3 → ℂ) (w : Fin 2 → ℂ),
      Sum.elim u w = r ↔
        u 0 = r (Sum.inl 0) ∧ u 1 = r (Sum.inl 1) ∧ u 2 = r (Sum.inl 2) ∧
          w 0 = r (Sum.inr 0) ∧ w 1 = r (Sum.inr 1) := by
    intro u w
    constructor
    · intro h
      exact ⟨congrFun h (Sum.inl 0), congrFun h (Sum.inl 1), congrFun h (Sum.inl 2),
        congrFun h (Sum.inr 0), congrFun h (Sum.inr 1)⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩
      ext x
      rcases x with i | l
      · fin_cases i <;> assumption
      · fin_cases l <;> assumption
  rw [hsum]
  simp only [Pi.add_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
    add_zero, zero_add, zero_sub, one_mul, neg_mul, ← sub_eq_add_neg, add_assoc]

/-- Equivalence between `sysEX` and the five scalar Helmholtz and lead-interface equations on
the propagating band `k ∈ [0, 2]`. -/
theorem sysEX_iff_scalar_equations {k : ℝ} (hk : k ∈ Set.Icc 0 2)
    (ψ : Fin 3 → ℂ) (a b : ℂ) :
    sysEXMatrix k *ᵥ Sum.elim ψ ![a, b] = sysEXRhs k ↔
      (-3 : ℂ) * ψ 0 + (1 + b) + ψ 1 + ψ 2 + (k : ℂ) ^ 2 * ψ 0 = 0 ∧
        (-2 : ℂ) * ψ 1 + ψ 0 + ψ 2 + (k : ℂ) ^ 2 * ψ 1 = 0 ∧
        (-3 : ℂ) * ψ 2 + ψ 0 + ψ 1 + a + (k : ℂ) ^ 2 * ψ 2 = 0 ∧
        (-2 : ℂ) * (1 + b) + ψ 0 +
          (Complex.exp (-Complex.I * dispersionAlpha k) +
            b * Complex.exp (Complex.I * dispersionAlpha k)) +
          (k : ℂ) ^ 2 * (1 + b) = 0 ∧
        (-2 : ℂ) * a + ψ 2 + a * Complex.exp (Complex.I * dispersionAlpha k) +
          (k : ℂ) ^ 2 * a = 0 := by
  rw [sysEXMatrix_mulVec_eq_iff]
  simp only [sysEXRhs_inl, sysEXRhs_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hdisp : Complex.exp (Complex.I * dispersionAlpha k) +
      Complex.exp (-Complex.I * dispersionAlpha k) = 2 - (k : ℂ) ^ 2 :=
    cexp_dispersionAlpha_add_neg hk.1 hk.2
  have hcoeff : Complex.exp (Complex.I * dispersionAlpha k) =
      2 - (k : ℂ) ^ 2 - Complex.exp (-Complex.I * dispersionAlpha k) :=
    eq_sub_of_add_eq hdisp
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    rw [hcoeff] at h4 ⊢
    refine ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2,
      by linear_combination h4, by linear_combination h3⟩
  · rintro ⟨h0, h1, h2, h4, h3⟩
    rw [hcoeff] at h4 h3 ⊢
    refine ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2,
      by linear_combination h3, by linear_combination h4⟩

/-! ## Closed-Form Solution on `[0, 2]` and Uniqueness on `(0, 2)` -/

/-- Denominator `2 e^{i α(k)} + 1` in the closed-form `K_3` scattering solution. -/
noncomputable def triangleDenom (k : ℝ) : ℂ :=
  2 * Complex.exp (Complex.I * dispersionAlpha k) + 1

/-- Definitional unfolding of `triangleDenom`. -/
theorem triangleDenom_def :
    triangleDenom = fun k ↦ 2 * Complex.exp (Complex.I * dispersionAlpha k) + 1 := by rfl

/-- Pointwise evaluation of `triangleDenom`. -/
@[simp]
theorem triangleDenom_apply (k : ℝ) :
    triangleDenom k = 2 * Complex.exp (Complex.I * dispersionAlpha k) + 1 := by rfl

/-- Closed-form transmission amplitude `a(k)` for `K_3`. -/
noncomputable def triangleA (k : ℝ) : ℂ :=
  let z := Complex.exp (Complex.I * dispersionAlpha k)
  z ^ 3 * (z ^ 2 + z + 1) / triangleDenom k

/-- Definitional unfolding of `triangleA`. -/
theorem triangleA_def :
    triangleA = fun k ↦
      let z := Complex.exp (Complex.I * dispersionAlpha k)
      z ^ 3 * (z ^ 2 + z + 1) / triangleDenom k := by rfl

/-- Pointwise evaluation of `triangleA`. -/
@[simp]
theorem triangleA_apply (k : ℝ) :
    triangleA k =
      Complex.exp (Complex.I * dispersionAlpha k) ^ 3 *
          (Complex.exp (Complex.I * dispersionAlpha k) ^ 2 +
            Complex.exp (Complex.I * dispersionAlpha k) + 1) /
        (2 * Complex.exp (Complex.I * dispersionAlpha k) + 1) := by rfl

/-- Closed-form reflection amplitude `b(k)` for `K_3`. -/
noncomputable def triangleB (k : ℝ) : ℂ :=
  let z := Complex.exp (Complex.I * dispersionAlpha k)
  z ^ 3 * (z - 1) * (z + 1) / triangleDenom k

/-- Definitional unfolding of `triangleB`. -/
theorem triangleB_def :
    triangleB = fun k ↦
      let z := Complex.exp (Complex.I * dispersionAlpha k)
      z ^ 3 * (z - 1) * (z + 1) / triangleDenom k := by rfl

/-- Pointwise evaluation of `triangleB`. -/
@[simp]
theorem triangleB_apply (k : ℝ) :
    triangleB k =
      Complex.exp (Complex.I * dispersionAlpha k) ^ 3 *
          (Complex.exp (Complex.I * dispersionAlpha k) - 1) *
          (Complex.exp (Complex.I * dispersionAlpha k) + 1) /
        (2 * Complex.exp (Complex.I * dispersionAlpha k) + 1) := by rfl

/-- Closed-form interior vertex wavefunction `ψ(k)` on `K_3`. -/
noncomputable def trianglePsi (k : ℝ) : Fin 3 → ℂ :=
  let z := Complex.exp (Complex.I * dispersionAlpha k)
  let d := triangleDenom k
  ![z * (z ^ 3 + z + 1) / d, z ^ 2, z ^ 2 * (z ^ 2 + z + 1) / d]

/-- Definitional unfolding of `trianglePsi`. -/
theorem trianglePsi_def :
    trianglePsi = fun k ↦
      let z := Complex.exp (Complex.I * dispersionAlpha k)
      let d := triangleDenom k
      ![z * (z ^ 3 + z + 1) / d, z ^ 2, z ^ 2 * (z ^ 2 + z + 1) / d] := by rfl

/-- Pointwise evaluation of `trianglePsi`. -/
@[simp]
theorem trianglePsi_apply (k : ℝ) :
    trianglePsi k =
      ![Complex.exp (Complex.I * dispersionAlpha k) *
            (Complex.exp (Complex.I * dispersionAlpha k) ^ 3 +
              Complex.exp (Complex.I * dispersionAlpha k) + 1) /
          (2 * Complex.exp (Complex.I * dispersionAlpha k) + 1),
        Complex.exp (Complex.I * dispersionAlpha k) ^ 2,
        Complex.exp (Complex.I * dispersionAlpha k) ^ 2 *
            (Complex.exp (Complex.I * dispersionAlpha k) ^ 2 +
              Complex.exp (Complex.I * dispersionAlpha k) + 1) /
          (2 * Complex.exp (Complex.I * dispersionAlpha k) + 1)] := by rfl

/-- Conjugate of `e^{i α}` equals `e^{-i α}` for real `α`. -/
private theorem star_cexp_I_ofReal (α : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * α)) = Complex.exp (-Complex.I * α) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- Squared modulus `‖triangleDenom k‖^2 = 9 - 2 k^2` on the propagating band `k ∈ [0, 2]`. -/
theorem triangleDenom_normSq {k : ℝ} (hk : k ∈ Set.Icc 0 2) :
    ‖triangleDenom k‖ ^ 2 = 9 - 2 * k ^ 2 := by
  set z := Complex.exp (Complex.I * dispersionAlpha k)
  set zInv := Complex.exp (-Complex.I * dispersionAlpha k)
  have hzInv : z * zInv = 1 := by
    dsimp only [z, zInv]
    rw [← Complex.exp_add]
    simp
  have hdisp : z + zInv = 2 - (k : ℂ) ^ 2 := cexp_dispersionAlpha_add_neg hk.1 hk.2
  have hconj : starRingEnd ℂ (2 * z + 1) = 2 * zInv + 1 := by
    simp only [map_add, map_mul, map_ofNat, map_one, z, zInv, star_cexp_I_ofReal]
  have hC : ((‖triangleDenom k‖ ^ 2 : ℝ) : ℂ) = ((9 - 2 * k ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, triangleDenom_apply]
    change starRingEnd ℂ (2 * z + 1) * (2 * z + 1) = ((9 - 2 * k ^ 2 : ℝ) : ℂ)
    rw [hconj]
    calc
      (2 * zInv + 1) * (2 * z + 1) = 4 * (z * zInv) + 2 * (z + zInv) + 1 := by ring
      _ = 4 * 1 + 2 * (2 - (k : ℂ) ^ 2) + 1 := by rw [hzInv, hdisp]
      _ = ((9 - 2 * k ^ 2 : ℝ) : ℂ) := by push_cast; ring
  exact Complex.ofReal_inj.mp hC

/-- Nonvanishing of `triangleDenom k` across the entire propagating band `k ∈ [0, 2]`. -/
theorem triangleDenom_ne_zero {k : ℝ} (hk : k ∈ Set.Icc 0 2) :
    triangleDenom k ≠ 0 := by
  have hnorm : ‖triangleDenom k‖ ^ 2 = 9 - 2 * k ^ 2 := triangleDenom_normSq hk
  have hpos : 0 < ‖triangleDenom k‖ ^ 2 := by
    rw [hnorm]
    nlinarith [hk.1, hk.2]
  intro hzero
  rw [hzero, norm_zero, sq, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Rational verification of the five `sysEX` equations for a nonzero complex phase `z` with
`2 * z + 1 ≠ 0` and `k^2 = 2 - z - z⁻¹`. -/
private theorem triangle_poly_solves (z : ℂ) (hz : z ≠ 0) (hd : 2 * z + 1 ≠ 0) :
    ((2 - z - z⁻¹ - 3) * (z * (z ^ 3 + z + 1) / (2 * z + 1)) + z ^ 2 +
        z ^ 2 * (z ^ 2 + z + 1) / (2 * z + 1) +
        z ^ 3 * (z - 1) * (z + 1) / (2 * z + 1) = -1) ∧
      (z * (z ^ 3 + z + 1) / (2 * z + 1) + (2 - z - z⁻¹ - 2) * z ^ 2 +
        z ^ 2 * (z ^ 2 + z + 1) / (2 * z + 1) = 0) ∧
      (z * (z ^ 3 + z + 1) / (2 * z + 1) + z ^ 2 +
        (2 - z - z⁻¹ - 3) * (z ^ 2 * (z ^ 2 + z + 1) / (2 * z + 1)) +
        z ^ 3 * (z ^ 2 + z + 1) / (2 * z + 1) = 0) ∧
      (z ^ 2 * (z ^ 2 + z + 1) / (2 * z + 1) -
        z⁻¹ * (z ^ 3 * (z ^ 2 + z + 1) / (2 * z + 1)) = 0) ∧
      (z * (z ^ 3 + z + 1) / (2 * z + 1) -
        z⁻¹ * (z ^ 3 * (z - 1) * (z + 1) / (2 * z + 1)) = z) := by
  have hd' : 1 + z * 2 ≠ 0 := fun h ↦ hd (by linear_combination h)
  have hinv_d : (1 + z * 2) * (1 + z * 2)⁻¹ = 1 := mul_inv_cancel₀ hd'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hd, hz]; ring
  · field_simp [hd, hz]; linear_combination (z + z ^ 3) * hinv_d
  · field_simp [hd, hz]; linear_combination -(z ^ 2) * hinv_d
  · field_simp [hd, hz]; ring
  · field_simp [hd, hz]; linear_combination hinv_d

/-- The closed-form triple `(trianglePsi k, triangleA k, triangleB k)` solves `sysEX` for all
`k ∈ [0, 2]`. -/
theorem triangle_solves_sysEX {k : ℝ} (hk : k ∈ Set.Icc 0 2) :
    sysEXMatrix k *ᵥ Sum.elim (trianglePsi k) ![triangleA k, triangleB k] = sysEXRhs k := by
  have hz : Complex.exp (Complex.I * dispersionAlpha k) ≠ 0 := Complex.exp_ne_zero _
  have hd : 2 * Complex.exp (Complex.I * dispersionAlpha k) + 1 ≠ 0 := by
    simpa [triangleDenom_apply] using triangleDenom_ne_zero hk
  have hinv : Complex.exp (-Complex.I * dispersionAlpha k) =
      (Complex.exp (Complex.I * dispersionAlpha k))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hdisp : Complex.exp (Complex.I * dispersionAlpha k) +
      (Complex.exp (Complex.I * dispersionAlpha k))⁻¹ = 2 - (k : ℂ) ^ 2 := by
    rw [← hinv]
    exact cexp_dispersionAlpha_add_neg hk.1 hk.2
  have hk2 : (k : ℂ) ^ 2 = 2 - Complex.exp (Complex.I * dispersionAlpha k) -
      (Complex.exp (Complex.I * dispersionAlpha k))⁻¹ := by
    linear_combination hdisp
  rw [sysEXMatrix_mulVec_eq_iff]
  simp only [trianglePsi_apply, triangleA_apply, triangleB_apply, sysEXRhs_inl, sysEXRhs_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hinv, hk2]
  exact triangle_poly_solves (Complex.exp (Complex.I * dispersionAlpha k)) hz hd

/-- The closed-form triple solves the general block scattering system `scatSys` on `[0, 2]`. -/
theorem triangle_solves_scatSys {k : ℝ} (hk : k ∈ Set.Icc 0 2) :
    scatteringBlockMatrix triangleGraph triangleAttach 1 k *ᵥ
        Sum.elim (trianglePsi k) ![triangleA k, triangleB k] =
      scatteringBlockRhs triangleAttach k ![0, 1] := by
  rw [← (sysEX_eq_scatSys k).1, ← (sysEX_eq_scatSys k).2]
  exact triangle_solves_sysEX hk

/-- Uniqueness of the solution to `sysEX` in the open propagating band `(0, 2)` (bypassing the
interior resonances where `F` becomes singular). -/
theorem triangle_sysEX_iff {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (ψ : Fin 3 → ℂ) (a b : ℂ) :
    sysEXMatrix k *ᵥ Sum.elim ψ ![a, b] = sysEXRhs k ↔
      ψ = trianglePsi k ∧ a = triangleA k ∧ b = triangleB k := by
  constructor
  · intro hsol
    have h0 := triangle_solves_sysEX ⟨hk0.le, hk2.le⟩
    set dψ : Fin 3 → ℂ := ψ - trianglePsi k
    set da : ℂ := a - triangleA k
    set db : ℂ := b - triangleB k
    have hdiffVec :
        Sum.elim ψ ![a, b] - Sum.elim (trianglePsi k) ![triangleA k, triangleB k] =
          Sum.elim dψ ![da, db] := by
      ext x
      rcases x with i | l
      · rfl
      · fin_cases l <;> rfl
    have hker : sysEXMatrix k *ᵥ Sum.elim dψ ![da, db] = 0 := by
      rw [← hdiffVec, Matrix.mulVec_sub, hsol, h0, sub_self]
    rw [sysEXMatrix_mulVec_eq_iff] at hker
    rcases hker with ⟨r0, r1, r2, r3, r4⟩
    simp only [Pi.zero_apply] at r0 r1 r2 r3 r4
    set z := Complex.exp (Complex.I * dispersionAlpha k)
    have hz : z ≠ 0 := Complex.exp_ne_zero _
    have hzInv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have hd : 2 * z + 1 ≠ 0 := by
      simpa [triangleDenom_apply, z] using triangleDenom_ne_zero ⟨hk0.le, hk2.le⟩
    have hinv : Complex.exp (-Complex.I * dispersionAlpha k) = z⁻¹ := by
      dsimp only [z]
      rw [← Complex.exp_neg]
      congr 1
      ring
    have hdisp : z + z⁻¹ = 2 - (k : ℂ) ^ 2 := by
      rw [← hinv]
      exact cexp_dispersionAlpha_add_neg hk0.le hk2.le
    have hk2' : (k : ℂ) ^ 2 = 2 - z - z⁻¹ := by linear_combination hdisp
    have hzim : 0 < z.im := by
      have hmul : Complex.I * (dispersionAlpha k : ℂ) = (dispersionAlpha k : ℂ) * Complex.I :=
        mul_comm _ _
      dsimp only [z]
      rw [hmul, Complex.exp_ofReal_mul_I_im]
      exact sin_dispersionAlpha_pos hk0 hk2
    have hz_ne_one : z - 1 ≠ 0 := by
      intro h
      have him := congrArg Complex.im (sub_eq_zero.mp h)
      simp only [Complex.one_im] at him
      linarith
    have hz_ne_neg_one : z + 1 ≠ 0 := by
      intro h
      have him := congrArg Complex.im (add_eq_zero_iff_eq_neg.mp h)
      simp only [Complex.neg_im, Complex.one_im, neg_zero] at him
      linarith
    rw [hinv] at r3 r4
    have hda : da = z * dψ 2 := by
      calc da = z * (z⁻¹ * da) := by rw [← mul_assoc, hzInv, one_mul]
        _ = z * dψ 2 := by rw [← sub_eq_zero.mp r3]
    have hdb : db = z * dψ 0 := by
      calc db = z * (z⁻¹ * db) := by rw [← mul_assoc, hzInv, one_mul]
        _ = z * dψ 0 := by rw [← sub_eq_zero.mp r4]
    have hdiff02 : (2 * z + 1) * z⁻¹ * (dψ 0 - dψ 2) = 0 := by
      linear_combination (r2 - r0) + (dψ 0 - dψ 2) * hk2' + hdb - hda + 2 * (dψ 0 - dψ 2) * hzInv
    have hdψ02 : dψ 0 = dψ 2 := by
      have hfac : (2 * z + 1) * z⁻¹ ≠ 0 := mul_ne_zero hd (inv_ne_zero hz)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff02).resolve_left hfac)
    have hdψ1 : dψ 1 = z⁻¹ * dψ 0 := by
      have r0' := r0
      rw [hk2', ← hdψ02, hdb] at r0'
      linear_combination r0'
    have hprod0 : (z - 1) * (z + 1) * dψ 0 = 0 := by
      have r1' := r1
      rw [hk2', ← hdψ02, hdψ1] at r1'
      have hzr1 : z ^ 2 * (dψ 0 + (2 - z - z⁻¹ - 2) * (z⁻¹ * dψ 0) + dψ 0) = 0 := by
        rw [r1', mul_zero]
      calc (z - 1) * (z + 1) * dψ 0
          = z ^ 2 * (dψ 0 + (2 - z - z⁻¹ - 2) * (z⁻¹ * dψ 0) + dψ 0) +
              (z ^ 2 + z * z⁻¹ + 1) * (z * z⁻¹ - 1) * dψ 0 := by ring
        _ = 0 := by rw [hzr1, hzInv]; ring
    have hdψ0 : dψ 0 = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero hz_ne_one hz_ne_neg_one)
    have hdψ2 : dψ 2 = 0 := hdψ02.symm.trans hdψ0
    have hdψ1' : dψ 1 = 0 := by rw [hdψ1, hdψ0, mul_zero]
    have hda0 : da = 0 := by rw [hda, hdψ2, mul_zero]
    have hdb0 : db = 0 := by rw [hdb, hdψ0, mul_zero]
    refine ⟨?_, sub_eq_zero.mp hda0, sub_eq_zero.mp hdb0⟩
    ext i
    fin_cases i
    · exact sub_eq_zero.mp hdψ0
    · exact sub_eq_zero.mp hdψ1'
    · exact sub_eq_zero.mp hdψ2
  · rintro ⟨rfl, rfl, rfl⟩
    exact triangle_solves_sysEX ⟨hk0.le, hk2.le⟩

/-- Equivalence characterization of `scatSys` on `K_3` for `k ∈ (0, 2)`: the closed-form
`(trianglePsi k, triangleA k, triangleB k)` is the unique solution. -/
theorem triangle_scatSys_iff {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (ψ : Fin 3 → ℂ) (a b : ℂ) :
    scatteringBlockMatrix triangleGraph triangleAttach 1 k *ᵥ Sum.elim ψ ![a, b] =
        scatteringBlockRhs triangleAttach k ![0, 1] ↔
      ψ = trianglePsi k ∧ a = triangleA k ∧ b = triangleB k := by
  rw [← (sysEX_eq_scatSys k).1, ← (sysEX_eq_scatSys k).2]
  exact triangle_sysEX_iff hk0 hk2 ψ a b

/-- Away from interior resonances (`IsUnit (interiorMatrix ...)`), applying `scatteringMatrix` to
the unit left-incident vector `![0, 1]` yields `![triangleA k, triangleB k]`. -/
theorem triangle_scatteringMatrix_eq {k : ℝ}
    (hF : IsUnit (interiorMatrix triangleGraph triangleAttach 1 k))
    (hk0 : 0 < k) (hk2 : k < 2) :
    scatteringMatrix triangleGraph triangleAttach 1 k *ᵥ ![0, 1] =
      ![triangleA k, triangleB k] := by
  have hsol := triangle_solves_scatSys ⟨hk0.le, hk2.le⟩
  exact ((scatSys_iff_scatteringMatrix hF hk0 hk2 ![0, 1]
    ![triangleA k, triangleB k] (trianglePsi k)).mp hsol).1.symm

/-! ## Energy Conservation, `k = √3` Resonance, and `k = 0, 2` Transparency -/

/-- Exact rational formula `‖triangleA k‖^2 = (3 - k^2)^2 / (9 - 2 k^2)` on `[0, 2]`. -/
theorem norm_sq_triangleA {k : ℝ} (hk : k ∈ Set.Icc 0 2) :
    ‖triangleA k‖ ^ 2 = (3 - k ^ 2) ^ 2 / (9 - 2 * k ^ 2) := by
  set z := Complex.exp (Complex.I * dispersionAlpha k)
  set zInv := Complex.exp (-Complex.I * dispersionAlpha k)
  have hz_norm : ‖z‖ = 1 := by
    have hmul : Complex.I * (dispersionAlpha k : ℂ) = (dispersionAlpha k : ℂ) * Complex.I :=
      mul_comm _ _
    dsimp only [z]
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  have hzInv : z * zInv = 1 := by
    dsimp only [z, zInv]
    rw [← Complex.exp_add]
    simp
  have hdisp : z + zInv = 2 - (k : ℂ) ^ 2 := cexp_dispersionAlpha_add_neg hk.1 hk.2
  have hnum_eq : z ^ 2 + z + 1 = z * ((3 - k ^ 2 : ℝ) : ℂ) := by
    calc
      z ^ 2 + z + 1 = z ^ 2 + z + z * zInv := by rw [hzInv]
      _ = z * (z + zInv + 1) := by ring
      _ = z * ((3 - k ^ 2 : ℝ) : ℂ) := by rw [hdisp]; push_cast; ring
  have hnum_norm : ‖z ^ 2 + z + 1‖ ^ 2 = (3 - k ^ 2) ^ 2 := by
    rw [hnum_eq, norm_mul, hz_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [triangleA_apply]
  change ‖z ^ 3 * (z ^ 2 + z + 1) / triangleDenom k‖ ^ 2 = (3 - k ^ 2) ^ 2 / (9 - 2 * k ^ 2)
  rw [norm_div, norm_mul, norm_pow, hz_norm, one_pow, one_mul, div_pow, hnum_norm,
    triangleDenom_normSq hk]

/-- Exact rational formula `‖triangleB k‖^2 = k^2 (4 - k^2) / (9 - 2 k^2)` on `[0, 2]`. -/
theorem norm_sq_triangleB {k : ℝ} (hk : k ∈ Set.Icc 0 2) :
    ‖triangleB k‖ ^ 2 = k ^ 2 * (4 - k ^ 2) / (9 - 2 * k ^ 2) := by
  set z := Complex.exp (Complex.I * dispersionAlpha k)
  set zInv := Complex.exp (-Complex.I * dispersionAlpha k)
  have hz_norm : ‖z‖ = 1 := by
    have hmul : Complex.I * (dispersionAlpha k : ℂ) = (dispersionAlpha k : ℂ) * Complex.I :=
      mul_comm _ _
    dsimp only [z]
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  have hzInv : z * zInv = 1 := by
    dsimp only [z, zInv]
    rw [← Complex.exp_add]
    simp
  have hdisp : z + zInv = 2 - (k : ℂ) ^ 2 := cexp_dispersionAlpha_add_neg hk.1 hk.2
  have hconj : starRingEnd ℂ (z ^ 2 - 1) = zInv ^ 2 - 1 := by
    simp only [map_sub, map_pow, map_one, z, zInv, star_cexp_I_ofReal]
  have hnum_C : ((‖(z - 1) * (z + 1)‖ ^ 2 : ℝ) : ℂ) = ((k ^ 2 * (4 - k ^ 2) : ℝ) : ℂ) := by
    have hsq : (z - 1) * (z + 1) = z ^ 2 - 1 := by ring
    rw [hsq, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    change starRingEnd ℂ (z ^ 2 - 1) * (z ^ 2 - 1) = ((k ^ 2 * (4 - k ^ 2) : ℝ) : ℂ)
    rw [hconj]
    calc
      (zInv ^ 2 - 1) * (z ^ 2 - 1) =
          (z * zInv) ^ 2 - (z + zInv) ^ 2 + 2 * (z * zInv) + 1 := by ring
      _ = 1 ^ 2 - (2 - (k : ℂ) ^ 2) ^ 2 + 2 * 1 + 1 := by rw [hdisp, hzInv]
      _ = ((k ^ 2 * (4 - k ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have hnum_norm : ‖(z - 1) * (z + 1)‖ ^ 2 = k ^ 2 * (4 - k ^ 2) :=
    Complex.ofReal_inj.mp hnum_C
  rw [triangleB_apply]
  change ‖z ^ 3 * (z - 1) * (z + 1) / triangleDenom k‖ ^ 2 =
    k ^ 2 * (4 - k ^ 2) / (9 - 2 * k ^ 2)
  have hassoc : z ^ 3 * (z - 1) * (z + 1) = z ^ 3 * ((z - 1) * (z + 1)) := by ring
  rw [hassoc, norm_div, norm_mul, norm_pow, hz_norm, one_pow, one_mul, div_pow, hnum_norm,
    triangleDenom_normSq hk]

/-- Energy conservation `‖triangleA k‖^2 + ‖triangleB k‖^2 = 1` across `k ∈ [0, 2]`. -/
theorem triangle_energy_conservation {k : ℝ} (hk : k ∈ Set.Icc 0 2) :
    ‖triangleA k‖ ^ 2 + ‖triangleB k‖ ^ 2 = 1 := by
  have hden : (9 : ℝ) - 2 * k ^ 2 ≠ 0 := by nlinarith [hk.1, hk.2]
  rw [norm_sq_triangleA hk, norm_sq_triangleB hk, ← add_div]
  rw [show (3 - k ^ 2) ^ 2 + k ^ 2 * (4 - k ^ 2) = 9 - 2 * k ^ 2 by ring, div_self hden]

/-- The eigenspace of `triangleGraph.lapMatrix ℝ` for eigenvalue `3` has dimension `2`, with
explicit basis `![1, -1, 0]` and `![0, 1, -1]`. -/
theorem triangleGraph_lapMatrix_three_eigenspace_finrank :
    Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' (triangleGraph.lapMatrix ℝ)) 3) = 2 := by
  set L := Matrix.toLin' (triangleGraph.lapMatrix ℝ)
  set v₁ : Fin 3 → ℝ := ![1, -1, 0]
  set v₂ : Fin 3 → ℝ := ![0, 1, -1]
  have hv₁ : v₁ ∈ Module.End.eigenspace L 3 := by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;>
      · simp only [L, v₁, Matrix.toLin'_apply, lapMatrix_triangleGraph, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        norm_num
  have hv₂ : v₂ ∈ Module.End.eigenspace L 3 := by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;>
      · simp only [L, v₂, Matrix.toLin'_apply, lapMatrix_triangleGraph, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        norm_num
  set vec : Fin 2 → Module.End.eigenspace L 3 := ![⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩]
  have hlin_raw : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h2 := congrFun hg 2
    simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, v₁, v₂] at h0 h2
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    fin_cases i <;> [exact hg0; exact hg1]
  have hlin : LinearIndependent ℝ vec := by
    refine LinearIndependent.of_comp (Module.End.eigenspace L 3).subtype ?_
    convert hlin_raw using 1
    ext i
    fin_cases i <;> rfl
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vec) := by
    rintro ⟨x, hx⟩ _
    have hx_eq : L x = (3 : ℝ) • x := Module.End.mem_eigenspace_iff.mp hx
    have hx0 := congrFun hx_eq 0
    simp only [L, Matrix.toLin'_apply, lapMatrix_triangleGraph, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hx0
    have hsum : x 0 + x 1 + x 2 = 0 := by linarith
    have hdecomp : (⟨x, hx⟩ : Module.End.eigenspace L 3) = x 0 • vec 0 + (-x 2) • vec 1 := by
      ext j
      fin_cases j
      · simp [vec, v₁, v₂]
      · simp [vec, v₁, v₂]
        linarith
      · simp [vec, v₁, v₂]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hlin hspan)).trans (Fintype.card_fin 2)

/-- Total reflection at `k = √3`: `a(√3) = 0`, `b(√3) = e^{i α(√3)}`, `‖b(√3)‖ = 1`, `ψ₃ = 0`,
and `k^2 = 3` is the multiplicity-`2` eigenvalue of `triangleGraph.lapMatrix ℝ`. -/
theorem triangle_total_reflection_sqrt_three :
    triangleA (Real.sqrt 3) = 0 ∧
      triangleB (Real.sqrt 3) = Complex.exp (Complex.I * dispersionAlpha (Real.sqrt 3)) ∧
      ‖triangleB (Real.sqrt 3)‖ = 1 ∧
      trianglePsi (Real.sqrt 3) 2 = 0 ∧
      triangleGraph.lapMatrix ℝ *ᵥ ![(1 : ℝ), -1, 0] = (3 : ℝ) • ![1, -1, 0] ∧
      triangleGraph.lapMatrix ℝ *ᵥ ![(0 : ℝ), 1, -1] = (3 : ℝ) • ![0, 1, -1] ∧
      LinearIndependent ℝ ![ ![(1 : ℝ), -1, 0], ![0, 1, -1] ] ∧
      Module.finrank ℝ
          (Module.End.eigenspace (Matrix.toLin' (triangleGraph.lapMatrix ℝ)) 3) = 2 ∧
      triangleGraph.lapMatrix ℝ *ᵥ ![(1 : ℝ), 1, 1] = 0 := by
  have hk_mem : Real.sqrt 3 ∈ Set.Icc 0 2 :=
    ⟨Real.sqrt_nonneg 3, Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  set z := Complex.exp (Complex.I * dispersionAlpha (Real.sqrt 3))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (-Complex.I * dispersionAlpha (Real.sqrt 3)) = z⁻¹ := by
    dsimp only [z]
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hdisp : z + z⁻¹ = -1 := by
    have h := cexp_dispersionAlpha_add_neg hk_mem.1 hk_mem.2
    rw [hinv] at h
    have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [hsq] at h
    linear_combination h
  have hquad : z ^ 2 + z + 1 = 0 := by
    calc
      z ^ 2 + z + 1 = z ^ 2 + z + z * z⁻¹ := by rw [mul_inv_cancel₀ hz]
      _ = z * (z + z⁻¹ + 1) := by ring
      _ = 0 := by rw [hdisp]; ring
  have hcube : z ^ 3 = 1 := by
    linear_combination (z - 1) * hquad
  have ha : triangleA (Real.sqrt 3) = 0 := by
    rw [triangleA_apply]
    change z ^ 3 * (z ^ 2 + z + 1) / (2 * z + 1) = 0
    rw [hquad, mul_zero, zero_div]
  have hd : 2 * z + 1 ≠ 0 := by
    simpa [triangleDenom_apply, z] using triangleDenom_ne_zero hk_mem
  have hb : triangleB (Real.sqrt 3) = z := by
    rw [triangleB_apply]
    change z ^ 3 * (z - 1) * (z + 1) / (2 * z + 1) = z
    have hnum : (z - 1) * (z + 1) = z * (2 * z + 1) := by linear_combination -hquad
    rw [hcube, one_mul, hnum, mul_div_cancel_right₀ z hd]
  have hbnorm : ‖triangleB (Real.sqrt 3)‖ = 1 := by
    rw [hb]
    have hmul : Complex.I * (dispersionAlpha (Real.sqrt 3) : ℂ) =
        (dispersionAlpha (Real.sqrt 3) : ℂ) * Complex.I := mul_comm _ _
    dsimp only [z]
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  have hpsi2 : trianglePsi (Real.sqrt 3) 2 = 0 := by
    rw [trianglePsi_apply]
    simp only [Matrix.cons_val_two]
    change z ^ 2 * (z ^ 2 + z + 1) / (2 * z + 1) = 0
    rw [hquad, mul_zero, zero_div]
  have heig1 : triangleGraph.lapMatrix ℝ *ᵥ ![(1 : ℝ), -1, 0] = (3 : ℝ) • ![1, -1, 0] := by
    ext i
    fin_cases i <;>
      · simp only [lapMatrix_triangleGraph, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        norm_num
  have heig2 : triangleGraph.lapMatrix ℝ *ᵥ ![(0 : ℝ), 1, -1] = (3 : ℝ) • ![0, 1, -1] := by
    ext i
    fin_cases i <;>
      · simp only [lapMatrix_triangleGraph, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        norm_num
  have hlin : LinearIndependent ℝ ![ ![(1 : ℝ), -1, 0], ![0, 1, -1] ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h2 := congrFun hg 2
    simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h0 h2
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    fin_cases i <;> [exact hg0; exact hg1]
  have heig0 : triangleGraph.lapMatrix ℝ *ᵥ ![(1 : ℝ), 1, 1] = 0 := by
    ext i
    fin_cases i <;>
      · simp only [lapMatrix_triangleGraph, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Pi.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        norm_num
  exact ⟨ha, hb, hbnorm, hpsi2, heig1, heig2, hlin,
    triangleGraph_lapMatrix_three_eigenspace_finrank, heig0⟩

/-- Continuity of `k ↦ e^{i α(k)}` on `ℝ`. -/
private theorem continuous_triangleExp :
    Continuous (fun k : ℝ ↦ Complex.exp (Complex.I * dispersionAlpha k)) := by
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  rw [dispersionAlpha_def]
  exact continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const 2))

/-- Continuity of `triangleA` wherever `triangleDenom k ≠ 0`. -/
theorem continuousAt_triangleA {k : ℝ} (hk : triangleDenom k ≠ 0) : ContinuousAt triangleA k := by
  have hnum : Continuous (fun x : ℝ ↦
      Complex.exp (Complex.I * dispersionAlpha x) ^ 3 *
        (Complex.exp (Complex.I * dispersionAlpha x) ^ 2 +
          Complex.exp (Complex.I * dispersionAlpha x) + 1)) :=
    (continuous_triangleExp.pow 3).mul
      (((continuous_triangleExp.pow 2).add continuous_triangleExp).add continuous_const)
  have hden : Continuous triangleDenom :=
    (continuous_const.mul continuous_triangleExp).add continuous_const
  rw [triangleA_def]
  exact hnum.continuousAt.div hden.continuousAt hk

/-- Continuity of `triangleB` wherever `triangleDenom k ≠ 0`. -/
theorem continuousAt_triangleB {k : ℝ} (hk : triangleDenom k ≠ 0) : ContinuousAt triangleB k := by
  have hnum : Continuous (fun x : ℝ ↦
      Complex.exp (Complex.I * dispersionAlpha x) ^ 3 *
        (Complex.exp (Complex.I * dispersionAlpha x) - 1) *
        (Complex.exp (Complex.I * dispersionAlpha x) + 1)) :=
    ((continuous_triangleExp.pow 3).mul (continuous_triangleExp.sub continuous_const)).mul
      (continuous_triangleExp.add continuous_const)
  have hden : Continuous triangleDenom :=
    (continuous_const.mul continuous_triangleExp).add continuous_const
  rw [triangleB_def]
  exact hnum.continuousAt.div hden.continuousAt hk

/-- Shared helper converting a 1D split kernel characterization of a `5×5` block matrix into
singularity, zero determinant, `finrank = 1`, full kernel characterization, and affine solution
family given a particular solution. -/
private theorem endpoint_kernel_and_solutions_aux
    (M : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ) (r : Fin 3 ⊕ Fin 2 → ℂ)
    (ψ₀ : Fin 3 → ℂ)
    (hker_iff : ∀ (ψ : Fin 3 → ℂ) (a b : ℂ),
      M *ᵥ Sum.elim ψ ![a, b] = 0 ↔ ∃ τ : ℂ, ψ = τ • ψ₀ ∧ ![a, b] = τ • ![1, 1])
    (hp : M *ᵥ Sum.elim ψ₀ ![1, 0] = r) :
    ¬ IsUnit M ∧ M.det = 0 ∧
      Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 1 ∧
      (∀ v : Fin 3 ⊕ Fin 2 → ℂ, M *ᵥ v = 0 ↔ ∃ τ : ℂ, v = τ • Sum.elim ψ₀ ![1, 1]) ∧
      (∀ (ψ : Fin 3 → ℂ) (a b : ℂ),
        M *ᵥ Sum.elim ψ ![a, b] = r ↔
          ∃ τ : ℂ, ψ = ψ₀ + τ • ψ₀ ∧ ![a, b] = ![1, 0] + τ • ![1, 1]) := by
  have hv_iff : ∀ v : Fin 3 ⊕ Fin 2 → ℂ,
      M *ᵥ v = 0 ↔ ∃ τ : ℂ, v = τ • Sum.elim ψ₀ ![1, 1] := by
    intro v
    have hv : v = Sum.elim (fun i ↦ v (Sum.inl i)) ![v (Sum.inr 0), v (Sum.inr 1)] := by
      ext x
      rcases x with i | l
      · rfl
      · fin_cases l <;> rfl
    conv_lhs => rw [hv]
    rw [hker_iff]
    constructor
    · rintro ⟨τ, h1, h2⟩
      have h20 := congrFun h2 0
      have h21 := congrFun h2 1
      refine ⟨τ, ?_⟩
      ext x
      rcases x with i | l
      · exact congrFun h1 i
      · fin_cases l <;> [exact h20; exact h21]
    · rintro ⟨τ, hτ⟩
      have hτ0 := congrFun hτ (Sum.inr 0)
      have hτ1 := congrFun hτ (Sum.inr 1)
      refine ⟨τ, funext fun i ↦ congrFun hτ (Sum.inl i), ?_⟩
      ext l
      fin_cases l <;> [exact hτ0; exact hτ1]
  set v₀ : Fin 3 ⊕ Fin 2 → ℂ := Sum.elim ψ₀ ![1, 1]
  have hv₀_ker : v₀ ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hv_iff]
    exact ⟨1, (one_smul ℂ v₀).symm⟩
  have hv₀_ne : (⟨v₀, hv₀_ker⟩ : LinearMap.ker M.mulVecLin) ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg Subtype.val h) (Sum.inr 0)
    simp [v₀] at h0
  have hnot_unit : ¬ IsUnit M := by
    intro hunit
    have hmul0 : M *ᵥ v₀ = M *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      exact (hv_iff v₀).mpr ⟨1, (one_smul ℂ v₀).symm⟩
    have h0 : v₀ = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hunit hmul0
    exact hv₀_ne (Subtype.ext h0)
  have hdet : M.det = 0 := by
    by_contra hne
    exact hnot_unit ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
  have hfinrank : Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 1 := by
    refine finrank_eq_one ⟨v₀, hv₀_ker⟩ hv₀_ne fun ⟨w, hw⟩ ↦ ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hv_iff] at hw
    obtain ⟨τ, rfl⟩ := hw
    exact ⟨τ, rfl⟩
  have hsol_iff : ∀ (ψ : Fin 3 → ℂ) (a b : ℂ),
      M *ᵥ Sum.elim ψ ![a, b] = r ↔
        ∃ τ : ℂ, ψ = ψ₀ + τ • ψ₀ ∧ ![a, b] = ![1, 0] + τ • ![1, 1] := by
    intro ψ a b
    have hsub : M *ᵥ Sum.elim ψ ![a, b] = r ↔
        M *ᵥ Sum.elim (ψ - ψ₀) ![a - 1, b - 0] = 0 := by
      have hvec : Sum.elim ψ ![a, b] - Sum.elim ψ₀ ![1, 0] =
          Sum.elim (ψ - ψ₀) ![a - 1, b - 0] := by
        ext x
        rcases x with i | l
        · rfl
        · fin_cases l <;> rfl
      rw [← hp, ← sub_eq_zero, ← Matrix.mulVec_sub, hvec]
    rw [hsub, hker_iff]
    constructor
    · rintro ⟨τ, h1, h2⟩
      have h20 := congrFun h2 0
      have h21 := congrFun h2 1
      refine ⟨τ, eq_add_of_sub_eq' h1, ?_⟩
      ext l
      fin_cases l <;> [exact eq_add_of_sub_eq' h20; exact eq_add_of_sub_eq' h21]
    · rintro ⟨τ, h1, h2⟩
      have h20 := congrFun h2 0
      have h21 := congrFun h2 1
      refine ⟨τ, sub_eq_iff_eq_add'.mpr h1, ?_⟩
      ext l
      fin_cases l <;> [exact sub_eq_iff_eq_add'.mpr h20; exact sub_eq_iff_eq_add'.mpr h21]
  exact ⟨hnot_unit, hdet, hfinrank, hv_iff, hsol_iff⟩

/-- Exact characterization of the 1-dimensional kernel and solution family of `sysEX` at
`k = 0`. -/
theorem sysEX_kZero_kernel_and_solutions :
    ¬ IsUnit (sysEXMatrix 0) ∧
      (sysEXMatrix 0).det = 0 ∧
      Module.finrank ℂ (LinearMap.ker (sysEXMatrix 0).mulVecLin) = 1 ∧
      (∀ v : Fin 3 ⊕ Fin 2 → ℂ,
        sysEXMatrix 0 *ᵥ v = 0 ↔ ∃ τ : ℂ, v = τ • Sum.elim ![1, 1, 1] ![1, 1]) ∧
      (∀ (ψ : Fin 3 → ℂ) (a b : ℂ),
        sysEXMatrix 0 *ᵥ Sum.elim ψ ![a, b] = sysEXRhs 0 ↔
          ∃ τ : ℂ, ψ = ![1, 1, 1] + τ • ![1, 1, 1] ∧ ![a, b] = ![1, 0] + τ • ![1, 1]) := by
  refine endpoint_kernel_and_solutions_aux (sysEXMatrix 0) (sysEXRhs 0) ![1, 1, 1] ?_ ?_
  · intro ψ a b
    rw [sysEXMatrix_mulVec_eq_iff]
    simp only [Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub,
      dispersionAlpha_zero, mul_zero, Complex.exp_zero, one_mul, Pi.zero_apply]
    constructor
    · rintro ⟨r0, r1, r2, r3, r4⟩
      have ha : a = ψ 2 := (sub_eq_zero.mp r3).symm
      have hb : b = ψ 0 := (sub_eq_zero.mp r4).symm
      have h02 : ψ 0 = ψ 2 := by linear_combination -(r0 - r2) / 3 + (hb - ha) / 3
      have h10 : ψ 1 = ψ 0 := by linear_combination r0 - hb + h02
      refine ⟨ψ 0, ?_, ?_⟩
      · ext i
        fin_cases i <;> [simp; simp [h10]; simp [h02]]
      · ext l
        fin_cases l <;> [simp [ha, h02]; simp [hb]]
    · rintro ⟨τ, hψ, hab⟩
      have hψ0 : ψ 0 = τ := by simpa using congrFun hψ 0
      have hψ1 : ψ 1 = τ := by simpa using congrFun hψ 1
      have hψ2 : ψ 2 = τ := by simpa using congrFun hψ 2
      have ha : a = τ := by simpa using congrFun hab 0
      have hb : b = τ := by simpa using congrFun hab 1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hψ0, hψ1, hψ2, ha, hb] <;> ring
  · rw [sysEXMatrix_mulVec_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [dispersionAlpha_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          sysEXRhs_inl, sysEXRhs_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        norm_num

/-- Exact characterization of the 1-dimensional kernel and solution family of `sysEX` at
`k = 2`. -/
theorem sysEX_kTwo_kernel_and_solutions :
    ¬ IsUnit (sysEXMatrix 2) ∧
      (sysEXMatrix 2).det = 0 ∧
      Module.finrank ℂ (LinearMap.ker (sysEXMatrix 2).mulVecLin) = 1 ∧
      (∀ v : Fin 3 ⊕ Fin 2 → ℂ,
        sysEXMatrix 2 *ᵥ v = 0 ↔ ∃ τ : ℂ, v = τ • Sum.elim ![-1, 1, -1] ![1, 1]) ∧
      (∀ (ψ : Fin 3 → ℂ) (a b : ℂ),
        sysEXMatrix 2 *ᵥ Sum.elim ψ ![a, b] = sysEXRhs 2 ↔
          ∃ τ : ℂ, ψ = ![-1, 1, -1] + τ • ![-1, 1, -1] ∧ ![a, b] = ![1, 0] + τ • ![1, 1]) := by
  have hexp_neg : Complex.exp (-Complex.I * dispersionAlpha 2) = -1 := by
    rw [dispersionAlpha_two]
    have h : -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) := by ring
    rw [h, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hexp_pos : Complex.exp (Complex.I * dispersionAlpha 2) = -1 := by
    rw [dispersionAlpha_two, mul_comm Complex.I _, Complex.exp_pi_mul_I]
  refine endpoint_kernel_and_solutions_aux (sysEXMatrix 2) (sysEXRhs 2) ![-1, 1, -1] ?_ ?_
  · intro ψ a b
    rw [sysEXMatrix_mulVec_eq_iff, hexp_neg]
    simp only [Complex.ofReal_ofNat, Pi.zero_apply]
    constructor
    · rintro ⟨r0, r1, r2, r3, r4⟩
      have ha : a = -ψ 2 := by linear_combination r3
      have hb : b = -ψ 0 := by linear_combination r4
      have h02 : ψ 0 = ψ 2 := by linear_combination -(r0 - r2) + hb - ha
      have h12 : ψ 1 = -ψ 2 := by linear_combination r2 - ha - h02
      refine ⟨-ψ 2, ?_, ?_⟩
      · ext i
        fin_cases i <;> [simp [h02]; simp [h12]; simp]
      · ext l
        fin_cases l <;> [simp [ha]; simp [hb, h02]]
    · rintro ⟨τ, hψ, hab⟩
      have hψ0 : ψ 0 = -τ := by simpa using congrFun hψ 0
      have hψ1 : ψ 1 = τ := by simpa using congrFun hψ 1
      have hψ2 : ψ 2 = -τ := by simpa using congrFun hψ 2
      have ha : a = τ := by simpa using congrFun hab 0
      have hb : b = τ := by simpa using congrFun hab 1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hψ0, hψ1, hψ2, ha, hb] <;> ring
  · rw [sysEXMatrix_mulVec_eq_iff, hexp_neg]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [Complex.ofReal_ofNat, sysEXRhs_inl, sysEXRhs_inr, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hexp_pos]
        norm_num

/-- Transparency at `k = 0` and `k = 2`: `a = 1`, `b = 0`, one-sided limits from `(0, 2)`, and
singularity of `sysEX` with explicit 1D kernel and solution families at both endpoints. -/
theorem triangle_kZero_and_kTwo_transparency :
    triangleA 0 = 1 ∧
      triangleB 0 = 0 ∧
      triangleA 2 = 1 ∧
      triangleB 2 = 0 ∧
      Tendsto triangleA (𝓝[>] 0) (𝓝 1) ∧
      Tendsto triangleB (𝓝[>] 0) (𝓝 0) ∧
      Tendsto triangleA (𝓝[<] 2) (𝓝 1) ∧
      Tendsto triangleB (𝓝[<] 2) (𝓝 0) ∧
      (¬ IsUnit (sysEXMatrix 0) ∧ (sysEXMatrix 0).det = 0 ∧
        Module.finrank ℂ (LinearMap.ker (sysEXMatrix 0).mulVecLin) = 1 ∧
        (∀ v : Fin 3 ⊕ Fin 2 → ℂ,
          sysEXMatrix 0 *ᵥ v = 0 ↔ ∃ τ : ℂ, v = τ • Sum.elim ![1, 1, 1] ![1, 1]) ∧
        (∀ (ψ : Fin 3 → ℂ) (a b : ℂ),
          sysEXMatrix 0 *ᵥ Sum.elim ψ ![a, b] = sysEXRhs 0 ↔
            ∃ τ : ℂ,
              ψ = ![1, 1, 1] + τ • ![1, 1, 1] ∧ ![a, b] = ![1, 0] + τ • ![1, 1])) ∧
      (¬ IsUnit (sysEXMatrix 2) ∧ (sysEXMatrix 2).det = 0 ∧
        Module.finrank ℂ (LinearMap.ker (sysEXMatrix 2).mulVecLin) = 1 ∧
        (∀ v : Fin 3 ⊕ Fin 2 → ℂ,
          sysEXMatrix 2 *ᵥ v = 0 ↔ ∃ τ : ℂ, v = τ • Sum.elim ![-1, 1, -1] ![1, 1]) ∧
        (∀ (ψ : Fin 3 → ℂ) (a b : ℂ),
          sysEXMatrix 2 *ᵥ Sum.elim ψ ![a, b] = sysEXRhs 2 ↔
            ∃ τ : ℂ,
              ψ = ![-1, 1, -1] + τ • ![-1, 1, -1] ∧ ![a, b] = ![1, 0] + τ • ![1, 1])) := by
  have ha0 : triangleA 0 = 1 := by
    rw [triangleA_apply]
    simp only [dispersionAlpha_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    norm_num
  have hb0 : triangleB 0 = 0 := by
    rw [triangleB_apply]
    simp only [dispersionAlpha_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    norm_num
  have hexp2 : Complex.exp (Complex.I * dispersionAlpha 2) = -1 := by
    rw [dispersionAlpha_two, mul_comm Complex.I _, Complex.exp_pi_mul_I]
  have ha2 : triangleA 2 = 1 := by
    rw [triangleA_apply, hexp2]
    norm_num
  have hb2 : triangleB 2 = 0 := by
    rw [triangleB_apply, hexp2]
    norm_num
  have hden0 : triangleDenom 0 ≠ 0 := triangleDenom_ne_zero ⟨le_rfl, by norm_num⟩
  have hden2 : triangleDenom 2 ≠ 0 := triangleDenom_ne_zero ⟨by norm_num, le_rfl⟩
  have hlimA0 : Tendsto triangleA (𝓝[>] 0) (𝓝 1) := by
    rw [← ha0]
    exact (continuousAt_triangleA hden0).tendsto.mono_left nhdsWithin_le_nhds
  have hlimB0 : Tendsto triangleB (𝓝[>] 0) (𝓝 0) := by
    rw [← hb0]
    exact (continuousAt_triangleB hden0).tendsto.mono_left nhdsWithin_le_nhds
  have hlimA2 : Tendsto triangleA (𝓝[<] 2) (𝓝 1) := by
    rw [← ha2]
    exact (continuousAt_triangleA hden2).tendsto.mono_left nhdsWithin_le_nhds
  have hlimB2 : Tendsto triangleB (𝓝[<] 2) (𝓝 0) := by
    rw [← hb2]
    exact (continuousAt_triangleB hden2).tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨ha0, hb0, ha2, hb2, hlimA0, hlimB0, hlimA2, hlimB2,
    sysEX_kZero_kernel_and_solutions, sysEX_kTwo_kernel_and_solutions⟩

end Papers.arxiv_2508_20781
