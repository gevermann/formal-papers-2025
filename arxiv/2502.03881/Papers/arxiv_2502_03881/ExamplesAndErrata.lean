module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Büttner, Rüdiger Kempf, Holger
   Wendland, "Numerical Aspects of the Tensor Product Multilevel Method for High-Dimensional,
   Kernel-Based Reconstruction on Sparse Grids", arXiv:2502.03881,
   https://arxiv.org/abs/2502.03881, DOI: https://doi.org/10.1007/s10915-025-03144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2502_03881.BlockRepresentation
public import Papers.arxiv_2502_03881.NodalRepresentation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wendland Kernel Instantiations, Joint Non-Vacuity, and Errata Verification

This module provides:
1. **Compactly supported Wendland radial basis functions** from Section 4 (`main.tex:617`, `620`,
   `732-733`): `\phi_{1,1}(r) = (1 - r)_+^3 (3r + 1)`,
   `\phi_{1,2}(r) = (1 - r)_+^5 (8r^2 + 5r + 1)`, and `\phi_{3,1}(r) = (1 - r)_+^4 (4r + 1)`
   (linked to `Wendland.wendlandPhi31` from `PaperLib.NumericalAnalysis.Approximation.Kernel`).
2. **Concrete non-degenerate two-dimensional anisotropic instantiation** (`d = 2`,
   `\boldsymbol{\omega} = (1, 2)`, `\ell = 2`) on nested site hierarchies in
   `EuclideanSpace ℝ (Fin 1)`, verifying that every hypothesis of both main representation
   theorems (`tpmlApprox_eq_finalRepresentation_maxLevel` and `tpmlApprox_eq_nodal_maxLevel`) holds
   simultaneously and yields a nontrivial interpolant.
3. **Compiling counterexamples for `README.md#formalization-notes`**, documenting four discrepancies
   in the compiled
   LaTeX source (`main.tex`, `arXiv:2502.03881`).

## Main declarations

* `Papers.arxiv_2502_03881.wendlandPhi11`, `Papers.arxiv_2502_03881.wendlandPhi12`,
  `Papers.arxiv_2502_03881.wendlandPhi31Unnorm`: Wendland kernels used in Section 4.
* `Papers.arxiv_2502_03881.tpml_twoDim_anisotropic_wendland_witness`: joint satisfiability of all
  hypotheses of `tpmlApprox_eq_finalRepresentation_maxLevel` and `tpmlApprox_eq_nodal_maxLevel` on
  a non-degenerate `2`-dimensional anisotropic sparse grid with nested sites and Wendland kernels.
* `Papers.arxiv_2502_03881.erratum_pathCoeff_index_mismatch`,
  `Papers.arxiv_2502_03881.erratum_nodalTPML_sign_factor`,
  `Papers.arxiv_2502_03881.erratum_nodal_penalized_least_squares`,
  `Papers.arxiv_2502_03881.erratum_alpha_matrix_row_col_transpose`: compiling counterexamples
  for the four items in `README.md#formalization-notes`.

## Source correspondence

* `main.tex` (lines 175--177, 277, 480, 491, 544--564, 617--620,
  732--733).

## Formalization Notes

* See `README.md#formalization-notes` for detailed statements and context of the four
  verified counterexamples below.
-/

@[expose] public section

namespace Papers.arxiv_2502_03881

open PaperLib
open scoped Matrix

/-! ### 1. Compactly Supported Wendland Radial Basis Functions (Section 4) -/

/-- Wendland's `C^2` compactly supported radial basis function
`\phi_{1,1}(r) = (1 - r)_+^3 (3r + 1)` (`main.tex:620`, `732`). -/
def wendlandPhi11 (r : ℝ) : ℝ :=
  max (1 - r) 0 ^ 3 * (3 * r + 1)

/-- Definitional unfolding of `wendlandPhi11`. -/
theorem wendlandPhi11_def (r : ℝ) :
    wendlandPhi11 r = max (1 - r) 0 ^ 3 * (3 * r + 1) := rfl

/-- Value of `wendlandPhi11` at `r = 0`. -/
@[simp, grind =]
theorem wendlandPhi11_zero : wendlandPhi11 0 = 1 := by
  simp [wendlandPhi11_def]

/-- Compact support of `wendlandPhi11`: vanishes for `1 ≤ r`. -/
theorem wendlandPhi11_of_one_le {r : ℝ} (hr : 1 ≤ r) : wendlandPhi11 r = 0 := by
  have hmax : max (1 - r) 0 = 0 := max_eq_right (by linarith)
  simp [wendlandPhi11_def, hmax]

/-- Wendland's `C^4` compactly supported radial basis function
`\phi_{1,2}(r) = (1 - r)_+^5 (8r^2 + 5r + 1)` (`main.tex:733`). -/
def wendlandPhi12 (r : ℝ) : ℝ :=
  max (1 - r) 0 ^ 5 * (8 * r ^ 2 + 5 * r + 1)

/-- Definitional unfolding of `wendlandPhi12`. -/
theorem wendlandPhi12_def (r : ℝ) :
    wendlandPhi12 r = max (1 - r) 0 ^ 5 * (8 * r ^ 2 + 5 * r + 1) := rfl

/-- Value of `wendlandPhi12` at `r = 0`. -/
@[simp, grind =]
theorem wendlandPhi12_zero : wendlandPhi12 0 = 1 := by
  simp [wendlandPhi12_def]

/-- Compact support of `wendlandPhi12`: vanishes for `1 ≤ r`. -/
theorem wendlandPhi12_of_one_le {r : ℝ} (hr : 1 ≤ r) : wendlandPhi12 r = 0 := by
  have hmax : max (1 - r) 0 = 0 := max_eq_right (by linarith)
  simp [wendlandPhi12_def, hmax]

/-- Unnormalized Wendland radial basis function `\phi_{3,1}(r) = (1 - r)_+^4 (4r + 1)`
(`main.tex:617`), equal to `20 * Wendland.wendlandPhi31 r`. -/
def wendlandPhi31Unnorm (r : ℝ) : ℝ :=
  max (1 - r) 0 ^ 4 * (4 * r + 1)

/-- Relation between `wendlandPhi31Unnorm` and `Wendland.wendlandPhi31`. -/
theorem wendlandPhi31Unnorm_eq_twenty_mul (r : ℝ) :
    wendlandPhi31Unnorm r = 20 * Wendland.wendlandPhi31 r := by
  rw [wendlandPhi31Unnorm, Wendland.wendlandPhi31_eq]
  ring

/-! ### 2. Concrete Non-Degenerate 2D Anisotropic Wendland TPML Witness -/

/-- Embedding `t ↦ (t)` into `EuclideanSpace ℝ (Fin 1)` for concrete 1D coordinate examples. -/
noncomputable def pt1D (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private theorem dist_pt1D (s t : ℝ) : dist (pt1D s) (pt1D t) = |s - t| := by
  simp only [pt1D, EuclideanSpace.dist_eq, Real.dist_eq, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  exact Real.sqrt_sq (abs_nonneg (s - t))

private theorem pt1D_injective : Function.Injective pt1D := by
  intro s t hst
  have h0 : dist (pt1D s) (pt1D t) = 0 := by rw [hst, dist_self]
  rw [dist_pt1D, abs_eq_zero, sub_eq_zero] at h0
  exact h0

/-- Anisotropic weight vector `\boldsymbol{\omega} = (1, 2)` for the 2D witness. -/
def witnessOmega : Fin 2 → ℝ
  | 0 => 1
  | 1 => 2

/-- Level-wise site counts for the 2D anisotropic witness. -/
def witnessN : Fin 2 → ℕ → ℕ
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, _ => 3
  | 1, 1 => 1
  | 1, _ => 2

/-- Nested level-wise sites in `EuclideanSpace ℝ (Fin 1)` for the 2D anisotropic witness. -/
noncomputable def witnessSites :
    ∀ (j : Fin 2) (i : ℕ), Fin (witnessN j i) → EuclideanSpace ℝ (Fin 1)
  | 0, 1 => fun _ ↦ pt1D 0
  | 0, 2 => fun k ↦ if k.1 = 0 then pt1D 0 else pt1D 1
  | 0, _ => fun k ↦ if k.1 = 0 then pt1D 0 else if k.1 = 1 then pt1D 1 else pt1D (1 / 2)
  | 1, 1 => fun _ ↦ pt1D 0
  | 1, _ => fun k ↦ if k.1 = 0 then pt1D 0 else pt1D 1

/-- Level-scaled compactly supported Wendland kernels `\phi_{1,1}` and `\phi_{1,2}` for the 2D
anisotropic witness. -/
noncomputable def witnessKernel (j : Fin 2) (i : ℕ)
    (u v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if j = 0 then wendlandPhi11 ((2 : ℝ) ^ (i - 1) * dist u v)
  else wendlandPhi12 ((2 : ℝ) ^ (i - 1) * dist u v)

private theorem witnessOmega_pos (j : Fin 2) : 0 < witnessOmega j := by
  fin_cases j <;> simp [witnessOmega]

private theorem witnessMinWeight_eq :
    SparseGrid.anisotropicMinWeight witnessOmega = 1 := by
  apply le_antisymm
  · exact (SparseGrid.anisotropicMinWeight_le witnessOmega 0).trans (by simp [witnessOmega])
  · rw [SparseGrid.le_anisotropicMinWeight_iff]
    intro j; fin_cases j <;> simp [witnessOmega]

private theorem witnessMaxLevel_zero :
    SparseGrid.anisotropicMaxLevel witnessOmega 2 0 = 3 := by
  rw [SparseGrid.anisotropicMaxLevel_def, witnessMinWeight_eq]
  have hfl : ⌊(2 : ℝ) * 1 / witnessOmega 0⌋₊ = 2 := by
    have heq : (2 : ℝ) * 1 / witnessOmega 0 = (2 : ℕ) := by simp [witnessOmega]
    rw [heq, Nat.floor_natCast]
  rw [hfl]

private theorem witnessMaxLevel_one :
    SparseGrid.anisotropicMaxLevel witnessOmega 2 1 = 2 := by
  rw [SparseGrid.anisotropicMaxLevel_def, witnessMinWeight_eq]
  have hfl : ⌊(2 : ℝ) * 1 / witnessOmega 1⌋₊ = 1 := by
    have heq : (2 : ℝ) * 1 / witnessOmega 1 = (1 : ℕ) := by simp [witnessOmega]
    rw [heq, Nat.floor_natCast]
  rw [hfl]

private theorem witnessKernel_symm (j : Fin 2) (i : ℕ) (u v : EuclideanSpace ℝ (Fin 1)) :
    witnessKernel j i u v = witnessKernel j i v u := by
  simp [witnessKernel, dist_comm]

private theorem witnessGram_isUnit (j : Fin 2)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (SparseGrid.anisotropicMaxLevel witnessOmega 2 j)) :
    IsUnit (KernelMultilevel.gramMatrix (witnessKernel j i) (witnessSites j i)) := by
  have hdiag : ∀ k : Fin (witnessN j i),
      witnessKernel j i (witnessSites j i k) (witnessSites j i k) = 1 := by
    intro k
    fin_cases j <;> simp [witnessKernel, dist_self]
  have hoff : ∀ k m : Fin (witnessN j i), k ≠ m →
      witnessKernel j i (witnessSites j i k) (witnessSites j i m) = 0 := by
    intro k m hkm
    fin_cases j
    · dsimp only [Fin.zero_eta, Fin.isValue] at hi k m hkm ⊢
      rw [witnessMaxLevel_zero, Finset.mem_Icc] at hi
      obtain ⟨hi1, hi3⟩ := hi
      interval_cases i
      · fin_cases k; fin_cases m; exact absurd rfl hkm
      · fin_cases k <;> fin_cases m <;> simp at hkm
        · simp only [witnessKernel, witnessSites, one_ne_zero, ↓reduceIte]
          rw [dist_pt1D]; apply wendlandPhi11_of_one_le; norm_num
        · simp only [witnessKernel, witnessSites, one_ne_zero, ↓reduceIte]
          rw [dist_pt1D]; apply wendlandPhi11_of_one_le; norm_num
      · fin_cases k <;> fin_cases m <;> simp at hkm
        all_goals
          simp only [witnessKernel, witnessSites, Nat.add_one_ne_zero,
            (by decide : ¬(2 : ℕ) = 1), ↓reduceIte]
          rw [dist_pt1D]; apply wendlandPhi11_of_one_le; norm_num
    · dsimp only [Fin.mk_one, Fin.isValue] at hi k m hkm ⊢
      rw [witnessMaxLevel_one, Finset.mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i
      · fin_cases k; fin_cases m; exact absurd rfl hkm
      · fin_cases k <;> fin_cases m <;> simp at hkm
        · simp only [witnessKernel, witnessSites, dist_pt1D, one_ne_zero, ↓reduceIte]
          apply wendlandPhi12_of_one_le; norm_num
        · simp only [witnessKernel, witnessSites, dist_pt1D, one_ne_zero, ↓reduceIte]
          apply wendlandPhi12_of_one_le; norm_num
  have hmat : KernelMultilevel.gramMatrix (witnessKernel j i) (witnessSites j i) = 1 := by
    ext k m
    rw [KernelMultilevel.gramMatrix_apply]
    by_cases hkm : k = m
    · subst hkm; simp [hdiag]
    · simp [hoff k m hkm, hkm]
  rw [hmat]
  exact isUnit_one

private theorem witness_nested (j : Fin 2) :
    IsNestedSiteFamily (witnessN j) (witnessSites j)
      (SparseGrid.anisotropicMaxLevel witnessOmega 2 j) := by
  fin_cases j
  · dsimp only [Fin.zero_eta, Fin.isValue]
    rw [witnessMaxLevel_zero]
    refine ⟨fun i hi ↦ ?_, fun i hi1 hi3 ↦ ?_⟩
    · rw [Finset.mem_Icc] at hi
      obtain ⟨hi1, hi3⟩ := hi
      interval_cases i
      · intro a b _; fin_cases a; fin_cases b; rfl
      · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | {
          simp only [witnessSites] at hab
          have := pt1D_injective hab; norm_num at this }
      · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | {
          simp only [witnessSites] at hab
          have := pt1D_injective hab; norm_num at this }
    · interval_cases i
      · intro z hz
        simp only [levelSiteFinset_def, witnessN, witnessSites, Finset.mem_image] at hz ⊢
        rcases hz with ⟨a, _, rfl⟩; fin_cases a
        exact ⟨0, Finset.mem_univ _, rfl⟩
      · intro z hz
        simp only [levelSiteFinset_def, witnessN, witnessSites, Finset.mem_image] at hz ⊢
        rcases hz with ⟨a, _, rfl⟩; fin_cases a
        · exact ⟨0, Finset.mem_univ _, rfl⟩
        · exact ⟨1, Finset.mem_univ _, rfl⟩
  · dsimp only [Fin.mk_one, Fin.isValue]
    rw [witnessMaxLevel_one]
    refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · rw [Finset.mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i
      · intro a b _; fin_cases a; fin_cases b; rfl
      · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | {
          simp only [witnessSites] at hab
          have := pt1D_injective hab; norm_num at this }
    · interval_cases i
      intro z hz
      simp only [levelSiteFinset_def, witnessN, witnessSites, Finset.mem_image] at hz ⊢
      rcases hz with ⟨a, _, rfl⟩; fin_cases a
      exact ⟨0, Finset.mem_univ _, rfl⟩

/-- **Joint intended-domain non-vacuity**: on a non-degenerate `2`-dimensional anisotropic
sparse grid (`\boldsymbol{\omega} = (1, 2)`, `\ell = 2`, `\lambda_{1,\max} = 3`,
`\lambda_{2,\max} = 2`) with nested point hierarchies in `EuclideanSpace ℝ (Fin 1)` and
compactly supported Wendland kernels `\phi_{1,1}` and `\phi_{1,2}`, every hypothesis of both
main representation theorems (`tpmlApprox_eq_finalRepresentation_maxLevel` and
`tpmlApprox_eq_nodal_maxLevel`) holds simultaneously and both representations agree with
`tpmlApprox`. -/
theorem tpml_twoDim_anisotropic_wendland_witness :
    let d := 2
    let ω := witnessOmega
    let ℓ : ℝ := 2
    let N := witnessN
    let x := witnessSites
    let Φ := witnessKernel
    let α : ∀ j i, Fin (N j i) → Fin (N j i) → ℝ :=
      fun j i k ↦ levelCoeffVec (Φ j) (N j) (x j) (fun _ ↦ 0) true i k
    let χ : ∀ j i, Fin (N j i) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun j i k z ↦ levelLagrangeFn (Φ j) (N j) (x j) (fun _ ↦ 0) true i k z
    (∀ j, 0 < ω j) ∧ (0 ≤ ℓ) ∧
    (∀ j, IsNestedSiteFamily (N j) (x j) (SparseGrid.anisotropicMaxLevel ω ℓ j)) ∧
    (∀ j, ∀ i ∈ Finset.Icc 1 (SparseGrid.anisotropicMaxLevel ω ℓ j),
      ∀ k m : Fin (N j i), χ j i k (x j i m) = if k = m then 1 else 0) ∧
    (∀ (f : (Fin d → EuclideanSpace ℝ (Fin 1)) → ℝ)
      (z : Fin d → EuclideanSpace ℝ (Fin 1)),
      tpmlApprox N x χ ω ℓ f z =
        ∑ lam ∈ SparseGrid.anisotropicSurface ω ℓ,
          ∑ β : Fin d → Fin 2,
            if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
              ((-1 : ℝ) ^ ((∑ j : Fin d, (β j : ℕ)) + d)) *
                ∑ u₁ : ∀ j : Fin d, Finset.Icc 1 (lam j),
                  ∑ k₁ : ∀ j : Fin d, Fin (N j (u₁ j).1),
                    f (fun j ↦ x j (u₁ j).1 (k₁ j)) *
                      ∏ j : Fin d,
                        ∑ m ∈ Finset.Icc (u₁ j).1 (lam j),
                          xiBlock (Φ j) (N j) (x j) (α j)
                            (SparseGrid.anisotropicMaxLevel ω ℓ j) (u₁ j).1 m (z j) (k₁ j)
            else 0) ∧
    (∀ (f : (Fin d → EuclideanSpace ℝ (Fin 1)) → ℝ)
      (z : Fin d → EuclideanSpace ℝ (Fin 1)),
      tpmlApprox N x χ ω ℓ f z =
        ∑ y ∈ (SparseGrid.anisotropicSparseGrid
            (fun j i ↦ levelSiteFinset (N j) (x j) i) ω ℓ).attach,
          f y.1 *
            ∑ lam ∈ (SparseGrid.anisotropicSurface ω ℓ).filter
                (fun lam ↦ ∀ j, firstLevel (N j) (x j)
                  (SparseGrid.anisotropicMaxLevel ω ℓ j) (y.1 j) ≤ lam j),
              ∑ β : Fin d → Fin 2,
                if (fun j ↦ lam j + (β j : ℕ)) ∈ SparseGrid.anisotropicOneIdxSet ω ℓ then
                  ((-1 : ℝ) ^ (∑ j : Fin d, (β j : ℕ))) *
                    ∏ j : Fin d,
                      (if hyj : y.1 j ∈ levelSiteFinset (N j) (x j) (lam j) then
                        localizedMultilevelOp (N j) (x j) (χ j)
                          (firstLevel (N j) (x j) (lam j) (y.1 j)) (lam j)
                          (χ j (lam j) (sitePos (N j) (x j) (lam j) (y.1 j) hyj)) (z j)
                      else 0)
                else 0) := by
  intro d ω ℓ N x Φ α χ
  have hcard : ∀ j, ∀ i ∈ Finset.Icc 1 (SparseGrid.anisotropicMaxLevel ω ℓ j),
      ∀ k m : Fin (N j i), χ j i k (x j i m) = if k = m then 1 else 0 :=
    fun j i hi k m ↦
      levelLagrangeFn_interp_apply_node (Φ j) (N j) (x j) (fun _ ↦ 0) i
        (witnessKernel_symm j i) (witnessGram_isUnit j hi) k m
  exact ⟨witnessOmega_pos, (by norm_num : (0 : ℝ) ≤ ℓ), witness_nested, hcard,
    fun f z ↦ tpmlApprox_eq_finalRepresentation_maxLevel Φ N x χ α
      (fun _ _ _ _ ↦ rfl) witnessOmega_pos (by norm_num) f z,
    fun f z ↦ tpmlApprox_eq_nodal_maxLevel N x χ ω ℓ witness_nested hcard f z⟩

/-! ### 3. Compiling Counterexamples for `README.md#formalization-notes` -/

/-- **Erratum 1 (`main.tex:277`)**:
With disjoint site sets `X_1 = \{0\}` and `X_2 = \{1\}` in `\mathbb{R}`, Kronecker-delta kernel
`\Phi_i(u, v) = \mathbf{1}_{u = v}`, and ordered subset `\mathfrak{u} = \{1, 2\}`, the true
path coefficient `tpmlPathCoeff` evaluates `\chi_{1,1}(x_{2,1}) = 0`, whereas the printed formula
`tpmlPathCoeffLiteral` (with `m - 1`) evaluates `\chi_{1,1}(x_{1,1}) = 1 \neq 0`. -/
theorem erratum_pathCoeff_index_mismatch :
    let N : ℕ → ℕ := fun _ ↦ 1
    let x : ∀ i, Fin (N i) → ℝ := fun i _ ↦ (i : ℝ)
    let χ : ∀ i, Fin (N i) → ℝ → ℝ := fun i _ z ↦ if z = (i : ℝ) then 1 else 0
    let u : Finset ℕ := {1, 2}
    let k : (r : Fin u.card) → Fin (N (u.orderEmbOfFin rfl r)) := fun _ ↦ 0
    tpmlPathCoeff x χ u k = 0 ∧ tpmlPathCoeffLiteral x χ u k = 1 ∧
      tpmlPathCoeff x χ u k ≠ tpmlPathCoeffLiteral x χ u k := by
  intro N x χ u k
  have hcard : u.card = 2 := by simp [u]
  have hu0 : u.orderEmbOfFin rfl ⟨0, by omega⟩ = 1 := by
    have hmem := Finset.orderEmbOfFin_mem u rfl ⟨0, by omega⟩
    have hmem2 := Finset.orderEmbOfFin_mem u rfl ⟨1, by omega⟩
    have hlt : u.orderEmbOfFin rfl ⟨0, by omega⟩ < u.orderEmbOfFin rfl ⟨1, by omega⟩ :=
      (u.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr zero_lt_one)
    set a0 := u.orderEmbOfFin rfl ⟨0, by omega⟩
    set a1 := u.orderEmbOfFin rfl ⟨1, by omega⟩
    dsimp only [u] at hmem hmem2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hmem2
    omega
  have hu1 : u.orderEmbOfFin rfl ⟨1, by omega⟩ = 2 := by
    have hmem := Finset.orderEmbOfFin_mem u rfl ⟨0, by omega⟩
    have hmem2 := Finset.orderEmbOfFin_mem u rfl ⟨1, by omega⟩
    have hlt : u.orderEmbOfFin rfl ⟨0, by omega⟩ < u.orderEmbOfFin rfl ⟨1, by omega⟩ :=
      (u.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr zero_lt_one)
    set a0 := u.orderEmbOfFin rfl ⟨0, by omega⟩
    set a1 := u.orderEmbOfFin rfl ⟨1, by omega⟩
    dsimp only [u] at hmem hmem2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hmem2
    omega
  have htrue : tpmlPathCoeff x χ u k = 0 := by
    rw [tpmlPathCoeff_def, KernelMultilevel.pathCoeff_def]
    refine Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_univ _) ?_
    simp [x, χ, hu0, hu1]
  have hlit : tpmlPathCoeffLiteral x χ u k = 1 := by
    rw [tpmlPathCoeffLiteral_def]
    refine Finset.prod_eq_one fun m _ ↦ ?_
    have hm0 : m.1 = 0 := by have := m.2; omega
    simp [x, χ, hu0, hm0]
  exact ⟨htrue, hlit, by rw [htrue, hlit]; norm_num⟩

/-- **Erratum 2 (`main.tex:561`)**:
In odd dimension `d = 1` with `X^{(1)}_1 = \{0\}`, `\Phi_1(u, v) = \mathbf{1}_{u = v}`,
`\boldsymbol{\omega} = (1)`, `\ell = 0`, and `f(0) = 1`, the true TPML approximation `tpmlApprox`
equals `1`, whereas the printed nodal right-hand side `tpmlNodalLiteral` (with sign exponent
`\|\boldsymbol{\beta}\|_1 + d`) equals `-1 \neq 1`. -/
theorem erratum_nodalTPML_sign_factor :
    let d := 1
    let N : Fin d → ℕ → ℕ := fun _ _ ↦ 1
    let x : ∀ j i, Fin (N j i) → ℝ := fun _ _ _ ↦ 0
    let χ : ∀ j i, Fin (N j i) → ℝ → ℝ := fun _ _ _ z ↦ if z = 0 then 1 else 0
    let ω : Fin d → ℝ := fun _ ↦ 1
    let ℓ : ℝ := 0
    let L_max : Fin d → ℕ := fun j ↦ SparseGrid.anisotropicMaxLevel ω ℓ j
    let f : (Fin d → ℝ) → ℝ := fun _ ↦ 1
    let z : Fin d → ℝ := fun _ ↦ 0
    tpmlApprox N x χ ω ℓ f z = 1 ∧ tpmlNodalLiteral N x χ ω ℓ L_max f z = -1 ∧
      tpmlApprox N x χ ω ℓ f z ≠ tpmlNodalLiteral N x χ ω ℓ L_max f z := by
  intro d N x χ ω ℓ L_max f z
  have hmax : ∀ j, SparseGrid.anisotropicMaxLevel ω ℓ j = 1 := by
    intro j
    have hmin : SparseGrid.anisotropicMinWeight ω = 1 := by
      apply le_antisymm
      · exact (SparseGrid.anisotropicMinWeight_le ω 0).trans (by simp [ω])
      · rw [SparseGrid.le_anisotropicMinWeight_iff]; intro i; simp [ω]
    rw [SparseGrid.anisotropicMaxLevel_def, hmin]
    have hfl : ⌊(0 : ℝ) * 1 / ω j⌋₊ = 0 := by
      have heq : (0 : ℝ) * 1 / ω j = (0 : ℕ) := by simp
      rw [heq, Nat.floor_natCast]
    rw [hfl]
  have hnest : ∀ j, IsNestedSiteFamily (N j) (x j) (L_max j) := by
    intro j
    rw [show L_max j = 1 from hmax j]
    exact ⟨fun i hi a b _ ↦ by fin_cases a; fin_cases b; rfl,
      fun i hi1 hi2 ↦ by omega⟩
  have hcard : ∀ j, ∀ i ∈ Finset.Icc 1 (L_max j),
      ∀ k m : Fin (N j i), χ j i k (x j i m) = if k = m then 1 else 0 := by
    intro j _ _ k m; fin_cases k; fin_cases m; simp [x, χ]
  have htrue : tpmlApprox N x χ ω ℓ f z = 1 := by
    have hset : SparseGrid.anisotropicOneIdxSet ω ℓ = {fun _ ↦ 1} := by
      rw [SparseGrid.anisotropicOneIdxSet_ones_eq_smolyakOneIdxSet 1 le_rfl]
      have hfl : ⌊(0 : ℝ)⌋₊ = 0 := Nat.floor_zero
      rw [hfl, SparseGrid.smolyakOneIdxSet_zero_right]
    have hsurf : SparseGrid.anisotropicSurface ω ℓ = {fun _ ↦ 1} := by
      apply Finset.Subset.antisymm (SparseGrid.anisotropicSurface_subset ω ℓ |>.trans hset.le)
      rw [Finset.singleton_subset_iff, SparseGrid.mem_anisotropicSurface_iff (fun _ ↦ zero_lt_one)
        le_rfl, hset]
      refine ⟨Finset.mem_singleton.mpr rfl, ?_⟩
      rw [Finset.mem_singleton]
      intro heq
      have h0 := congrFun heq 0
      simp at h0
    rw [tpmlApprox_def, hsurf, Finset.sum_singleton, hset]
    simp only [Finset.mem_singleton]
    have hβ : (∑ β : Fin 1 → Fin 2,
        if (fun j : Fin 1 ↦ 1 + (β j : ℕ)) = (fun _ ↦ 1) then
          ∑ u : ∀ j : Fin 1, orderedSubsets 1,
            tpmlSign β (fun j ↦ (u j).1) *
              ∑ k : ∀ j : Fin 1, (r : Fin (u j).1.card) →
                Fin (N j ((u j).1.orderEmbOfFin rfl r)),
                f (fun j ↦
                  have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
                  x j ((u j).1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) (k j ⟨0, hu.card_pos⟩)) *
                (∏ j : Fin 1, tpmlPathCoeff (x j) (χ j) (u j).1 (k j)) *
                (∏ j : Fin 1,
                  have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
                  have hlast : (u j).1.card - 1 < (u j).1.card :=
                    Nat.sub_lt hu.card_pos zero_lt_one
                  χ j ((u j).1.orderEmbOfFin rfl ⟨(u j).1.card - 1, hlast⟩)
                    (k j ⟨(u j).1.card - 1, hlast⟩) (z j))
        else 0) =
      ∑ u : ∀ j : Fin 1, orderedSubsets 1,
        tpmlSign (fun _ ↦ 0) (fun j ↦ (u j).1) *
          ∑ k : ∀ j : Fin 1, (r : Fin (u j).1.card) →
            Fin (N j ((u j).1.orderEmbOfFin rfl r)),
            f (fun j ↦
              have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
              x j ((u j).1.orderEmbOfFin rfl ⟨0, hu.card_pos⟩) (k j ⟨0, hu.card_pos⟩)) *
            (∏ j : Fin 1, tpmlPathCoeff (x j) (χ j) (u j).1 (k j)) *
            (∏ j : Fin 1,
              have hu : (u j).1.Nonempty := (Finset.mem_filter.mp (u j).2).2
              have hlast : (u j).1.card - 1 < (u j).1.card :=
                Nat.sub_lt hu.card_pos zero_lt_one
              χ j ((u j).1.orderEmbOfFin rfl ⟨(u j).1.card - 1, hlast⟩)
                (k j ⟨(u j).1.card - 1, hlast⟩) (z j)) := by
      rw [Finset.sum_eq_single (fun _ ↦ (0 : Fin 2))]
      · simp
      · intro β _ hne
        rw [ite_eq_right_iff]
        intro heq
        exfalso; apply hne; funext j; fin_cases j
        have h0 : 1 + (β 0 : ℕ) = 1 := congrFun heq 0
        apply Fin.ext
        exact Nat.add_left_cancel (h0.trans (add_zero 1).symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hβ]
    have hos : orderedSubsets 1 = {{1}} := by
      ext s; simp only [mem_orderedSubsets, Finset.Icc_self, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hne⟩
        obtain ⟨a, ha⟩ := hne
        have ha1 := Finset.mem_singleton.mp (hs ha)
        subst ha1
        exact Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr ha)
      · rintro rfl; exact ⟨Finset.Subset.rfl, Finset.singleton_nonempty 1⟩
    let u₀ : ∀ j : Fin 1, orderedSubsets 1 :=
      fun _ ↦ ⟨{1}, by rw [hos]; exact Finset.mem_singleton.mpr rfl⟩
    rw [Finset.sum_eq_single u₀]
    · have hsign : tpmlSign (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun j ↦ (u₀ j).1) = 1 := by
        simp [tpmlSign_def, u₀]
      rw [hsign, one_mul]
      have hk_uniq : Unique (∀ j : Fin 1, (r : Fin (u₀ j).1.card) →
          Fin (N j ((u₀ j).1.orderEmbOfFin rfl r))) :=
        { default := fun _ _ ↦ 0
          uniq := fun k ↦ funext fun j ↦ funext fun r ↦ by
            fin_cases j; fin_cases r; exact Subsingleton.elim _ _ }
      rw [Fintype.sum_unique]
      simp [u₀, f, x, χ, z, tpmlPathCoeff_def, KernelMultilevel.pathCoeff_def]
    · intro u _ hne
      exfalso; apply hne; funext j; fin_cases j
      apply Subtype.ext
      have hmem : (u 0).1 ∈ orderedSubsets 1 := (u 0).2
      simp only [hos, Finset.mem_singleton] at hmem
      exact hmem
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlit : tpmlNodalLiteral N x χ ω ℓ L_max f z = -1 := by
    rw [tpmlNodalLiteral_eq_neg_one_pow_mul N x χ ω ℓ (fun _ ↦ le_rfl) hnest hcard f z, htrue]
    norm_num [d]
  exact ⟨htrue, hlit, by rw [htrue, hlit]; norm_num⟩

/-- Site counts for the penalized least-squares counterexample (`L = 2`, `N_1 = 1`, `N_2 = 2`). -/
def err3N : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | _ => 2

/-- Nested sites `X_1 = \{0\} \subset X_2 = \{0, 1\}` for Erratum 3. -/
def err3Sites : ∀ i, Fin (err3N i) → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | _, k => (k.1 : ℝ)

/-- Kronecker-delta kernel `\Phi_i(u, v) = \mathbf{1}_{u = v}` for Erratum 3. -/
noncomputable def err3Kernel (_ : ℕ) (u v : ℝ) : ℝ :=
  if u = v then 1 else 0

/-- **Erratum 3 (`main.tex:175-177`, `544-564`)**:
In penalized least squares (`\lambda_i > 0`), the basis functions `\chi_{i,k}` do not satisfy the
Lagrange cardinal property `\chi_{i,k}(x_{i,m}) = \delta_{km}` (`main.tex:176-177`). Consequently,
Theorem `\label{thrm:NodalRepresentationMultilevel}` (`main.tex:544-553`) fails without the
cardinal hypothesis: for `L = 2`, nested sites `X_1 = \{0\} \subset X_2 = \{0, 1\}`,
`\Phi_i(u, v) = \mathbf{1}_{u = v}`, `\lambda_1 = \lambda_2 = 1`, and `f \equiv 1`, the true
multilevel residual operator `KernelMultilevel.multilevelApprox` evaluates to `3 / 4` at `z = 0`,
whereas the nodal sum evaluates to `3 / 8 \neq 3 / 4`. -/
theorem erratum_nodal_penalized_least_squares :
    let χ : ∀ i, Fin (err3N i) → ℝ → ℝ :=
      fun i k z ↦ levelLagrangeFn err3Kernel err3N err3Sites (fun _ ↦ 1) false i k z
    let f : ℝ → ℝ := fun _ ↦ 1
    KernelMultilevel.multilevelApprox err3N err3Sites χ 2 f 0 = 3 / 4 ∧
      (∑ y ∈ (levelSiteFinset err3N err3Sites 2).attach,
        f y.1 * localizedMultilevelOp err3N err3Sites χ (firstLevel err3N err3Sites 2 y.1) 2
          (χ 2 (sitePos err3N err3Sites 2 y.1 y.2)) 0) = 3 / 8 := by
  intro χ f
  have hsum1 : ∀ g : Fin (err3N 1) → ℝ, (∑ i : Fin (err3N 1), g i) = g ⟨0, by decide⟩ := by
    intro g; exact Fin.sum_univ_one (f := g)
  have hsum2 : ∀ g : Fin (err3N 2) → ℝ,
      (∑ i : Fin (err3N 2), g i) = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := by
    intro g; exact Fin.sum_univ_two (f := g)
  have hχ1 : ∀ k : Fin 1, χ 1 k = fun z ↦ if z = 0 then (1 / 2 : ℝ) else 0 := by
    intro k; fin_cases k
    ext z
    have hmat : KernelMultilevel.regularizedGramMatrix (err3Kernel 1) (err3Sites 1) 1 =
        (2 : ℝ) • 1 := by
      ext a b; fin_cases a; fin_cases b
      simp [KernelMultilevel.regularizedGramMatrix_apply, err3Kernel, err3Sites]
      norm_num
    have hinv : (KernelMultilevel.regularizedGramMatrix (err3Kernel 1) (err3Sites 1) 1)⁻¹ =
        ((1 / 2 : ℝ)) • 1 := by
      rw [hmat]
      apply Matrix.inv_eq_right_inv
      ext a b; rw [Matrix.mul_apply, hsum1]; fin_cases a; fin_cases b
      simp
    simp only [χ, levelLagrangeFn_apply, levelCoeffVec_false,
      KernelMultilevel.penalizedCoeffVec_def, hinv, KernelMultilevel.kernelEvalVec_apply,
      dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Pi.single_apply,
      err3Kernel, err3Sites, hsum1]
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · exact absurd (Fin.ext rfl) h1
    · norm_num
  have hχ2 : ∀ k : Fin 2, χ 2 k = fun z ↦ if z = (k.1 : ℝ) then (1 / 2 : ℝ) else 0 := by
    intro k
    ext z
    have hmat : KernelMultilevel.regularizedGramMatrix (err3Kernel 2) (err3Sites 2) 1 =
        (2 : ℝ) • 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [KernelMultilevel.regularizedGramMatrix_apply, Fin.ext_iff,
          err3Kernel, err3Sites] <;> norm_num
    have hinv : (KernelMultilevel.regularizedGramMatrix (err3Kernel 2) (err3Sites 2) 1)⁻¹ =
        ((1 / 2 : ℝ)) • 1 := by
      rw [hmat]
      apply Matrix.inv_eq_right_inv
      ext a b; rw [Matrix.mul_apply, hsum2]; fin_cases a <;> fin_cases b <;>
        simp [Fin.ext_iff]
    have hk : χ 2 ⟨k.1, k.2⟩ z = if z = (k.1 : ℝ) then (1 / 2 : ℝ) else 0 := by
      simp only [χ, levelLagrangeFn_apply, levelCoeffVec_false,
        KernelMultilevel.penalizedCoeffVec_def, hinv, KernelMultilevel.kernelEvalVec_apply,
        dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Pi.single_apply, err3Kernel, err3Sites, hsum2]
      fin_cases k <;> simp [eq_comm, Fin.ext_iff]
    exact hk
  have hχ1_0 : χ 1 ⟨0, by decide⟩ 0 = 1 / 2 :=
    (congrFun (hχ1 0) 0).trans (by norm_num)
  have hχ1_1 : χ 1 ⟨0, by decide⟩ 1 = 0 :=
    (congrFun (hχ1 0) 1).trans (by norm_num)
  have hχ2_00 : χ 2 ⟨0, by decide⟩ 0 = 1 / 2 :=
    (congrFun (hχ2 0) 0).trans (by norm_num)
  have hχ2_01 : χ 2 ⟨0, by decide⟩ 1 = 0 :=
    (congrFun (hχ2 0) 1).trans (by norm_num)
  have hχ2_10 : χ 2 ⟨1, by decide⟩ 0 = 0 :=
    (congrFun (hχ2 1) 0).trans (by norm_num)
  have hχ2_11 : χ 2 ⟨1, by decide⟩ 1 = 1 / 2 :=
    (congrFun (hχ2 1) 1).trans (by norm_num)
  have htrue : KernelMultilevel.multilevelApprox err3N err3Sites χ 2 f 0 = 3 / 4 := by
    rw [← KernelMultilevel.multilevelResidual_eq_multilevelApprox,
      KernelMultilevel.multilevelResidual_succ, KernelMultilevel.multilevelResidual_succ,
      KernelMultilevel.multilevelResidual_zero]
    simp only [Pi.add_apply, Pi.zero_apply, KernelMultilevel.levelInterp_apply]
    have h01 : (0 : ℕ) + 1 = 1 := rfl
    have h11 : (1 : ℕ) + 1 = 2 := rfl
    rw [h01, h11, hsum2, hsum1, hsum1]
    simp only [err3Sites, f, Nat.cast_zero, Nat.cast_one, hχ1_0, hχ2_00, hχ2_10]
    norm_num
  have hset2 : levelSiteFinset err3N err3Sites 2 = {0, 1} := by
    ext z
    rw [levelSiteFinset_def, Finset.mem_image]
    constructor
    · rintro ⟨a, _, hfz⟩
      have hlt : a.1 < 2 := a.2
      rw [← hfz]
      by_cases h0 : a.1 = 0
      · simp [err3Sites, h0]
      · have h1 : a.1 = 1 := by omega
        simp [err3Sites, h1]
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨⟨0, by decide⟩, Finset.mem_univ _, by simp [err3Sites]⟩
      · exact ⟨⟨1, by decide⟩, Finset.mem_univ _, by simp [err3Sites]⟩
  have hset1 : levelSiteFinset err3N err3Sites 1 = {0} := by
    ext z
    rw [levelSiteFinset_def, Finset.mem_image]
    constructor
    · rintro ⟨a, _, hfz⟩
      have hlt : a.1 < 1 := a.2
      have h0 : a.1 = 0 := by omega
      rw [← hfz]
      simp [err3Sites]
    · intro hz
      rw [Finset.mem_singleton] at hz
      subst hz
      exact ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩
  have hfl0 : firstLevel err3N err3Sites 2 0 = 1 := by
    rw [firstLevel_def]
    have hex : ∃ i ∈ Finset.Icc 1 2, (0 : ℝ) ∈ levelSiteFinset err3N err3Sites i :=
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩,
        by rw [hset1]; exact Finset.mem_singleton.mpr rfl⟩
    split_ifs
    apply le_antisymm
    · exact Finset.min'_le _ 1 (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩,
          by rw [hset1]; exact Finset.mem_singleton.mpr rfl⟩)
    · exact (Finset.le_min'_iff _ _).mpr fun i hi ↦
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
  have hfl1 : firstLevel err3N err3Sites 2 1 = 2 := by
    rw [firstLevel_def]
    have hex : ∃ i ∈ Finset.Icc 1 2, (1 : ℝ) ∈ levelSiteFinset err3N err3Sites i :=
      ⟨2, Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩, by rw [hset2]; simp⟩
    split_ifs
    apply le_antisymm
    · exact Finset.min'_le _ 2 (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩, by rw [hset2]; simp⟩)
    · exact (Finset.le_min'_iff _ _).mpr fun i hi ↦ by
        have hi_mem := Finset.mem_filter.mp hi
        obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi_mem.1
        interval_cases i
        · have hmem1 := hi_mem.2
          rw [hset1, Finset.mem_singleton] at hmem1
          norm_num at hmem1
        · exact le_rfl
  have hpos0 : ∀ h0 : (0 : ℝ) ∈ levelSiteFinset err3N err3Sites 2,
      sitePos err3N err3Sites 2 0 h0 = ⟨0, by decide⟩ := by
    intro h0
    have hsp := x_sitePos err3N err3Sites 2 0 h0
    generalize sitePos err3N err3Sites 2 0 h0 = idx at hsp ⊢
    fin_cases idx
    · rfl
    · simp [err3Sites] at hsp
  have hpos1 : ∀ h1 : (1 : ℝ) ∈ levelSiteFinset err3N err3Sites 2,
      sitePos err3N err3Sites 2 1 h1 = ⟨1, by decide⟩ := by
    intro h1
    have hsp := x_sitePos err3N err3Sites 2 1 h1
    generalize sitePos err3N err3Sites 2 1 h1 = idx at hsp ⊢
    fin_cases idx
    · simp [err3Sites] at hsp
    · rfl
  have hnodal : (∑ y ∈ (levelSiteFinset err3N err3Sites 2).attach,
      f y.1 * localizedMultilevelOp err3N err3Sites χ (firstLevel err3N err3Sites 2 y.1) 2
        (χ 2 (sitePos err3N err3Sites 2 y.1 y.2)) 0) = 3 / 8 := by
    have h0mem : (0 : ℝ) ∈ levelSiteFinset err3N err3Sites 2 := by rw [hset2]; simp
    have h1mem : (1 : ℝ) ∈ levelSiteFinset err3N err3Sites 2 := by rw [hset2]; simp
    have h01 : (⟨0, h0mem⟩ : levelSiteFinset err3N err3Sites 2) ≠ ⟨1, h1mem⟩ := by
      intro h; have := congrArg Subtype.val h; exact zero_ne_one this
    have huniv : (levelSiteFinset err3N err3Sites 2).attach = {⟨0, h0mem⟩, ⟨1, h1mem⟩} := by
      ext y
      simp only [Finset.mem_attach, true_iff, Finset.mem_insert, Finset.mem_singleton,
        Subtype.ext_iff]
      have hy2 : y.1 ∈ ({0, 1} : Finset ℝ) := hset2 ▸ y.2
      exact Finset.mem_insert.mp hy2 |>.imp id Finset.mem_singleton.mp
    rw [huniv, Finset.sum_pair h01, hfl0, hfl1, hpos0 h0mem, hpos1 h1mem]
    have hp2 : (Finset.Icc 1 2).powerset.filter Finset.Nonempty = {{1}, {2}, {1, 2}} := by decide
    have hp2' : (Finset.Icc 2 2).powerset.filter Finset.Nonempty = {{2}} := by decide
    rw [localizedMultilevelOp_apply, localizedMultilevelOp_apply, hp2, hp2']
    have hcomb1 : KernelMultilevel.combinedOp err3N err3Sites χ {1} (χ 2 ⟨0, by decide⟩) 0 =
        1 / 4 := by
      rw [KernelMultilevel.combinedOp_singleton, KernelMultilevel.levelInterp_apply, hsum1]
      simp only [err3Sites, hχ1_0, hχ2_00]
      norm_num
    have hcomb2 : KernelMultilevel.combinedOp err3N err3Sites χ {2} (χ 2 ⟨0, by decide⟩) 0 =
        1 / 4 := by
      rw [KernelMultilevel.combinedOp_singleton, KernelMultilevel.levelInterp_apply, hsum2]
      simp only [err3Sites, Nat.cast_zero, Nat.cast_one, hχ2_00, hχ2_10]
      norm_num
    have hcomb12 : KernelMultilevel.combinedOp err3N err3Sites χ {1, 2} (χ 2 ⟨0, by decide⟩) 0 =
        1 / 8 := by
      have hins : ({1, 2} : Finset ℕ) = insert 2 {1} := by decide
      rw [hins, KernelMultilevel.combinedOp_insert_max err3N err3Sites χ
        (Finset.singleton_nonempty 1) (by decide), KernelMultilevel.levelInterp_apply, hsum2]
      simp only [err3Sites, Nat.cast_zero, Nat.cast_one, hχ2_00, hχ2_10, hcomb1]
      norm_num
    have hcomb2_1 : KernelMultilevel.combinedOp err3N err3Sites χ {2} (χ 2 ⟨1, by decide⟩) 0 =
        0 := by
      rw [KernelMultilevel.combinedOp_singleton, KernelMultilevel.levelInterp_apply, hsum2]
      simp only [err3Sites, Nat.cast_zero, Nat.cast_one, hχ2_00, hχ2_10]
      norm_num
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_singleton, hcomb1, hcomb2, hcomb12, hcomb2_1]
    have hc1 : ({1} : Finset ℕ).card = 1 := rfl
    have hc2 : ({2} : Finset ℕ).card = 1 := rfl
    have hc12 : ({1, 2} : Finset ℕ).card = 2 := rfl
    simp only [f, hc1, hc2, hc12]
    norm_num
  exact ⟨htrue, hnodal⟩

/-- **Erratum 4 (`main.tex:480`, `491`)**:
In `main.tex:480`, `\mathbf{A}^{(j)}_i` is written as a column stack of the column vectors
`\boldsymbol{\alpha}^{(j)}_{i,k}` (which places `\boldsymbol{\alpha}^{(j)}_{i,k}` as column `k`,
i.e. the transpose `(alphaRowMatrix N α i)ᵀ`, rather than row `k`). For `N_1 = 2`,
`\boldsymbol{\alpha}_{1,0} = (1, 2)^\top`, `\boldsymbol{\alpha}_{1,1} = (3, 4)^\top`, and
`\mathbf{r}_1(z) = (1, 0)^\top`, the true row-stacked matrix `alphaRowMatrix N α 1` yields
`(\mathbf{A}_1 \mathbf{r}_1(z))_1 = \boldsymbol{\alpha}_{1,1}^\top \mathbf{r}_1(z) = 3`, whereas
the transposed column-stacked matrix `(alphaRowMatrix N α 1)ᵀ` yields `2 \neq 3`. -/
theorem erratum_alpha_matrix_row_col_transpose :
    let N : ℕ → ℕ := fun _ ↦ 2
    let α : ∀ i, Fin (N i) → Fin (N i) → ℝ := fun _ k r ↦
      if k = 0 then (if r = 0 then 1 else 2) else (if r = 0 then 3 else 4)
    let rVec : Fin (N 1) → ℝ := fun r ↦ if r = 0 then 1 else 0
    (alphaRowMatrix N α 1 *ᵥ rVec) 1 = 3 ∧
      ((alphaRowMatrix N α 1)ᵀ *ᵥ rVec) 1 = 2 ∧
      (alphaRowMatrix N α 1 *ᵥ rVec) 1 ≠ ((alphaRowMatrix N α 1)ᵀ *ᵥ rVec) 1 := by
  intro N α rVec
  have hrow : (alphaRowMatrix N α 1 *ᵥ rVec) 1 = 3 := by
    simp [alphaRowMatrix_apply, Matrix.mulVec, dotProduct, α, rVec, N]
  have hcol : ((alphaRowMatrix N α 1)ᵀ *ᵥ rVec) 1 = 2 := by
    simp [alphaRowMatrix_apply, Matrix.mulVec, dotProduct, α, rVec, N]
  exact ⟨hrow, hcol, by rw [hrow, hcol]; norm_num⟩

end Papers.arxiv_2502_03881
