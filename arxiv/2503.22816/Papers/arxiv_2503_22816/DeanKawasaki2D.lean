/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving the
   Fokker–Planck Equation of Discretized Dean–Kawasaki Models with Functional Hierarchical
   Tensor", arXiv:2503.22816, https://arxiv.org/abs/2503.22816, DOI:
   https://doi.org/10.1137/25m1746318. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Papers.arxiv_2503_22816.DeanKawasaki1D

import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Algebra.Order.Star.Real

/-!
# 2D Finite-Volume Discretization of the Dean–Kawasaki Model

Formalization of Section 2.2 and Section 4.3 2D potentials from Tang & Ying (`arXiv:2503.22816`):
periodic grid (`meshSize2D`, `cellCenter2D`), 5-point Laplacian (`periodicLaplacian2D`), Roe fluxes
(`potentialCellFlux2DX`/`2DY`, `roeSpeed2DX`/`2DY`, `potentialInterfaceFlux2DX`/`2DY`), Kim–Allen
stochastic fluxes (`modArithMean2DX`/`2DY`, `stochFluxCoeff2DX`/`2DY`), drift, stochastic
divergence, and Fokker–Planck diffusion tensor (`dkDrift2D`, `dkStochDiv2D`,
`dkDiffusionMatrix2D`, `dkDiffusionTensor2D`), semi-implicit Euler–Maruyama with `[-5, 5]` noise
clamping (`implicitDiffMatrix2D`, `eulerMaruyamaStepRaw2D`, `eulerMaruyamaStep2D`,
`eulerMaruyamaTraj2D`) with Stieltjes & inverse positivity, simplex scaling (`cellMass2D`),
Section 4.3 potentials (`externalPotential2D`, `pairwisePotential2D`), and `2 × 2` witnesses.

## Main declarations

* `meshSize2D`, `cellCenter2D`, `card_grid2D`,
  `periodicLaplacian2D`, `periodicLaplacian2D_mulVec`,
  `dotProduct_periodicLaplacian2D_mulVec`,
  `posSemidef_periodicLaplacian2D`, `sum_periodicLaplacian2D_mulVec`,
  `periodicLaplacian2D_mulVec_eq_zero_iff`,
  `potentialCellFlux2DX`/`2DY`, `roeSpeed2DX`/`2DY`,
  `potentialInterfaceFlux2DX`/`2DY`, `sum_potentialDiv2DX`/`2DY`,
  `modArithMean2DX`/`2DY`, `stochFluxCoeff2DX`/`2DY`,
  `dkDrift2D`, `dkStochDiv2D`, `sum_dkDrift2D`, `sum_dkStochDiv2D`,
  `dkDiffusionMatrix2D`, `dkDiffusionTensor2D`, `posSemidef_dkDiffusionTensor2D`,
  `implicitDiffMatrix2D`, `isStieltjes_implicitDiffMatrix2D`,
  `inv_implicitDiffMatrix2D_pos`, `eulerMaruyamaRhs2D`,
  `eulerMaruyamaStepRaw2D`, `eulerMaruyamaStep2D`, `sum_eulerMaruyamaStep2D`,
  `eulerMaruyamaTraj2D`, `sum_eulerMaruyamaTraj2D`,
  `cellMass2D`, `cellMass2D_mem_openSimplex_iff`,
  `sum_cellMass2D_eulerMaruyamaTraj2D`,
  `externalPotential2D`, `pairwisePotential2D`,
  `witness_grid2_card_and_centers`,
  `witness_uniform_two_fixed_point`,
  `witness_nonuniform_two_positivity_and_conservation`,
  `witness_boundary_inward_and_strict_positivity_two`,
  `witness_modArithMean2DX_nonpos_alpha`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.22816`):
`\label{sec: 2D discretization}` (L251–275), `\label{eqn: Dean discrete 2D}` (L276–285), Roe fluxes
(L287–310), stochastic fluxes (L313–318), Euler–Maruyama / simplex scaling (L246, L320), and
`\label{sec: 2D numerical experiment}` (L795–800).

## Formalization Notes

See `README.md#formalization-notes`. Minor face-index conventions in Section 2.2
(`F_{V, 1, (i+1/2, j)}`, `F_{V, 2, (i, j+1/2)}`, and general scale `α : ℝ` in `modArithMean2DX`/
`modArithMean2DY`) are formalized directly without restricting generality.
-/
@[expose] public section
namespace Papers.arxiv_2503_22816

open scoped BigOperators Kronecker Matrix

/-! ### 1. 2D Periodic Finite-Volume Grid on `[0, 1]^2` -/
section Grid2D
/-- Uniform spatial mesh size `h = 1 / m` on the `m × m` periodic finite-volume grid. -/
noncomputable def meshSize2D (m : ℕ) : ℝ := (m : ℝ)⁻¹
theorem meshSize2D_def (m : ℕ) : meshSize2D m = (m : ℝ)⁻¹ := rfl
/-- Positivity of the 2D spatial mesh size `meshSize2D m = 1 / m` when `[NeZero m]`. -/
theorem meshSize2D_pos (m : ℕ) [NeZero m] : 0 < meshSize2D m :=
  inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
/-- Non-vanishing of `meshSize2D m` when `[NeZero m]`. -/
theorem meshSize2D_ne_zero (m : ℕ) [NeZero m] : meshSize2D m ≠ 0 := (meshSize2D_pos m).ne'
@[simp] theorem mul_meshSize2D_eq_one (m : ℕ) [NeZero m] : (m : ℝ) * meshSize2D m = 1 :=
  mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))
@[simp] theorem one_div_meshSize2D (m : ℕ) : (meshSize2D m)⁻¹ = (m : ℝ) := by simp [meshSize2D]
@[simp] theorem one_div_sq_meshSize2D (m : ℕ) : (meshSize2D m ^ 2)⁻¹ = (m : ℝ) ^ 2 := by
  simp [meshSize2D]
/-- Cardinality of the `m × m` periodic 2D grid `ZMod m × ZMod m` is `m ^ 2`. -/
theorem card_grid2D (m : ℕ) [NeZero m] : Fintype.card (ZMod m × ZMod m) = m ^ 2 := by
  rw [Fintype.card_prod, ZMod.card, sq]
/-- Cell center `x_{(i, j)} = ((i.val + 1/2) / m, (j.val + 1/2) / m)` on `[0, 1]^2`. -/
noncomputable def cellCenter2D (m : ℕ) (p : ZMod m × ZMod m) : ℝ × ℝ :=
  (((p.1.val : ℝ) + 1 / 2) / m, ((p.2.val : ℝ) + 1 / 2) / m)
theorem cellCenter2D_def (m : ℕ) (p : ZMod m × ZMod m) :
    cellCenter2D m p = (((p.1.val : ℝ) + 1 / 2) / m, ((p.2.val : ℝ) + 1 / 2) / m) := rfl
@[simp, grind =] theorem cellCenter2D_fst (m : ℕ) (p : ZMod m × ZMod m) :
    (cellCenter2D m p).1 = ((p.1.val : ℝ) + 1 / 2) / m := rfl
@[simp, grind =] theorem cellCenter2D_snd (m : ℕ) (p : ZMod m × ZMod m) :
    (cellCenter2D m p).2 = ((p.2.val : ℝ) + 1 / 2) / m := rfl
private lemma cellCenter_coord_mem_Ioo {m : ℕ} [NeZero m] (i : ZMod m) :
    ((i.val : ℝ) + 1 / 2) / m ∈ Set.Ioo (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hi_le : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt i)
  exact ⟨div_pos (by positivity) hm, (div_lt_one hm).mpr (by linarith)⟩
/-- Every 2D cell center lies strictly inside `(0, 1) × (0, 1)` when `[NeZero m]`. -/
theorem cellCenter2D_mem_Ioo (m : ℕ) [NeZero m] (p : ZMod m × ZMod m) :
    cellCenter2D m p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 :=
  ⟨cellCenter_coord_mem_Ioo p.1, cellCenter_coord_mem_Ioo p.2⟩
/-- Injectivity of the 2D grid cell-center map `cellCenter2D m`. -/
theorem cellCenter2D_injective (m : ℕ) [NeZero m] : Function.Injective (cellCenter2D m) := by
  intro p q hpq; have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hc : ∀ a b : ZMod m, ((a.val : ℝ) + 1 / 2) / m = ((b.val : ℝ) + 1 / 2) / m → a = b :=
    fun a b h ↦ ZMod.val_injective m
      (by exact_mod_cast (by linarith [(div_left_inj₀ hm).mp h] : (a.val : ℝ) = (b.val : ℝ)))
  exact Prod.ext (hc p.1 q.1 (congrArg Prod.fst hpq)) (hc p.2 q.2 (congrArg Prod.snd hpq))
end Grid2D
/-! ### 2. 2D Periodic 5-Point Discrete Laplacian -/
section PeriodicLaplacian2D
private lemma sum_shift_fst {m : ℕ} [NeZero m] (a : ZMod m) (f : ZMod m × ZMod m → ℝ) :
    ∑ p : ZMod m × ZMod m, f (p.1 + a, p.2) = ∑ p : ZMod m × ZMod m, f p :=
  Equiv.sum_comp ((Equiv.addRight a).prodCongr (Equiv.refl (ZMod m))) f
private lemma sum_shift_snd {m : ℕ} [NeZero m] (b : ZMod m) (f : ZMod m × ZMod m → ℝ) :
    ∑ p : ZMod m × ZMod m, f (p.1, p.2 + b) = ∑ p : ZMod m × ZMod m, f p :=
  Equiv.sum_comp ((Equiv.refl (ZMod m)).prodCongr (Equiv.addRight b)) f
private lemma sum_div_sub_shiftX {m : ℕ} [NeZero m] (f : ZMod m × ZMod m → ℝ) :
    ∑ p : ZMod m × ZMod m, (f p - f (p.1 - 1, p.2)) = 0 := by
  have hs := sum_shift_fst (-1 : ZMod m) f
  simp_rw [← sub_eq_add_neg] at hs; rw [Finset.sum_sub_distrib, hs, sub_self]
private lemma sum_div_sub_shiftY {m : ℕ} [NeZero m] (f : ZMod m × ZMod m → ℝ) :
    ∑ p : ZMod m × ZMod m, (f p - f (p.1, p.2 - 1)) = 0 := by
  have hs := sum_shift_snd (-1 : ZMod m) f
  simp_rw [← sub_eq_add_neg] at hs; rw [Finset.sum_sub_distrib, hs, sub_self]
/-- The 2D periodic 5-point discrete Laplacian matrix on `ZMod m × ZMod m` (`L_m ⊕ₖ L_m`). -/
def periodicLaplacian2D (m : ℕ) [NeZero m] : Matrix (ZMod m × ZMod m) (ZMod m × ZMod m) ℝ :=
  Matrix.kroneckerSum (Matrix.periodicLaplacian m) (Matrix.periodicLaplacian m)
theorem periodicLaplacian2D_def (m : ℕ) [NeZero m] : periodicLaplacian2D m =
    Matrix.kroneckerSum (Matrix.periodicLaplacian m) (Matrix.periodicLaplacian m) := rfl
/-- Kronecker-product expansion `L_m ⊗ I + I ⊗ L_m` of `periodicLaplacian2D m`. -/
theorem periodicLaplacian2D_eq_kroneckerMap (m : ℕ) [NeZero m] : periodicLaplacian2D m =
    Matrix.kroneckerMap (· * ·) (Matrix.periodicLaplacian m) 1 +
      Matrix.kroneckerMap (· * ·) 1 (Matrix.periodicLaplacian m) :=
  Matrix.kroneckerSum_def (Matrix.periodicLaplacian m) (Matrix.periodicLaplacian m)
@[simp, grind =] theorem periodicLaplacian2D_apply (m : ℕ) [NeZero m] (p q : ZMod m × ZMod m) :
    periodicLaplacian2D m p q = (if p.2 = q.2 then Matrix.periodicLaplacian m p.1 q.1 else 0) +
      (if p.1 = q.1 then Matrix.periodicLaplacian m p.2 q.2 else 0) :=
  Matrix.kroneckerSum_apply (Matrix.periodicLaplacian m) (Matrix.periodicLaplacian m) p q
private lemma periodicLaplacian2D_mulVec_split (m : ℕ) [NeZero m]
    (ρ : ZMod m × ZMod m → ℝ) (p : ZMod m × ZMod m) : (periodicLaplacian2D m *ᵥ ρ) p =
      (Matrix.periodicLaplacian m *ᵥ (fun a ↦ ρ (a, p.2))) p.1 +
        (Matrix.periodicLaplacian m *ᵥ (fun b ↦ ρ (p.1, b))) p.2 := by
  simp only [Matrix.mulVec, dotProduct, periodicLaplacian2D_apply, add_mul,
    Fintype.sum_prod_type, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by simp [ite_mul]) ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [ite_mul]
/-- Exact 5-point stencil of `periodicLaplacian2D`. -/
theorem periodicLaplacian2D_mulVec (m : ℕ) [NeZero m] (ρ : ZMod m × ZMod m → ℝ)
    (p : ZMod m × ZMod m) : (periodicLaplacian2D m *ᵥ ρ) p =
      4 * ρ p - ρ (p.1 + 1, p.2) - ρ (p.1 - 1, p.2) - ρ (p.1, p.2 + 1) - ρ (p.1, p.2 - 1) := by
  rw [periodicLaplacian2D_mulVec_split, Matrix.periodicLaplacian_mulVec,
    Matrix.periodicLaplacian_mulVec]; ring
/-- Symmetry of the 2D periodic 5-point discrete Laplacian `periodicLaplacian2D m`. -/
theorem isSymm_periodicLaplacian2D (m : ℕ) [NeZero m] : (periodicLaplacian2D m).IsSymm :=
  (Matrix.isSymm_periodicLaplacian m).kroneckerSum (Matrix.isSymm_periodicLaplacian m)
/-- Z-matrix property (non-positive off-diagonal entries) of `periodicLaplacian2D m`.
-/
theorem isZMatrix_periodicLaplacian2D (m : ℕ) [NeZero m] : (periodicLaplacian2D m).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro p q hpq; rw [periodicLaplacian2D_apply]
  have hL : ∀ i j : ZMod m, i ≠ j → Matrix.periodicLaplacian m i j ≤ 0 := fun i j hij ↦ by
    rw [Matrix.periodicLaplacian_apply, ite_eq_right hij.symm]; split_ifs <;> norm_num
  by_cases h2 : p.2 = q.2
  · have h1 : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h h2)
    rw [ite_eq_left h2, ite_eq_right h1, add_zero]; exact hL p.1 q.1 h1
  · by_cases h1 : p.1 = q.1
    · rw [ite_eq_right h2, ite_eq_left h1, zero_add]; exact hL p.2 q.2 h2
    · rw [ite_eq_right h2, ite_eq_right h1, add_zero]
/-- Exact 2D discrete Dirichlet energy identity. -/
theorem dotProduct_periodicLaplacian2D_mulVec (m : ℕ) [NeZero m] (v : ZMod m × ZMod m → ℝ) :
    dotProduct v (periodicLaplacian2D m *ᵥ v) =
      ∑ p : ZMod m × ZMod m, (v (p.1 + 1, p.2) - v p) ^ 2 +
        ∑ p : ZMod m × ZMod m, (v (p.1, p.2 + 1) - v p) ^ 2 := by
  simp only [dotProduct, periodicLaplacian2D_mulVec_split, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simpa [dotProduct] using Matrix.dotProduct_periodicLaplacian_mulVec m (fun a ↦ v (a, j))
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [dotProduct] using Matrix.dotProduct_periodicLaplacian_mulVec m (fun b ↦ v (i, b))
/-- Positive semidefiniteness of the 2D periodic 5-point discrete Laplacian
`periodicLaplacian2D m`. -/
theorem posSemidef_periodicLaplacian2D (m : ℕ) [NeZero m] : (periodicLaplacian2D m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_periodicLaplacian2D m)) fun v ↦ ?_
  rw [star_trivial, dotProduct_periodicLaplacian2D_mulVec]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Discrete conservation law: components of `periodicLaplacian2D m *ᵥ ρ` sum to `0`. -/
theorem sum_periodicLaplacian2D_mulVec (m : ℕ) [NeZero m] (ρ : ZMod m × ZMod m → ℝ) :
    ∑ p : ZMod m × ZMod m, (periodicLaplacian2D m *ᵥ ρ) p = 0 := by
  simp only [periodicLaplacian2D_mulVec_split, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_zero (fun j _ ↦
    Matrix.sum_periodicLaplacian_mulVec m (fun a ↦ ρ (a, j))), zero_add, Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun i _ ↦ Matrix.sum_periodicLaplacian_mulVec m (fun b ↦ ρ (i, b))
@[simp] theorem periodicLaplacian2D_mulVec_const (m : ℕ) [NeZero m] (c : ℝ) :
    periodicLaplacian2D m *ᵥ (fun _ ↦ c) = 0 := by
  ext p; rw [periodicLaplacian2D_mulVec, Pi.zero_apply]; ring
private lemma eq_const_zmod_add_one {m : ℕ} [NeZero m] {f : ZMod m → ℝ}
    (hstep : ∀ i : ZMod m, f (i + 1) = f i) (i j : ZMod m) : f i = f j := by
  have hnat : ∀ n : ℕ, f (i + (n : ZMod m)) = f i := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc, hstep, ih]
  rw [← (by rw [ZMod.natCast_zmod_val, add_sub_cancel] : i + ((j - i).val : ZMod m) = j), hnat]

/-- Exact kernel characterization: `L_2D *ᵥ ρ = 0` iff `ρ` is constant on `ZMod m × ZMod m`. -/
theorem periodicLaplacian2D_mulVec_eq_zero_iff (m : ℕ) [NeZero m] (ρ : ZMod m × ZMod m → ℝ) :
    periodicLaplacian2D m *ᵥ ρ = 0 ↔ ∀ p q : ZMod m × ZMod m, ρ p = ρ q := by
  constructor
  · intro h0 p q
    have henergy : (∑ r : ZMod m × ZMod m, (ρ (r.1 + 1, r.2) - ρ r) ^ 2) +
        (∑ r : ZMod m × ZMod m, (ρ (r.1, r.2 + 1) - ρ r) ^ 2) = 0 := by
      rw [← dotProduct_periodicLaplacian2D_mulVec, h0, dotProduct_zero]
    have hnn : ∀ g : ZMod m × ZMod m → ℝ, 0 ≤ ∑ r, g r ^ 2 := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hstep : ∀ {f : ZMod m × ZMod m → ℝ}, (∑ r, f r ^ 2 = 0) → ∀ r, f r = 0 := fun h r ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h r
        (Finset.mem_univ _))
    exact (eq_const_zmod_add_one (f := fun i ↦ ρ (i, p.2)) (fun i ↦ sub_eq_zero.mp (hstep
        (f := fun r ↦ ρ (r.1 + 1, r.2) - ρ r)
        (by linarith [hnn (fun r ↦ ρ (r.1 + 1, r.2) - ρ r),
          hnn (fun r ↦ ρ (r.1, r.2 + 1) - ρ r)]) (i, p.2))) p.1 q.1).trans
      (eq_const_zmod_add_one (f := fun j ↦ ρ (q.1, j)) (fun j ↦ sub_eq_zero.mp (hstep
        (f := fun r ↦ ρ (r.1, r.2 + 1) - ρ r)
        (by linarith [hnn (fun r ↦ ρ (r.1 + 1, r.2) - ρ r),
          hnn (fun r ↦ ρ (r.1, r.2 + 1) - ρ r)]) (q.1, j))) p.2 q.2)
  · intro hc; ext p; rw [periodicLaplacian2D_mulVec, Pi.zero_apply, hc (p.1 + 1, p.2) p,
      hc (p.1 - 1, p.2) p, hc (p.1, p.2 + 1) p, hc (p.1, p.2 - 1) p]; ring
end PeriodicLaplacian2D

/-! ### 3. 2D Roe Potential Fluxes -/
section RoeFlux2D
section
variable (m : ℕ) [NeZero m] (dV₁ dV₂ : ℝ × ℝ → ℝ × ℝ) (ρ : ZMod m × ZMod m → ℝ)
/-- Cell-centered 2D potential flux `F_{V, 1, (i, j)}` in the X-direction. -/
noncomputable def potentialCellFlux2DX (p : ZMod m × ZMod m) : ℝ :=
  ρ p * (dV₁ (cellCenter2D m p)).1 +
    (1 / (m : ℝ) ^ 2) * ∑ q, (dV₂ (cellCenter2D m p - cellCenter2D m q)).1 * ρ q * ρ p
theorem potentialCellFlux2DX_def : potentialCellFlux2DX m dV₁ dV₂ ρ = fun p ↦ ρ p *
    (dV₁ (cellCenter2D m p)).1 + (1 / (m : ℝ) ^ 2) * ∑ q,
      (dV₂ (cellCenter2D m p - cellCenter2D m q)).1 * ρ q * ρ p := rfl
@[simp, grind =] theorem potentialCellFlux2DX_apply (p : ZMod m × ZMod m) :
    potentialCellFlux2DX m dV₁ dV₂ ρ p = ρ p * (dV₁ (cellCenter2D m p)).1 +
      (1 / (m : ℝ) ^ 2) * ∑ q, (dV₂ (cellCenter2D m p - cellCenter2D m q)).1 * ρ q * ρ p := rfl
/-- Cell-centered 2D potential flux `F_{V, 2, (i, j)}` in the Y-direction. -/
noncomputable def potentialCellFlux2DY (p : ZMod m × ZMod m) : ℝ :=
  ρ p * (dV₁ (cellCenter2D m p)).2 +
    (1 / (m : ℝ) ^ 2) * ∑ q, (dV₂ (cellCenter2D m p - cellCenter2D m q)).2 * ρ q * ρ p
theorem potentialCellFlux2DY_def : potentialCellFlux2DY m dV₁ dV₂ ρ = fun p ↦ ρ p *
    (dV₁ (cellCenter2D m p)).2 + (1 / (m : ℝ) ^ 2) * ∑ q,
      (dV₂ (cellCenter2D m p - cellCenter2D m q)).2 * ρ q * ρ p := rfl
@[simp, grind =] theorem potentialCellFlux2DY_apply (p : ZMod m × ZMod m) :
    potentialCellFlux2DY m dV₁ dV₂ ρ p = ρ p * (dV₁ (cellCenter2D m p)).2 +
      (1 / (m : ℝ) ^ 2) * ∑ q, (dV₂ (cellCenter2D m p - cellCenter2D m q)).2 * ρ q * ρ p := rfl
/-- Roe wave speed `A_{V, 1, (i + 1/2, j)}` across the right X-interface. -/
noncomputable def roeSpeed2DX (p : ZMod m × ZMod m) : ℝ :=
  (potentialCellFlux2DX m dV₁ dV₂ ρ (p.1 + 1, p.2) - potentialCellFlux2DX m dV₁ dV₂ ρ p) /
    (ρ (p.1 + 1, p.2) - ρ p)
theorem roeSpeed2DX_def : roeSpeed2DX m dV₁ dV₂ ρ = fun p ↦ (potentialCellFlux2DX m dV₁ dV₂ ρ
    (p.1 + 1, p.2) - potentialCellFlux2DX m dV₁ dV₂ ρ p) / (ρ (p.1 + 1, p.2) - ρ p) := rfl
@[simp, grind =] theorem roeSpeed2DX_apply (p : ZMod m × ZMod m) : roeSpeed2DX m dV₁ dV₂ ρ p =
    (potentialCellFlux2DX m dV₁ dV₂ ρ (p.1 + 1, p.2) - potentialCellFlux2DX m dV₁ dV₂ ρ p) /
      (ρ (p.1 + 1, p.2) - ρ p) := rfl
/-- Roe wave speed `A_{V, 2, (i, j + 1/2)}` across the upper Y-interface. -/
noncomputable def roeSpeed2DY (p : ZMod m × ZMod m) : ℝ :=
  (potentialCellFlux2DY m dV₁ dV₂ ρ (p.1, p.2 + 1) - potentialCellFlux2DY m dV₁ dV₂ ρ p) /
    (ρ (p.1, p.2 + 1) - ρ p)
theorem roeSpeed2DY_def : roeSpeed2DY m dV₁ dV₂ ρ = fun p ↦ (potentialCellFlux2DY m dV₁ dV₂ ρ
    (p.1, p.2 + 1) - potentialCellFlux2DY m dV₁ dV₂ ρ p) / (ρ (p.1, p.2 + 1) - ρ p) := rfl
@[simp, grind =] theorem roeSpeed2DY_apply (p : ZMod m × ZMod m) : roeSpeed2DY m dV₁ dV₂ ρ p =
    (potentialCellFlux2DY m dV₁ dV₂ ρ (p.1, p.2 + 1) - potentialCellFlux2DY m dV₁ dV₂ ρ p) /
      (ρ (p.1, p.2 + 1) - ρ p) := rfl
/-- Roe numerical potential flux `F_{V, 1, (i + 1/2, j)}` across the right X-interface. -/
noncomputable def potentialInterfaceFlux2DX (p : ZMod m × ZMod m) : ℝ :=
  if roeSpeed2DX m dV₁ dV₂ ρ p < 0 then potentialCellFlux2DX m dV₁ dV₂ ρ p
  else potentialCellFlux2DX m dV₁ dV₂ ρ (p.1 + 1, p.2)
theorem potentialInterfaceFlux2DX_def : potentialInterfaceFlux2DX m dV₁ dV₂ ρ = fun p ↦
    if roeSpeed2DX m dV₁ dV₂ ρ p < 0 then potentialCellFlux2DX m dV₁ dV₂ ρ p
    else potentialCellFlux2DX m dV₁ dV₂ ρ (p.1 + 1, p.2) := rfl
@[simp, grind =] theorem potentialInterfaceFlux2DX_apply (p : ZMod m × ZMod m) :
    potentialInterfaceFlux2DX m dV₁ dV₂ ρ p = if roeSpeed2DX m dV₁ dV₂ ρ p < 0 then
      potentialCellFlux2DX m dV₁ dV₂ ρ p else potentialCellFlux2DX m dV₁ dV₂ ρ (p.1 + 1, p.2) := rfl
/-- Roe numerical potential flux `F_{V, 2, (i, j + 1/2)}` across the upper Y-interface. -/
noncomputable def potentialInterfaceFlux2DY (p : ZMod m × ZMod m) : ℝ :=
  if roeSpeed2DY m dV₁ dV₂ ρ p < 0 then potentialCellFlux2DY m dV₁ dV₂ ρ p
  else potentialCellFlux2DY m dV₁ dV₂ ρ (p.1, p.2 + 1)
theorem potentialInterfaceFlux2DY_def : potentialInterfaceFlux2DY m dV₁ dV₂ ρ = fun p ↦
    if roeSpeed2DY m dV₁ dV₂ ρ p < 0 then potentialCellFlux2DY m dV₁ dV₂ ρ p
    else potentialCellFlux2DY m dV₁ dV₂ ρ (p.1, p.2 + 1) := rfl
@[simp, grind =] theorem potentialInterfaceFlux2DY_apply (p : ZMod m × ZMod m) :
    potentialInterfaceFlux2DY m dV₁ dV₂ ρ p = if roeSpeed2DY m dV₁ dV₂ ρ p < 0 then
      potentialCellFlux2DY m dV₁ dV₂ ρ p else potentialCellFlux2DY m dV₁ dV₂ ρ (p.1, p.2 + 1) := rfl
/-- Roe flux jump identity in the X-direction when adjacent densities are distinct. -/
theorem roeSpeed2DX_mul_sub {p : ZMod m × ZMod m} (hne : ρ (p.1 + 1, p.2) ≠ ρ p) :
    roeSpeed2DX m dV₁ dV₂ ρ p * (ρ (p.1 + 1, p.2) - ρ p) = potentialCellFlux2DX m dV₁ dV₂ ρ
      (p.1 + 1, p.2) - potentialCellFlux2DX m dV₁ dV₂ ρ p := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
/-- Roe flux jump identity in the Y-direction when adjacent densities are distinct. -/
theorem roeSpeed2DY_mul_sub {p : ZMod m × ZMod m} (hne : ρ (p.1, p.2 + 1) ≠ ρ p) :
    roeSpeed2DY m dV₁ dV₂ ρ p * (ρ (p.1, p.2 + 1) - ρ p) = potentialCellFlux2DY m dV₁ dV₂ ρ
      (p.1, p.2 + 1) - potentialCellFlux2DY m dV₁ dV₂ ρ p := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
/-- Across a non-flat X-interface (`ρ (p.1 + 1, p.2) ≠ ρ p`), `roeSpeed2DX` vanishes iff the
adjacent X-fluxes coincide. -/
theorem roeSpeed2DX_eq_zero_iff_of_ne {p : ZMod m × ZMod m} (hne : ρ (p.1 + 1, p.2) ≠ ρ p) :
    roeSpeed2DX m dV₁ dV₂ ρ p = 0 ↔
      potentialCellFlux2DX m dV₁ dV₂ ρ (p.1 + 1, p.2) = potentialCellFlux2DX m dV₁ dV₂ ρ p := by
  rw [roeSpeed2DX_apply, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hne), sub_eq_zero]
/-- Across a non-flat Y-interface (`ρ (p.1, p.2 + 1) ≠ ρ p`), `roeSpeed2DY` vanishes iff the
adjacent Y-fluxes coincide. -/
theorem roeSpeed2DY_eq_zero_iff_of_ne {p : ZMod m × ZMod m} (hne : ρ (p.1, p.2 + 1) ≠ ρ p) :
    roeSpeed2DY m dV₁ dV₂ ρ p = 0 ↔
      potentialCellFlux2DY m dV₁ dV₂ ρ (p.1, p.2 + 1) = potentialCellFlux2DY m dV₁ dV₂ ρ p := by
  rw [roeSpeed2DY_apply, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hne), sub_eq_zero]
/-- Sign characterization of `roeSpeed2DX` across a non-flat X-interface (`ρ (p.1 + 1, p.2) ≠ ρ p`).
-/
theorem roeSpeed2DX_lt_zero_iff {p : ZMod m × ZMod m} (hne : ρ (p.1 + 1, p.2) ≠ ρ p) :
    roeSpeed2DX m dV₁ dV₂ ρ p < 0 ↔ (potentialCellFlux2DX m dV₁ dV₂ ρ (p.1 + 1, p.2) -
      potentialCellFlux2DX m dV₁ dV₂ ρ p) * (ρ (p.1 + 1, p.2) - ρ p) < 0 := by
  have hne' : ρ (p.1 + 1, p.2) - ρ p ≠ 0 := sub_ne_zero.mpr hne
  have hsq : 0 < (ρ (p.1 + 1, p.2) - ρ p) ^ 2 := sq_pos_of_ne_zero hne'
  rw [roeSpeed2DX_apply, ← mul_lt_mul_iff_left₀ hsq, zero_mul, sq, ← mul_assoc,
    div_mul_cancel₀ _ hne']
/-- Sign characterization of `roeSpeed2DY` across a non-flat Y-interface (`ρ (p.1, p.2 + 1) ≠ ρ p`).
-/
theorem roeSpeed2DY_lt_zero_iff {p : ZMod m × ZMod m} (hne : ρ (p.1, p.2 + 1) ≠ ρ p) :
    roeSpeed2DY m dV₁ dV₂ ρ p < 0 ↔ (potentialCellFlux2DY m dV₁ dV₂ ρ (p.1, p.2 + 1) -
      potentialCellFlux2DY m dV₁ dV₂ ρ p) * (ρ (p.1, p.2 + 1) - ρ p) < 0 := by
  have hne' : ρ (p.1, p.2 + 1) - ρ p ≠ 0 := sub_ne_zero.mpr hne
  have hsq : 0 < (ρ (p.1, p.2 + 1) - ρ p) ^ 2 := sq_pos_of_ne_zero hne'
  rw [roeSpeed2DY_apply, ← mul_lt_mul_iff_left₀ hsq, zero_mul, sq, ← mul_assoc,
    div_mul_cancel₀ _ hne']
/-- Left-upwind X-flux selection when the X-flux and density jumps have opposite signs (which
automatically implies `ρ (p.1 + 1, p.2) ≠ ρ p`). -/
theorem potentialInterfaceFlux2DX_eq_left_of_neg {p : ZMod m × ZMod m}
    (hneg : (potentialCellFlux2DX m dV₁ dV₂ ρ (p.1 + 1, p.2) -
      potentialCellFlux2DX m dV₁ dV₂ ρ p) * (ρ (p.1 + 1, p.2) - ρ p) < 0) :
    potentialInterfaceFlux2DX m dV₁ dV₂ ρ p = potentialCellFlux2DX m dV₁ dV₂ ρ p := by
  have hne : ρ (p.1 + 1, p.2) ≠ ρ p := fun h ↦ by simp [h] at hneg
  simp only [potentialInterfaceFlux2DX_apply, (roeSpeed2DX_lt_zero_iff _ _ _ _ hne).mpr hneg,
    ↓reduceIte]
/-- Right-upwind X-flux selection across a non-flat X-interface (`ρ (p.1 + 1, p.2) ≠ ρ p`) when the
X-flux and density jumps have nonnegative product. -/
theorem potentialInterfaceFlux2DX_eq_right_of_nonneg {p : ZMod m × ZMod m}
    (hne : ρ (p.1 + 1, p.2) ≠ ρ p)
    (hnn : 0 ≤ (potentialCellFlux2DX m dV₁ dV₂ ρ (p.1 + 1, p.2) -
      potentialCellFlux2DX m dV₁ dV₂ ρ p) * (ρ (p.1 + 1, p.2) - ρ p)) :
    potentialInterfaceFlux2DX m dV₁ dV₂ ρ p = potentialCellFlux2DX m dV₁ dV₂ ρ (p.1 + 1, p.2) := by
  have hnot : ¬ roeSpeed2DX m dV₁ dV₂ ρ p < 0 := by
    rw [roeSpeed2DX_lt_zero_iff _ _ _ _ hne]; exact not_lt_of_ge hnn
  simp only [potentialInterfaceFlux2DX_apply, hnot, ↓reduceIte]
/-- Lower-upwind Y-flux selection when the Y-flux and density jumps have opposite signs (which
automatically implies `ρ (p.1, p.2 + 1) ≠ ρ p`). -/
theorem potentialInterfaceFlux2DY_eq_left_of_neg {p : ZMod m × ZMod m}
    (hneg : (potentialCellFlux2DY m dV₁ dV₂ ρ (p.1, p.2 + 1) -
      potentialCellFlux2DY m dV₁ dV₂ ρ p) * (ρ (p.1, p.2 + 1) - ρ p) < 0) :
    potentialInterfaceFlux2DY m dV₁ dV₂ ρ p = potentialCellFlux2DY m dV₁ dV₂ ρ p := by
  have hne : ρ (p.1, p.2 + 1) ≠ ρ p := fun h ↦ by simp [h] at hneg
  simp only [potentialInterfaceFlux2DY_apply, (roeSpeed2DY_lt_zero_iff _ _ _ _ hne).mpr hneg,
    ↓reduceIte]
/-- Upper-upwind Y-flux selection across a non-flat Y-interface (`ρ (p.1, p.2 + 1) ≠ ρ p`) when the
Y-flux and density jumps have nonnegative product. -/
theorem potentialInterfaceFlux2DY_eq_right_of_nonneg {p : ZMod m × ZMod m}
    (hne : ρ (p.1, p.2 + 1) ≠ ρ p)
    (hnn : 0 ≤ (potentialCellFlux2DY m dV₁ dV₂ ρ (p.1, p.2 + 1) -
      potentialCellFlux2DY m dV₁ dV₂ ρ p) * (ρ (p.1, p.2 + 1) - ρ p)) :
    potentialInterfaceFlux2DY m dV₁ dV₂ ρ p = potentialCellFlux2DY m dV₁ dV₂ ρ (p.1, p.2 + 1) := by
  have hnot : ¬ roeSpeed2DY m dV₁ dV₂ ρ p < 0 := by
    rw [roeSpeed2DY_lt_zero_iff _ _ _ _ hne]; exact not_lt_of_ge hnn
  simp only [potentialInterfaceFlux2DY_apply, hnot, ↓reduceIte]
/-- Zero-sum conservation of the horizontal Roe potential flux divergence on `ZMod m × ZMod m`. -/
theorem sum_potentialDiv2DX : ∑ p : ZMod m × ZMod m, (potentialInterfaceFlux2DX m dV₁ dV₂ ρ p -
    potentialInterfaceFlux2DX m dV₁ dV₂ ρ (p.1 - 1, p.2)) = 0 := sum_div_sub_shiftX _
/-- Zero-sum conservation of the vertical Roe potential flux divergence on `ZMod m × ZMod m`. -/
theorem sum_potentialDiv2DY : ∑ p : ZMod m × ZMod m, (potentialInterfaceFlux2DY m dV₁ dV₂ ρ p -
    potentialInterfaceFlux2DY m dV₁ dV₂ ρ (p.1, p.2 - 1)) = 0 := sum_div_sub_shiftY _
end
@[simp] theorem potentialInterfaceFlux2DX_zero_potential (m : ℕ) [NeZero m]
    (ρ : ZMod m × ZMod m → ℝ) : potentialInterfaceFlux2DX m 0 0 ρ = 0 := by
  ext p; simp [potentialInterfaceFlux2DX_apply]
@[simp] theorem potentialInterfaceFlux2DY_zero_potential (m : ℕ) [NeZero m]
    (ρ : ZMod m × ZMod m → ℝ) : potentialInterfaceFlux2DY m 0 0 ρ = 0 := by
  ext p; simp [potentialInterfaceFlux2DY_apply]
end RoeFlux2D

/-! ### 4. 2D Stochastic Fluxes, Semi-Discrete Drift, and SDE Divergence -/
section StochasticFlux2D
private lemma ramp_eq_zero_iff {x : ℝ} : max (0 : ℝ) (min x 1) = 0 ↔ x ≤ 0 := by
  simp only [max_eq_left_iff, min_le_iff]
  exact ⟨fun h ↦ h.elim id (fun h1 ↦ by linarith), fun hx ↦ Or.inl hx⟩
private lemma modArithMean_pair_nonneg {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    0 ≤ ((a + b) / 2) * max (0 : ℝ) (min (α * a) 1) * max (0 : ℝ) (min (α * b) 1) := by
  by_cases ha : a ≤ 0
  · simp [ramp_eq_zero_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα.le ha)]
  · by_cases hb : b ≤ 0
    · simp [ramp_eq_zero_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα.le hb)]
    · push Not at ha hb; exact mul_nonneg (mul_nonneg (by linarith) (le_max_left 0 _))
        (le_max_left 0 _)
private lemma modArithMean_pair_eq_zero_iff {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    ((a + b) / 2) * max (0 : ℝ) (min (α * a) 1) * max (0 : ℝ) (min (α * b) 1) = 0 ↔
      a ≤ 0 ∨ b ≤ 0 := by
  constructor
  · intro h; by_contra hpos; push Not at hpos
    have hramp : ∀ c : ℝ, 0 < c → 0 < max (0 : ℝ) (min (α * c) 1) := fun c hc ↦
      lt_max_of_lt_right (lt_min (mul_pos hα hc) one_pos)
    linarith [mul_pos (mul_pos (by linarith : 0 < (a + b) / 2) (hramp a hpos.1))
      (hramp b hpos.2)]
  · rintro (ha | hb)
    · simp [ramp_eq_zero_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα.le ha)]
    · simp [ramp_eq_zero_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα.le hb)]

section ModArithMean
variable {m : ℕ} (α : ℝ) (ρ : ZMod m × ZMod m → ℝ)
/-- Kim–Allen modified arithmetic mean across the right X-interface `(i + 1/2, j)`. -/
noncomputable def modArithMean2DX (p : ZMod m × ZMod m) : ℝ := ((ρ p + ρ (p.1 + 1, p.2)) / 2) *
  max (0 : ℝ) (min (α * ρ p) 1) * max (0 : ℝ) (min (α * ρ (p.1 + 1, p.2)) 1)
theorem modArithMean2DX_def : modArithMean2DX α ρ = fun p ↦ ((ρ p + ρ (p.1 + 1, p.2)) / 2) *
  max (0 : ℝ) (min (α * ρ p) 1) * max (0 : ℝ) (min (α * ρ (p.1 + 1, p.2)) 1) := rfl
@[simp, grind =] theorem modArithMean2DX_apply (p : ZMod m × ZMod m) : modArithMean2DX α ρ p =
  ((ρ p + ρ (p.1 + 1, p.2)) / 2) * max (0 : ℝ) (min (α * ρ p) 1) *
    max (0 : ℝ) (min (α * ρ (p.1 + 1, p.2)) 1) := rfl
/-- Kim–Allen modified arithmetic mean across the upper Y-interface `(i, j + 1/2)`. -/
noncomputable def modArithMean2DY (p : ZMod m × ZMod m) : ℝ := ((ρ p + ρ (p.1, p.2 + 1)) / 2) *
  max (0 : ℝ) (min (α * ρ p) 1) * max (0 : ℝ) (min (α * ρ (p.1, p.2 + 1)) 1)
theorem modArithMean2DY_def : modArithMean2DY α ρ = fun p ↦ ((ρ p + ρ (p.1, p.2 + 1)) / 2) *
  max (0 : ℝ) (min (α * ρ p) 1) * max (0 : ℝ) (min (α * ρ (p.1, p.2 + 1)) 1) := rfl
@[simp, grind =] theorem modArithMean2DY_apply (p : ZMod m × ZMod m) : modArithMean2DY α ρ p =
  ((ρ p + ρ (p.1, p.2 + 1)) / 2) * max (0 : ℝ) (min (α * ρ p) 1) *
    max (0 : ℝ) (min (α * ρ (p.1, p.2 + 1)) 1) := rfl
end ModArithMean

/-- Nonnegativity of the horizontal modified arithmetic mean `modArithMean2DX`
for `0 < α`. -/
theorem modArithMean2DX_nonneg {m : ℕ} {α : ℝ} (hα : 0 < α) (ρ : ZMod m × ZMod m → ℝ)
    (p : ZMod m × ZMod m) : 0 ≤ modArithMean2DX α ρ p :=
  modArithMean_pair_nonneg hα (ρ p) (ρ (p.1 + 1, p.2))
/-- Nonnegativity of the vertical modified arithmetic mean `modArithMean2DY`
for `0 < α`. -/
theorem modArithMean2DY_nonneg {m : ℕ} {α : ℝ} (hα : 0 < α) (ρ : ZMod m × ZMod m → ℝ)
    (p : ZMod m × ZMod m) : 0 ≤ modArithMean2DY α ρ p :=
  modArithMean_pair_nonneg hα (ρ p) (ρ (p.1, p.2 + 1))
theorem modArithMean2DX_eq_zero_iff {m : ℕ} {α : ℝ} (hα : 0 < α) (ρ : ZMod m × ZMod m → ℝ)
    (p : ZMod m × ZMod m) : modArithMean2DX α ρ p = 0 ↔ ρ p ≤ 0 ∨ ρ (p.1 + 1, p.2) ≤ 0 :=
  modArithMean_pair_eq_zero_iff hα (ρ p) (ρ (p.1 + 1, p.2))
theorem modArithMean2DY_eq_zero_iff {m : ℕ} {α : ℝ} (hα : 0 < α) (ρ : ZMod m × ZMod m → ℝ)
    (p : ZMod m × ZMod m) : modArithMean2DY α ρ p = 0 ↔ ρ p ≤ 0 ∨ ρ (p.1, p.2 + 1) ≤ 0 :=
  modArithMean_pair_eq_zero_iff hα (ρ p) (ρ (p.1, p.2 + 1))

section StochFluxCoeff
variable (m : ℕ) (α β N : ℝ) (ρ : ZMod m × ZMod m → ℝ)
/-- Stochastic flux amplitude `√(2 * Π̃_{1, (i + 1/2, j)} / (h^2 * β * N))` on X-interfaces. -/
noncomputable def stochFluxCoeff2DX (p : ZMod m × ZMod m) : ℝ :=
  Real.sqrt (2 * modArithMean2DX α ρ p / ((meshSize2D m) ^ 2 * β * N))
theorem stochFluxCoeff2DX_def : stochFluxCoeff2DX m α β N ρ = fun p ↦
    Real.sqrt (2 * modArithMean2DX α ρ p / ((meshSize2D m) ^ 2 * β * N)) := rfl
@[simp, grind =] theorem stochFluxCoeff2DX_apply (p : ZMod m × ZMod m) :
    stochFluxCoeff2DX m α β N ρ p =
      Real.sqrt (2 * modArithMean2DX α ρ p / ((meshSize2D m) ^ 2 * β * N)) := rfl
/-- Stochastic flux amplitude `√(2 * Π̃_{2, (i, j + 1/2)} / (h^2 * β * N))` on Y-interfaces. -/
noncomputable def stochFluxCoeff2DY (p : ZMod m × ZMod m) : ℝ :=
  Real.sqrt (2 * modArithMean2DY α ρ p / ((meshSize2D m) ^ 2 * β * N))
theorem stochFluxCoeff2DY_def : stochFluxCoeff2DY m α β N ρ = fun p ↦
    Real.sqrt (2 * modArithMean2DY α ρ p / ((meshSize2D m) ^ 2 * β * N)) := rfl
@[simp, grind =] theorem stochFluxCoeff2DY_apply (p : ZMod m × ZMod m) :
    stochFluxCoeff2DY m α β N ρ p =
      Real.sqrt (2 * modArithMean2DY α ρ p / ((meshSize2D m) ^ 2 * β * N)) := rfl
end StochFluxCoeff
private lemma sqrt_two_mul_div_eq_zero_iff {m : ℕ} [NeZero m] {β N x : ℝ}
    (hβ : 0 < β) (hN : 0 < N) (hx : 0 ≤ x) :
    Real.sqrt (2 * x / ((meshSize2D m) ^ 2 * β * N)) = 0 ↔ x = 0 := by
  have hden : 0 < (meshSize2D m) ^ 2 * β * N :=
    mul_pos (mul_pos (sq_pos_of_pos (meshSize2D_pos m)) hβ) hN
  rw [Real.sqrt_eq_zero (div_nonneg (mul_nonneg two_pos.le hx) hden.le), div_eq_zero_iff,
    mul_eq_zero, or_iff_left hden.ne', or_iff_right two_ne_zero]
theorem stochFluxCoeff2DX_eq_zero_iff (m : ℕ) [NeZero m] {α β N : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hN : 0 < N) (ρ : ZMod m × ZMod m → ℝ) (p : ZMod m × ZMod m) :
    stochFluxCoeff2DX m α β N ρ p = 0 ↔ ρ p ≤ 0 ∨ ρ (p.1 + 1, p.2) ≤ 0 := by
  rw [stochFluxCoeff2DX_apply, sqrt_two_mul_div_eq_zero_iff hβ hN (modArithMean2DX_nonneg hα ρ p),
    modArithMean2DX_eq_zero_iff hα]
theorem stochFluxCoeff2DY_eq_zero_iff (m : ℕ) [NeZero m] {α β N : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hN : 0 < N) (ρ : ZMod m × ZMod m → ℝ) (p : ZMod m × ZMod m) :
    stochFluxCoeff2DY m α β N ρ p = 0 ↔ ρ p ≤ 0 ∨ ρ (p.1, p.2 + 1) ≤ 0 := by
  rw [stochFluxCoeff2DY_apply, sqrt_two_mul_div_eq_zero_iff hβ hN (modArithMean2DY_nonneg hα ρ p),
    modArithMean2DY_eq_zero_iff hα]
section DriftDef
variable (m : ℕ) [NeZero m] (β : ℝ) (dV₁ dV₂ : ℝ × ℝ → ℝ × ℝ) (ρ : ZMod m × ZMod m → ℝ)
/-- Deterministic drift `μ(ρ)` of the 2D discretized Dean–Kawasaki SDE (`eqn: Dean discrete 2D`).
-/
noncomputable def dkDrift2D (p : ZMod m × ZMod m) : ℝ := (1 / (β * (meshSize2D m) ^ 2)) *
    (ρ (p.1 + 1, p.2) + ρ (p.1 - 1, p.2) + ρ (p.1, p.2 + 1) + ρ (p.1, p.2 - 1) - 4 * ρ p) +
  (1 / meshSize2D m) * (potentialInterfaceFlux2DX m dV₁ dV₂ ρ p - potentialInterfaceFlux2DX m dV₁
    dV₂ ρ (p.1 - 1, p.2)) + (1 / meshSize2D m) * (potentialInterfaceFlux2DY m dV₁ dV₂ ρ p -
    potentialInterfaceFlux2DY m dV₁ dV₂ ρ (p.1, p.2 - 1))
theorem dkDrift2D_def : dkDrift2D m β dV₁ dV₂ ρ = fun p ↦ (1 / (β * (meshSize2D m) ^ 2)) *
    (ρ (p.1 + 1, p.2) + ρ (p.1 - 1, p.2) + ρ (p.1, p.2 + 1) + ρ (p.1, p.2 - 1) - 4 * ρ p) +
  (1 / meshSize2D m) * (potentialInterfaceFlux2DX m dV₁ dV₂ ρ p - potentialInterfaceFlux2DX m dV₁
    dV₂ ρ (p.1 - 1, p.2)) + (1 / meshSize2D m) * (potentialInterfaceFlux2DY m dV₁ dV₂ ρ p -
    potentialInterfaceFlux2DY m dV₁ dV₂ ρ (p.1, p.2 - 1)) := rfl
@[simp, grind =] theorem dkDrift2D_apply (p : ZMod m × ZMod m) : dkDrift2D m β dV₁ dV₂ ρ p =
    (1 / (β * (meshSize2D m) ^ 2)) * (ρ (p.1 + 1, p.2) + ρ (p.1 - 1, p.2) + ρ (p.1, p.2 + 1) +
      ρ (p.1, p.2 - 1) - 4 * ρ p) + (1 / meshSize2D m) * (potentialInterfaceFlux2DX m dV₁ dV₂ ρ p -
      potentialInterfaceFlux2DX m dV₁ dV₂ ρ (p.1 - 1, p.2)) + (1 / meshSize2D m) *
      (potentialInterfaceFlux2DY m dV₁ dV₂ ρ p -
        potentialInterfaceFlux2DY m dV₁ dV₂ ρ (p.1, p.2 - 1)) := rfl
/-- **Exact 2D mass conservation for deterministic drift**: `∑ p, dkDrift2D m β dV₁ dV₂ ρ p = 0`.
-/
theorem sum_dkDrift2D : ∑ p : ZMod m × ZMod m, dkDrift2D m β dV₁ dV₂ ρ p = 0 := by
  simp only [dkDrift2D_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_potentialDiv2DX, sum_potentialDiv2DY, mul_zero, add_zero]
  have hs1 : ∑ p : ZMod m × ZMod m, ρ (p.1 - 1, p.2) = ∑ p : ZMod m × ZMod m, ρ p := by
    simpa [sub_eq_add_neg] using sum_shift_fst (-1 : ZMod m) ρ
  have hs2 : ∑ p : ZMod m × ZMod m, ρ (p.1, p.2 - 1) = ∑ p : ZMod m × ZMod m, ρ p := by
    simpa [sub_eq_add_neg] using sum_shift_snd (-1 : ZMod m) ρ
  rw [show ∑ p : ZMod m × ZMod m, (ρ (p.1 + 1, p.2) + ρ (p.1 - 1, p.2) + ρ (p.1, p.2 + 1) +
    ρ (p.1, p.2 - 1) - 4 * ρ p) = 0 from by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_shift_fst 1 ρ,
      sum_shift_snd 1 ρ, hs1, hs2, ← Finset.mul_sum]; ring, mul_zero]
end DriftDef
section StochDivDef
variable (m : ℕ) (α β N : ℝ) (ρ W₁ W₂ : ZMod m × ZMod m → ℝ)
/-- Stochastic divergence `(1/h)(F_{s,1,+} - F_{s,1,-}) + (1/h)(F_{s,2,+} - F_{s,2,-})`
of `eqn: Dean discrete 2D` evaluated at interface noise vectors `W₁, W₂`. -/
noncomputable def dkStochDiv2D (p : ZMod m × ZMod m) : ℝ :=
  (1 / meshSize2D m) * (stochFluxCoeff2DX m α β N ρ p * W₁ p -
      stochFluxCoeff2DX m α β N ρ (p.1 - 1, p.2) * W₁ (p.1 - 1, p.2)) +
    (1 / meshSize2D m) * (stochFluxCoeff2DY m α β N ρ p * W₂ p -
      stochFluxCoeff2DY m α β N ρ (p.1, p.2 - 1) * W₂ (p.1, p.2 - 1))
theorem dkStochDiv2D_def : dkStochDiv2D m α β N ρ W₁ W₂ = fun p ↦ (1 / meshSize2D m) *
    (stochFluxCoeff2DX m α β N ρ p * W₁ p - stochFluxCoeff2DX m α β N ρ (p.1 - 1, p.2) * W₁
      (p.1 - 1, p.2)) + (1 / meshSize2D m) * (stochFluxCoeff2DY m α β N ρ p * W₂ p -
      stochFluxCoeff2DY m α β N ρ (p.1, p.2 - 1) * W₂ (p.1, p.2 - 1)) := rfl
@[simp, grind =] theorem dkStochDiv2D_apply (p : ZMod m × ZMod m) :
    dkStochDiv2D m α β N ρ W₁ W₂ p = (1 / meshSize2D m) * (stochFluxCoeff2DX m α β N ρ p * W₁ p -
      stochFluxCoeff2DX m α β N ρ (p.1 - 1, p.2) * W₁ (p.1 - 1, p.2)) + (1 / meshSize2D m) *
      (stochFluxCoeff2DY m α β N ρ p * W₂ p -
        stochFluxCoeff2DY m α β N ρ (p.1, p.2 - 1) * W₂ (p.1, p.2 - 1)) := rfl
end StochDivDef
/-- Zero-sum conservation of the 2D discrete stochastic flux divergence `dkStochDiv2D`. -/
theorem sum_dkStochDiv2D (m : ℕ) [NeZero m] (α β N : ℝ) (ρ W₁ W₂ : ZMod m × ZMod m → ℝ) :
    ∑ p : ZMod m × ZMod m, dkStochDiv2D m α β N ρ W₁ W₂ p = 0 := by
  simp only [dkStochDiv2D_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_div_sub_shiftX, sum_div_sub_shiftY, mul_zero, add_zero]
/-- Reduction of `dkDrift2D` to the 2D discrete Laplacian when `dV₁ = 0` and
`dV₂ = 0`. -/
theorem dkDrift2D_zero_potential_eq_laplacian (m : ℕ) [NeZero m] (β : ℝ)
    (ρ : ZMod m × ZMod m → ℝ) (p : ZMod m × ZMod m) :
    dkDrift2D m β 0 0 ρ p = -(1 / (β * (meshSize2D m) ^ 2)) * (periodicLaplacian2D m *ᵥ ρ) p := by
  simp only [dkDrift2D_apply, potentialInterfaceFlux2DX_zero_potential,
    potentialInterfaceFlux2DY_zero_potential, Pi.zero_apply, sub_zero, mul_zero, add_zero,
    periodicLaplacian2D_mulVec]; ring
/-- **Zero-potential boundary-inward drift property**: when `dV₁ = 0`, `dV₂ = 0`, `0 < β`,
`∀ p, 0 ≤ ρ p`, and `ρ p₀ = 0`, we have `0 ≤ dkDrift2D m β 0 0 ρ p₀`. -/
theorem dkDrift2D_nonneg_of_zero_of_zero_potential (m : ℕ) [NeZero m] {β : ℝ} (hβ : 0 < β)
    {ρ : ZMod m × ZMod m → ℝ} (hnn : ∀ p, 0 ≤ ρ p) {p₀ : ZMod m × ZMod m} (hp₀ : ρ p₀ = 0) :
    0 ≤ dkDrift2D m β 0 0 ρ p₀ := by
  simp only [dkDrift2D_apply, potentialInterfaceFlux2DX_zero_potential,
    potentialInterfaceFlux2DY_zero_potential, Pi.zero_apply, sub_zero, mul_zero, add_zero, hp₀]
  exact mul_nonneg (by positivity) (by
    linarith [hnn (p₀.1 + 1, p₀.2), hnn (p₀.1 - 1, p₀.2),
      hnn (p₀.1, p₀.2 + 1), hnn (p₀.1, p₀.2 - 1)])
/-- **Boundary vanishing of stochastic divergence**: whenever `ρ p₀ = 0`,
`dkStochDiv2D m α β N ρ W₁ W₂ p₀ = 0`. -/
theorem dkStochDiv2D_eq_zero_of_zero (m : ℕ) (α β N : ℝ)
    (ρ W₁ W₂ : ZMod m × ZMod m → ℝ) {p₀ : ZMod m × ZMod m} (hp₀ : ρ p₀ = 0) :
    dkStochDiv2D m α β N ρ W₁ W₂ p₀ = 0 := by
  rw [dkStochDiv2D_apply, stochFluxCoeff2DX_apply, stochFluxCoeff2DX_apply,
    stochFluxCoeff2DY_apply, stochFluxCoeff2DY_apply,
    show modArithMean2DX α ρ p₀ = 0 by simp [modArithMean2DX_apply, hp₀],
    show modArithMean2DX α ρ (p₀.1 - 1, p₀.2) = 0 by
      simp [modArithMean2DX_apply, sub_add_cancel, hp₀],
    show modArithMean2DY α ρ p₀ = 0 by simp [modArithMean2DY_apply, hp₀],
    show modArithMean2DY α ρ (p₀.1, p₀.2 - 1) = 0 by
      simp [modArithMean2DY_apply, sub_add_cancel, hp₀]]; simp

/-- Diffusion matrix `σ(ρ)` of the semi-discrete 2D Dean–Kawasaki SDE mapping directional face
noises `Sum.elim W₁ W₂ : (ZMod m × ZMod m) ⊕ (ZMod m × ZMod m) → ℝ` to `dkStochDiv2D`. -/
noncomputable def dkDiffusionMatrix2D (m : ℕ) (α β N : ℝ)
    (ρ : ZMod m × ZMod m → ℝ) :
    Matrix (ZMod m × ZMod m) ((ZMod m × ZMod m) ⊕ (ZMod m × ZMod m)) ℝ :=
  Matrix.of fun p e ↦ match e with
    | Sum.inl q =>
        (1 / meshSize2D m) *
          ((if q = p then stochFluxCoeff2DX m α β N ρ p else 0) -
            (if q = (p.1 - 1, p.2) then stochFluxCoeff2DX m α β N ρ (p.1 - 1, p.2) else 0))
    | Sum.inr q =>
        (1 / meshSize2D m) *
          ((if q = p then stochFluxCoeff2DY m α β N ρ p else 0) -
            (if q = (p.1, p.2 - 1) then stochFluxCoeff2DY m α β N ρ (p.1, p.2 - 1) else 0))

theorem dkDiffusionMatrix2D_def (m : ℕ) (α β N : ℝ) (ρ : ZMod m × ZMod m → ℝ) :
    dkDiffusionMatrix2D m α β N ρ = Matrix.of fun p e ↦ match e with
      | Sum.inl q =>
          (1 / meshSize2D m) *
            ((if q = p then stochFluxCoeff2DX m α β N ρ p else 0) -
              (if q = (p.1 - 1, p.2) then stochFluxCoeff2DX m α β N ρ (p.1 - 1, p.2) else 0))
      | Sum.inr q =>
          (1 / meshSize2D m) *
            ((if q = p then stochFluxCoeff2DY m α β N ρ p else 0) -
              (if q = (p.1, p.2 - 1) then stochFluxCoeff2DY m α β N ρ (p.1, p.2 - 1) else 0)) :=
  rfl

/-- Exact matrix-vector action of `dkDiffusionMatrix2D`:
`(σ(ρ) *ᵥ Sum.elim W₁ W₂) p = dkStochDiv2D m α β N ρ W₁ W₂ p`. -/
theorem dkDiffusionMatrix2D_mulVec (m : ℕ) [NeZero m] (α β N : ℝ)
    (ρ W₁ W₂ : ZMod m × ZMod m → ℝ) (p : ZMod m × ZMod m) :
    (dkDiffusionMatrix2D m α β N ρ *ᵥ Sum.elim W₁ W₂) p = dkStochDiv2D m α β N ρ W₁ W₂ p := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, dkDiffusionMatrix2D_def,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    dkStochDiv2D_apply]

/-- Exact total-mass conservation of `dkDiffusionMatrix2D *ᵥ w` for every noise vector `w`. -/
theorem sum_dkDiffusionMatrix2D_mulVec (m : ℕ) [NeZero m] (α β N : ℝ)
    (ρ : ZMod m × ZMod m → ℝ) (w : (ZMod m × ZMod m) ⊕ (ZMod m × ZMod m) → ℝ) :
    ∑ p : ZMod m × ZMod m, (dkDiffusionMatrix2D m α β N ρ *ᵥ w) p = 0 := by
  have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    ext e; cases e <;> rfl
  rw [hw]
  simp_rw [dkDiffusionMatrix2D_mulVec]
  exact sum_dkStochDiv2D m α β N ρ (w ∘ Sum.inl) (w ∘ Sum.inr)

/-- Every column of `dkDiffusionMatrix2D` sums to zero (`σ(ρ)ᵀ *ᵥ 1 = 0`). -/
theorem dkDiffusionMatrix2D_transpose_mulVec_one (m : ℕ) [NeZero m] (α β N : ℝ)
    (ρ : ZMod m × ZMod m → ℝ) : (dkDiffusionMatrix2D m α β N ρ)ᵀ *ᵥ 1 = 0 := by
  ext e
  have h0 := sum_dkDiffusionMatrix2D_mulVec m α β N ρ (Pi.single e 1)
  have hcol :
      ∑ p : ZMod m × ZMod m, (dkDiffusionMatrix2D m α β N ρ *ᵥ Pi.single e 1) p =
        ((dkDiffusionMatrix2D m α β N ρ)ᵀ *ᵥ 1) e := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one,
      Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← hcol, h0, Pi.zero_apply]

/-- Fokker–Planck diffusion tensor `Σ(ρ) = σ(ρ) σ(ρ)ᵀ` of the semi-discrete 2D Dean–Kawasaki
model. -/
noncomputable def dkDiffusionTensor2D (m : ℕ) [NeZero m] (α β N : ℝ)
    (ρ : ZMod m × ZMod m → ℝ) : Matrix (ZMod m × ZMod m) (ZMod m × ZMod m) ℝ :=
  dkDiffusionMatrix2D m α β N ρ * (dkDiffusionMatrix2D m α β N ρ)ᵀ

theorem dkDiffusionTensor2D_def (m : ℕ) [NeZero m] (α β N : ℝ) (ρ : ZMod m × ZMod m → ℝ) :
    dkDiffusionTensor2D m α β N ρ =
      dkDiffusionMatrix2D m α β N ρ * (dkDiffusionMatrix2D m α β N ρ)ᵀ := rfl

/-- Symmetry of the 2D Fokker–Planck diffusion tensor `dkDiffusionTensor2D`. -/
theorem isSymm_dkDiffusionTensor2D (m : ℕ) [NeZero m] (α β N : ℝ) (ρ : ZMod m × ZMod m → ℝ) :
    (dkDiffusionTensor2D m α β N ρ).IsSymm := by
  rw [dkDiffusionTensor2D_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of the 2D Fokker–Planck diffusion tensor `dkDiffusionTensor2D`. -/
theorem posSemidef_dkDiffusionTensor2D (m : ℕ) [NeZero m] (α β N : ℝ) (ρ : ZMod m × ZMod m → ℝ) :
    (dkDiffusionTensor2D m α β N ρ).PosSemidef := by
  rw [dkDiffusionTensor2D_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (dkDiffusionMatrix2D m α β N ρ)

/-- Constant vectors lie in the kernel of `dkDiffusionTensor2D` (reflecting exact total-mass
conservation in the 2D Fokker–Planck equation). -/
theorem dkDiffusionTensor2D_mulVec_const (m : ℕ) [NeZero m] (α β N : ℝ)
    (ρ : ZMod m × ZMod m → ℝ) (c : ℝ) :
    dkDiffusionTensor2D m α β N ρ *ᵥ (fun _ ↦ c) = 0 := by
  rw [dkDiffusionTensor2D_def, show (fun _ : ZMod m × ZMod m ↦ c) = c • 1 by ext; simp,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, dkDiffusionMatrix2D_transpose_mulVec_one,
    smul_zero, Matrix.mulVec_zero]

end StochasticFlux2D

/-! ### 5. 2D Semi-Implicit Euler–Maruyama Scheme and Cell-Mass Simplex Scaling -/
section EulerMaruyama2D
/-- Implicit diffusion matrix `I + (δt / (β * h^2)) • L_2D`. -/
noncomputable def implicitDiffMatrix2D (m : ℕ) [NeZero m] (β δt : ℝ) :
    Matrix (ZMod m × ZMod m) (ZMod m × ZMod m) ℝ :=
  1 + (δt / (β * (meshSize2D m) ^ 2)) • periodicLaplacian2D m
theorem implicitDiffMatrix2D_def (m : ℕ) [NeZero m] (β δt : ℝ) : implicitDiffMatrix2D m β δt =
    1 + (δt / (β * (meshSize2D m) ^ 2)) • periodicLaplacian2D m := rfl
@[simp, grind =] theorem implicitDiffMatrix2D_apply (m : ℕ) [NeZero m] (β δt : ℝ)
    (p q : ZMod m × ZMod m) : implicitDiffMatrix2D m β δt p q =
      (if p = q then 1 else 0) + (δt / (β * (meshSize2D m) ^ 2)) * periodicLaplacian2D m p q := by
  rw [implicitDiffMatrix2D_def, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

section ImplicitMatrixProps
variable (m : ℕ) [NeZero m]
/-- Symmetry of the 2D semi-implicit diffusion matrix `implicitDiffMatrix2D m β δt`.
-/
theorem isSymm_implicitDiffMatrix2D (β δt : ℝ) : (implicitDiffMatrix2D m β δt).IsSymm :=
  Matrix.isSymm_one.add ((isSymm_periodicLaplacian2D m).smul _)
/-- Z-matrix property of `implicitDiffMatrix2D m β δt` for `0 < β` and `0 ≤ δt`. -/
theorem isZMatrix_implicitDiffMatrix2D {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt) :
    (implicitDiffMatrix2D m β δt).IsZMatrix := (Matrix.isZMatrix_diagonal (fun _ ↦ (1 : ℝ))).add
  ((isZMatrix_periodicLaplacian2D m).smul_of_nonneg (div_nonneg hδt (mul_nonneg hβ.le
    (sq_nonneg _))))
/-- Positive definiteness of `implicitDiffMatrix2D m β δt` for `0 < β` and
`0 ≤ δt`. -/
theorem posDef_implicitDiffMatrix2D {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt) :
    (implicitDiffMatrix2D m β δt).PosDef := Matrix.PosDef.one.add_posSemidef
  ((posSemidef_periodicLaplacian2D m).smul (div_nonneg hδt (mul_nonneg hβ.le (sq_nonneg _))))
/-- Stieltjes M-matrix property of `implicitDiffMatrix2D m β δt` for `0 < β` and `0 ≤ δt`. -/
theorem isStieltjes_implicitDiffMatrix2D {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt) :
    (implicitDiffMatrix2D m β δt).IsStieltjes := Matrix.isStieltjes_iff_posDef.mpr
  ⟨isZMatrix_implicitDiffMatrix2D m hβ hδt, posDef_implicitDiffMatrix2D m hβ hδt⟩
/-- Invertibility (`IsUnit`) of `implicitDiffMatrix2D m β δt` for `0 < β` and
`0 ≤ δt`. -/
theorem isUnit_implicitDiffMatrix2D {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt) :
    IsUnit (implicitDiffMatrix2D m β δt) := (isStieltjes_implicitDiffMatrix2D m hβ hδt).isUnit
@[simp] theorem implicitDiffMatrix2D_mulVec_one (β δt : ℝ) :
    implicitDiffMatrix2D m β δt *ᵥ 1 = 1 := by
  rw [implicitDiffMatrix2D_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  change 1 + (δt / (β * (meshSize2D m) ^ 2)) • (periodicLaplacian2D m *ᵥ fun _ ↦ (1 : ℝ)) = 1
  rw [periodicLaplacian2D_mulVec_const, smul_zero, add_zero]
@[simp] theorem one_vecMul_implicitDiffMatrix2D (β δt : ℝ) :
    1 ᵥ* implicitDiffMatrix2D m β δt = 1 := by
  rw [← Matrix.mulVec_transpose, (isSymm_implicitDiffMatrix2D m β δt).eq,
    implicitDiffMatrix2D_mulVec_one]
/-- Column-sum preservation under multiplication by `implicitDiffMatrix2D m β δt`. -/
theorem sum_implicitDiffMatrix2D_mulVec (β δt : ℝ) (ρ : ZMod m × ZMod m → ℝ) :
    ∑ p : ZMod m × ZMod m, (implicitDiffMatrix2D m β δt *ᵥ ρ) p = ∑ p : ZMod m × ZMod m, ρ p := by
  rw [implicitDiffMatrix2D_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_periodicLaplacian2D_mulVec, mul_zero, add_zero]
/-- Entrywise nonnegativity of the inverse `(implicitDiffMatrix2D m β δt)⁻¹` for `0 < β` and
`0 ≤ δt`. -/
theorem inv_implicitDiffMatrix2D_nonneg {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt)
    (p q : ZMod m × ZMod m) : 0 ≤ (implicitDiffMatrix2D m β δt)⁻¹ p q :=
  (isStieltjes_implicitDiffMatrix2D m hβ hδt).inv_apply_nonneg p q
@[simp] theorem inv_implicitDiffMatrix2D_mulVec_one {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt) :
    (implicitDiffMatrix2D m β δt)⁻¹ *ᵥ 1 = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_implicitDiffMatrix2D m hβ hδt)
  calc (implicitDiffMatrix2D m β δt)⁻¹ *ᵥ 1
      = ((implicitDiffMatrix2D m β δt)⁻¹ * implicitDiffMatrix2D m β δt) *ᵥ 1 := by
          rw [← Matrix.mulVec_mulVec, implicitDiffMatrix2D_mulVec_one]
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
@[simp] theorem one_vecMul_inv_implicitDiffMatrix2D {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt) :
    1 ᵥ* (implicitDiffMatrix2D m β δt)⁻¹ = 1 := by
  rw [← Matrix.mulVec_transpose, (isStieltjes_implicitDiffMatrix2D m hβ hδt).isSymm_inv.eq,
    inv_implicitDiffMatrix2D_mulVec_one m hβ hδt]
/-- Total-sum preservation under multiplication by `(implicitDiffMatrix2D m β δt)⁻¹`. -/
theorem sum_inv_implicitDiffMatrix2D_mulVec {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt)
    (b : ZMod m × ZMod m → ℝ) :
    ∑ p : ZMod m × ZMod m, ((implicitDiffMatrix2D m β δt)⁻¹ *ᵥ b) p = ∑ p, b p := by
  simpa [dotProduct] using show dotProduct 1 ((implicitDiffMatrix2D m β δt)⁻¹ *ᵥ b) =
    dotProduct 1 b by rw [Matrix.dotProduct_mulVec, one_vecMul_inv_implicitDiffMatrix2D m hβ hδt]
/-- Inverse-positivity (`A *ᵥ x ≥ 0 → x ≥ 0`) of `implicitDiffMatrix2D m β δt`. -/
theorem nonneg_of_implicitDiffMatrix2D_mulVec_nonneg {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt)
    {x : ZMod m × ZMod m → ℝ} (hx : 0 ≤ implicitDiffMatrix2D m β δt *ᵥ x) : 0 ≤ x :=
  (isStieltjes_implicitDiffMatrix2D m hβ hδt).nonneg_of_mulVec_nonneg hx
/-- Discrete maximum principle: if `A *ᵥ x = b` and `∀ q, c ≤ b q ≤ C`, then `∀ p, c ≤ x p ≤ C`.
-/
theorem bounds_of_implicitDiffMatrix2D_mulVec_eq {β δt : ℝ} (hβ : 0 < β) (hδt : 0 ≤ δt)
    {x b : ZMod m × ZMod m → ℝ} (hsys : implicitDiffMatrix2D m β δt *ᵥ x = b) {c C : ℝ}
    (hb : ∀ q, c ≤ b q ∧ b q ≤ C) (p : ZMod m × ZMod m) : c ≤ x p ∧ x p ≤ C := by
  have hconst : ∀ k : ℝ, implicitDiffMatrix2D m β δt *ᵥ (fun _ ↦ k) = fun _ ↦ k := fun k ↦ by
    rw [show (fun _ : ZMod m × ZMod m ↦ k) = k • 1 by ext; simp, Matrix.mulVec_smul,
      implicitDiffMatrix2D_mulVec_one]
  have hlo : 0 ≤ implicitDiffMatrix2D m β δt *ᵥ (x - fun _ ↦ c) := by
    rw [Matrix.mulVec_sub, hsys, hconst c]; exact fun q ↦ sub_nonneg.mpr (hb q).1
  have hhi : 0 ≤ implicitDiffMatrix2D m β δt *ᵥ ((fun _ ↦ C) - x) := by
    rw [Matrix.mulVec_sub, hsys, hconst C]; exact fun q ↦ sub_nonneg.mpr (hb q).2
  exact ⟨sub_nonneg.mp (by simpa using nonneg_of_implicitDiffMatrix2D_mulVec_nonneg m hβ hδt hlo p),
    sub_nonneg.mp (by simpa using nonneg_of_implicitDiffMatrix2D_mulVec_nonneg m hβ hδt hhi p)⟩
/-- `implicitDiffMatrix2D m β δt` is block-irreducible whenever `0 < β`, `0 < δt`. -/
theorem isBlockIrreducible_implicitDiffMatrix2D {β δt : ℝ} (hβ : 0 < β) (hδt : 0 < δt) :
    (implicitDiffMatrix2D m β δt).IsBlockIrreducible := by
  rw [Matrix.isBlockIrreducible_iff]; refine ⟨⟨(0, 0)⟩, fun ⟨s, ⟨q₀, hq₀⟩, hs_ne, hzero⟩ ↦ ?_⟩
  by_cases hm1 : m = 1
  · subst hm1; apply hs_ne; ext p; simp [Subsingleton.elim p q₀, hq₀]
  · have h1ne0 : (1 : ZMod m) ≠ 0 := fun h10 ↦
      hm1 (Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h10)))
    have hne1 : ∀ u : ZMod m, u + 1 ≠ u := fun u h ↦ h1ne0 (by simpa using congrArg (· - u) h)
    have hc : 0 < δt / (β * (meshSize2D m) ^ 2) :=
      div_pos hδt (mul_pos hβ (sq_pos_of_pos (meshSize2D_pos m)))
    have hL_le : ∀ u : ZMod m, Matrix.periodicLaplacian m (u + 1) u ≤ -1 := fun u ↦ by
      rw [Matrix.periodicLaplacian_apply, ite_eq_right (hne1 u).symm,
        ite_eq_left (by ring : u = u + 1 - 1)]; split_ifs <;> norm_num
    have hAx : ∀ q : ZMod m × ZMod m, implicitDiffMatrix2D m β δt (q.1 + 1, q.2) q ≠ 0 := fun q ↦ by
      have hne : (q.1 + 1, q.2) ≠ q := fun h ↦ hne1 q.1 (congrArg Prod.fst h)
      rw [implicitDiffMatrix2D_apply, ite_eq_right hne, zero_add, periodicLaplacian2D_apply,
        ite_eq_left rfl, ite_eq_right (hne1 q.1), add_zero]
      exact (mul_neg_of_pos_of_neg hc (by linarith [hL_le q.1])).ne
    have hAy : ∀ q : ZMod m × ZMod m, implicitDiffMatrix2D m β δt (q.1, q.2 + 1) q ≠ 0 := fun q ↦ by
      have hne : (q.1, q.2 + 1) ≠ q := fun h ↦ hne1 q.2 (congrArg Prod.snd h)
      rw [implicitDiffMatrix2D_apply, ite_eq_right hne, zero_add, periodicLaplacian2D_apply,
        ite_eq_right (hne1 q.2), zero_add, ite_eq_left rfl]
      exact (mul_neg_of_pos_of_neg hc (by linarith [hL_le q.2])).ne
    have hnatX : ∀ a : ℕ, (q₀.1 + (a : ZMod m), q₀.2) ∈ s := fun a ↦ by
      induction a with | zero => simpa using hq₀ | succ a ih =>
        push_cast; rw [← add_assoc]; by_contra hn
        exact hAx (q₀.1 + ↑a, q₀.2) (hzero (q₀.1 + ↑a + 1, q₀.2) hn (q₀.1 + ↑a, q₀.2) ih)
    have hnatXY : ∀ a b : ℕ, (q₀.1 + (a : ZMod m), q₀.2 + (b : ZMod m)) ∈ s := fun a b ↦ by
      induction b with | zero => simpa using hnatX a | succ b ih =>
        push_cast; rw [← add_assoc]; by_contra hn
        exact hAy (q₀.1 + ↑a, q₀.2 + ↑b)
          (hzero (q₀.1 + ↑a, q₀.2 + ↑b + 1) hn (q₀.1 + ↑a, q₀.2 + ↑b) ih)
    apply hs_ne; ext r; simp only [Finset.mem_univ, iff_true]
    simpa [ZMod.natCast_zmod_val, add_sub_cancel] using hnatXY (r.1 - q₀.1).val (r.2 - q₀.2).val
/-- **Strict inverse positivity**: when `0 < β` and `0 < δt`, every entry of
`(implicitDiffMatrix2D m β δt)⁻¹` is strictly positive. -/
theorem inv_implicitDiffMatrix2D_pos {β δt : ℝ} (hβ : 0 < β) (hδt : 0 < δt)
    (p q : ZMod m × ZMod m) : 0 < (implicitDiffMatrix2D m β δt)⁻¹ p q := by
  let A := implicitDiffMatrix2D m β δt; let c := δt / (β * (meshSize2D m) ^ 2); let α := 1 + 5 * c
  have hc : 0 < c := div_pos hδt (mul_pos hβ (sq_pos_of_pos (meshSize2D_pos m)))
  have hdiag_lt : ∀ r : ZMod m × ZMod m, A r r < α := fun r ↦ by
    have hL_le : ∀ u : ZMod m, Matrix.periodicLaplacian m u u ≤ 2 := fun u ↦ by
      rw [Matrix.periodicLaplacian_apply, ite_eq_left rfl]; split_ifs <;> norm_num
    rw [show A r r = 1 + c * (Matrix.periodicLaplacian m r.1 r.1 +
      Matrix.periodicLaplacian m r.2 r.2) by simp [A, c, implicitDiffMatrix2D_apply]]
    nlinarith [hL_le r.1, hL_le r.2]
  let N := α • (1 : Matrix (ZMod m × ZMod m) (ZMod m × ZMod m) ℝ) - A
  have hNirr : N.IsIrreducible :=
    (isBlockIrreducible_implicitDiffMatrix2D m hβ hδt).isIrreducible_smul_one_sub
      (isZMatrix_implicitDiffMatrix2D m hβ hδt.le) hdiag_lt
  have hN1 : N *ᵥ 1 = (α - 1) • 1 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      implicitDiffMatrix2D_mulVec_one, sub_smul, one_smul]
  have hρ : Matrix.perronRoot N = α - 1 := Matrix.perronRoot_eq_of_isIrreducible_mulVec hNirr
    (by dsimp [α]; linarith) (fun _ ↦ one_pos) hN1
  have hpos := Matrix.inv_smul_one_sub_pos_of_isIrreducible hNirr
    (show Matrix.perronRoot N < α by rw [hρ]; linarith) p q
  rwa [← (show A = α • 1 - N by simp [N])] at hpos
/-- Strict entrywise positivity of `(implicitDiffMatrix2D m β δt)⁻¹ *ᵥ b` for any nonzero
nonnegative right-hand side `b` when `0 < β` and `0 < δt`. -/
theorem pos_of_implicitDiffMatrix2D_inv_mulVec {β δt : ℝ} (hβ : 0 < β) (hδt : 0 < δt)
    {b : ZMod m × ZMod m → ℝ} (hb0 : 0 ≤ b) (hbne : b ≠ 0) (p : ZMod m × ZMod m) :
    0 < ((implicitDiffMatrix2D m β δt)⁻¹ *ᵥ b) p := by
  obtain ⟨q, hqb⟩ := Function.ne_iff.mp hbne
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_pos'
    (fun r _ ↦ mul_nonneg (inv_implicitDiffMatrix2D_nonneg m hβ hδt.le p r) (hb0 r))
    ⟨q, Finset.mem_univ q, mul_pos (inv_implicitDiffMatrix2D_pos m hβ hδt p q)
      (lt_of_le_of_ne (hb0 q) hqb.symm)⟩
end ImplicitMatrixProps

section EulerStepDefs
variable (m : ℕ) [NeZero m] (α β N δt : ℝ) (dV₁ dV₂ : ℝ × ℝ → ℝ × ℝ)
  (ρ W₁ W₂ : ZMod m × ZMod m → ℝ)
/-- Explicit right-hand side of one 2D semi-implicit Euler–Maruyama step before inverting
`implicitDiffMatrix2D`, given raw noise fields `W₁, W₂`. -/
noncomputable def eulerMaruyamaRhs2D : ZMod m × ZMod m → ℝ :=
  ρ + δt • (fun p ↦ (1 / meshSize2D m) * (potentialInterfaceFlux2DX m dV₁ dV₂ ρ p -
    potentialInterfaceFlux2DX m dV₁ dV₂ ρ (p.1 - 1, p.2)) + (1 / meshSize2D m) *
    (potentialInterfaceFlux2DY m dV₁ dV₂ ρ p - potentialInterfaceFlux2DY m dV₁ dV₂ ρ
      (p.1, p.2 - 1))) + Real.sqrt δt • dkStochDiv2D m α β N ρ W₁ W₂
theorem eulerMaruyamaRhs2D_def : eulerMaruyamaRhs2D m α β N δt dV₁ dV₂ ρ W₁ W₂ =
    ρ + δt • (fun p ↦ (1 / meshSize2D m) * (potentialInterfaceFlux2DX m dV₁ dV₂ ρ p -
      potentialInterfaceFlux2DX m dV₁ dV₂ ρ (p.1 - 1, p.2)) + (1 / meshSize2D m) *
      (potentialInterfaceFlux2DY m dV₁ dV₂ ρ p - potentialInterfaceFlux2DY m dV₁ dV₂ ρ
        (p.1, p.2 - 1))) + Real.sqrt δt • dkStochDiv2D m α β N ρ W₁ W₂ := rfl
/-- Exact coordinate-sum preservation of `eulerMaruyamaRhs2D`. -/
theorem sum_eulerMaruyamaRhs2D :
    ∑ p : ZMod m × ZMod m, eulerMaruyamaRhs2D m α β N δt dV₁ dV₂ ρ W₁ W₂ p =
      ∑ p : ZMod m × ZMod m, ρ p := by
  rw [eulerMaruyamaRhs2D_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_potentialDiv2DX, sum_potentialDiv2DY, sum_dkStochDiv2D, mul_zero, add_zero]
/-- One unclamped step of the 2D semi-implicit Euler–Maruyama scheme. -/
noncomputable def eulerMaruyamaStepRaw2D : ZMod m × ZMod m → ℝ :=
  (implicitDiffMatrix2D m β δt)⁻¹ *ᵥ eulerMaruyamaRhs2D m α β N δt dV₁ dV₂ ρ W₁ W₂
theorem eulerMaruyamaStepRaw2D_def : eulerMaruyamaStepRaw2D m α β N δt dV₁ dV₂ ρ W₁ W₂ =
    (implicitDiffMatrix2D m β δt)⁻¹ *ᵥ eulerMaruyamaRhs2D m α β N δt dV₁ dV₂ ρ W₁ W₂ := rfl
/-- One step of the 2D semi-implicit Euler–Maruyama scheme with `[-5, 5]`-clamped Gaussian noise
`clamp5 ∘ W₁`, `clamp5 ∘ W₂` (matching Section 2.2's stability clamping rule). -/
noncomputable def eulerMaruyamaStep2D : ZMod m × ZMod m → ℝ :=
  eulerMaruyamaStepRaw2D m α β N δt dV₁ dV₂ ρ (clamp5 ∘ W₁) (clamp5 ∘ W₂)
theorem eulerMaruyamaStep2D_def : eulerMaruyamaStep2D m α β N δt dV₁ dV₂ ρ W₁ W₂ =
    eulerMaruyamaStepRaw2D m α β N δt dV₁ dV₂ ρ (clamp5 ∘ W₁) (clamp5 ∘ W₂) := rfl
/-- Linear system characterization of `eulerMaruyamaStepRaw2D` via left-multiplication
by `implicitDiffMatrix2D`. -/
theorem implicitDiffMatrix2D_mulVec_eulerMaruyamaStepRaw2D (hβ : 0 < β) (hδt : 0 ≤ δt) :
    implicitDiffMatrix2D m β δt *ᵥ eulerMaruyamaStepRaw2D m α β N δt dV₁ dV₂ ρ W₁ W₂ =
      eulerMaruyamaRhs2D m α β N δt dV₁ dV₂ ρ W₁ W₂ := by
  have hdet : IsUnit (implicitDiffMatrix2D m β δt).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_implicitDiffMatrix2D m hβ hδt)
  rw [eulerMaruyamaStepRaw2D_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]
/-- Linear system characterization of `eulerMaruyamaStep2D` via left-multiplication
by `implicitDiffMatrix2D`. -/
theorem implicitDiffMatrix2D_mulVec_eulerMaruyamaStep2D (hβ : 0 < β) (hδt : 0 ≤ δt) :
    implicitDiffMatrix2D m β δt *ᵥ eulerMaruyamaStep2D m α β N δt dV₁ dV₂ ρ W₁ W₂ =
      eulerMaruyamaRhs2D m α β N δt dV₁ dV₂ ρ (clamp5 ∘ W₁) (clamp5 ∘ W₂) :=
  implicitDiffMatrix2D_mulVec_eulerMaruyamaStepRaw2D m α β N δt dV₁ dV₂ ρ
    (clamp5 ∘ W₁) (clamp5 ∘ W₂) hβ hδt
/-- **Exact 2D mass conservation for `eulerMaruyamaStepRaw2D`**. -/
theorem sum_eulerMaruyamaStepRaw2D (hβ : 0 < β) (hδt : 0 ≤ δt) :
    ∑ p : ZMod m × ZMod m, eulerMaruyamaStepRaw2D m α β N δt dV₁ dV₂ ρ W₁ W₂ p =
      ∑ p : ZMod m × ZMod m, ρ p := by
  rw [eulerMaruyamaStepRaw2D_def, sum_inv_implicitDiffMatrix2D_mulVec m hβ hδt,
    sum_eulerMaruyamaRhs2D]
/-- **Exact 2D mass conservation for `eulerMaruyamaStep2D`**. -/
theorem sum_eulerMaruyamaStep2D (hβ : 0 < β) (hδt : 0 ≤ δt) :
    ∑ p : ZMod m × ZMod m, eulerMaruyamaStep2D m α β N δt dV₁ dV₂ ρ W₁ W₂ p =
      ∑ p : ZMod m × ZMod m, ρ p :=
  sum_eulerMaruyamaStepRaw2D m α β N δt dV₁ dV₂ ρ (clamp5 ∘ W₁) (clamp5 ∘ W₂) hβ hδt
end EulerStepDefs
/-- Multi-step 2D semi-implicit Euler–Maruyama trajectory indexed by `k : ℕ`, driven by directional
noise streams `W₁ W₂ : ℕ → ZMod m × ZMod m → ℝ` clamped to `[-5, 5]` at every step. -/
noncomputable def eulerMaruyamaTraj2D (m : ℕ) [NeZero m] (α β N δt : ℝ)
    (dV₁ dV₂ : ℝ × ℝ → ℝ × ℝ) (ρ₀ : ZMod m × ZMod m → ℝ)
    (W₁ W₂ : ℕ → ZMod m × ZMod m → ℝ) : ℕ → ZMod m × ZMod m → ℝ
  | 0 => ρ₀
  | k + 1 => eulerMaruyamaStep2D m α β N δt dV₁ dV₂
      (eulerMaruyamaTraj2D m α β N δt dV₁ dV₂ ρ₀ W₁ W₂ k) (W₁ k) (W₂ k)
@[simp, grind =] lemma eulerMaruyamaTraj2D_zero (m : ℕ) [NeZero m] (α β N δt : ℝ)
    (dV₁ dV₂ : ℝ × ℝ → ℝ × ℝ) (ρ₀ : ZMod m × ZMod m → ℝ)
    (W₁ W₂ : ℕ → ZMod m × ZMod m → ℝ) :
    eulerMaruyamaTraj2D m α β N δt dV₁ dV₂ ρ₀ W₁ W₂ 0 = ρ₀ := rfl
@[simp, grind =] lemma eulerMaruyamaTraj2D_succ (m : ℕ) [NeZero m] (α β N δt : ℝ)
    (dV₁ dV₂ : ℝ × ℝ → ℝ × ℝ) (ρ₀ : ZMod m × ZMod m → ℝ)
    (W₁ W₂ : ℕ → ZMod m × ZMod m → ℝ) (k : ℕ) :
    eulerMaruyamaTraj2D m α β N δt dV₁ dV₂ ρ₀ W₁ W₂ (k + 1) =
      eulerMaruyamaStep2D m α β N δt dV₁ dV₂
        (eulerMaruyamaTraj2D m α β N δt dV₁ dV₂ ρ₀ W₁ W₂ k) (W₁ k) (W₂ k) := rfl
/-- Exact multi-step discrete mass conservation along `eulerMaruyamaTraj2D`. -/
theorem sum_eulerMaruyamaTraj2D (m : ℕ) [NeZero m] (α : ℝ) {β : ℝ} (N : ℝ) {δt : ℝ}
    (hβ : 0 < β) (hδt : 0 ≤ δt) (dV₁ dV₂ : ℝ × ℝ → ℝ × ℝ) (ρ₀ : ZMod m × ZMod m → ℝ)
    (W₁ W₂ : ℕ → ZMod m × ZMod m → ℝ) (k : ℕ) :
    ∑ p : ZMod m × ZMod m, eulerMaruyamaTraj2D m α β N δt dV₁ dV₂ ρ₀ W₁ W₂ k p =
      ∑ p : ZMod m × ZMod m, ρ₀ p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [eulerMaruyamaTraj2D_succ, sum_eulerMaruyamaStep2D _ _ _ _ _ _ _ _ _ _ hβ hδt,
      ih]
@[simp] theorem eulerMaruyamaStep2D_const_zero (m : ℕ) [NeZero m] (α β N δt c : ℝ) (hβ : 0 < β)
    (hδt : 0 ≤ δt) : eulerMaruyamaStep2D m α β N δt 0 0 (fun _ ↦ c) 0 0 = fun _ ↦ c := by
  have hcl : clamp5 0 = 0 := (clamp5_eq_self_iff 0).mpr ⟨by norm_num, by norm_num⟩
  have hrhs : eulerMaruyamaStep2D m α β N δt 0 0 (fun _ ↦ c) 0 0 =
      (implicitDiffMatrix2D m β δt)⁻¹ *ᵥ (c • 1) := by
    rw [eulerMaruyamaStep2D_def, eulerMaruyamaStepRaw2D_def, eulerMaruyamaRhs2D_def]
    congr 1; ext p; simp [hcl]
  rw [hrhs, Matrix.mulVec_smul, inv_implicitDiffMatrix2D_mulVec_one m hβ hδt]; ext; simp
/-- Cell-mass simplex scaling `π(t) := h^2 Π(t)`. -/
noncomputable def cellMass2D (m : ℕ) (ρ : ZMod m × ZMod m → ℝ) : ZMod m × ZMod m → ℝ :=
  (meshSize2D m ^ 2) • ρ
theorem cellMass2D_def (m : ℕ) (ρ : ZMod m × ZMod m → ℝ) :
    cellMass2D m ρ = (meshSize2D m ^ 2) • ρ := rfl
@[simp, grind =] theorem cellMass2D_apply (m : ℕ) (ρ : ZMod m × ZMod m → ℝ)
    (p : ZMod m × ZMod m) : cellMass2D m ρ p = meshSize2D m ^ 2 * ρ p := rfl
theorem sum_cellMass2D_eq_one_iff (m : ℕ) [NeZero m] (ρ : ZMod m × ZMod m → ℝ) :
    ∑ p : ZMod m × ZMod m, cellMass2D m ρ p = 1 ↔ ∑ p : ZMod m × ZMod m, ρ p = (m : ℝ) ^ 2 := by
  have hm : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne m))
  simp only [cellMass2D_apply, ← Finset.mul_sum, meshSize2D_def, inv_pow]
  exact (inv_mul_eq_one₀ hm).trans eq_comm
/-- Characterization of `cellMass2D m ρ ∈ Convexity.openSimplex (ZMod m × ZMod m)` in terms of
strict positivity and total density `m ^ 2`. -/
theorem cellMass2D_mem_openSimplex_iff (m : ℕ) [NeZero m] (ρ : ZMod m × ZMod m → ℝ) :
    cellMass2D m ρ ∈ Convexity.openSimplex (ZMod m × ZMod m) ↔
      (∀ p, 0 < ρ p) ∧ ∑ p : ZMod m × ZMod m, ρ p = (m : ℝ) ^ 2 := by
  rw [Convexity.mem_openSimplex_iff, sum_cellMass2D_eq_one_iff]
  exact and_congr (forall_congr' fun p ↦ by
    rw [cellMass2D_apply, mul_pos_iff_of_pos_left (sq_pos_of_pos (meshSize2D_pos m))]) Iff.rfl
theorem cellMass2D_mem_stdSimplex_iff (m : ℕ) [NeZero m] (ρ : ZMod m × ZMod m → ℝ) :
    cellMass2D m ρ ∈ Set.range (fun s : Convexity.StdSimplex ℝ (ZMod m × ZMod m) ↦ ⇑s.weights) ↔
      (∀ p, 0 ≤ ρ p) ∧ ∑ p : ZMod m × ZMod m, ρ p = (m : ℝ) ^ 2 := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff, sum_cellMass2D_eq_one_iff]
  exact and_congr (forall_congr' fun p ↦ by
    rw [cellMass2D_apply, mul_nonneg_iff_of_pos_left (sq_pos_of_pos (meshSize2D_pos m))]) Iff.rfl
/-- Uniform unit density `ρ ≡ 1` scales under `cellMass2D m` to the uniform weight
`(m^2)⁻¹`. -/
theorem cellMass2D_const_one (m : ℕ) [NeZero m] :
    cellMass2D m (fun _ ↦ 1) = fun _ ↦ (Fintype.card (ZMod m × ZMod m) : ℝ)⁻¹ := by
  ext p; rw [cellMass2D_apply, mul_one, meshSize2D_def, inv_pow, card_grid2D, Nat.cast_pow]
/-- Membership of `cellMass2D m (fun _ ↦ 1)` in `Convexity.openSimplex (ZMod m × ZMod m)`. -/
theorem cellMass2D_const_one_mem_openSimplex (m : ℕ) [NeZero m] :
    cellMass2D m (fun _ ↦ 1) ∈ Convexity.openSimplex (ZMod m × ZMod m) := by
  rw [cellMass2D_const_one]; exact Convexity.uniform_mem_openSimplex
/-- Unit total cell-mass preservation along one `eulerMaruyamaStep2D` step. -/
theorem sum_cellMass2D_eulerMaruyamaStep2D (m : ℕ) [NeZero m] (α β N δt : ℝ)
    (hβ : 0 < β) (hδt : 0 ≤ δt) (dV₁ dV₂ : ℝ × ℝ → ℝ × ℝ) (ρ W₁ W₂ : ZMod m × ZMod m → ℝ)
    (hsum : ∑ p : ZMod m × ZMod m, cellMass2D m ρ p = 1) :
    ∑ p : ZMod m × ZMod m, cellMass2D m (eulerMaruyamaStep2D m α β N δt dV₁ dV₂ ρ W₁ W₂) p = 1 := by
  rw [sum_cellMass2D_eq_one_iff] at hsum ⊢
  rw [sum_eulerMaruyamaStep2D m α β N δt dV₁ dV₂ ρ W₁ W₂ hβ hδt, hsum]
/-- Unit total cell-mass preservation along all steps `k : ℕ` of `eulerMaruyamaTraj2D`. -/
theorem sum_cellMass2D_eulerMaruyamaTraj2D (m : ℕ) [NeZero m] (α : ℝ) {β : ℝ} (N : ℝ) {δt : ℝ}
    (hβ : 0 < β) (hδt : 0 ≤ δt) (dV₁ dV₂ : ℝ × ℝ → ℝ × ℝ) (ρ₀ : ZMod m × ZMod m → ℝ)
    (W₁ W₂ : ℕ → ZMod m × ZMod m → ℝ) (k : ℕ)
    (hsum : ∑ p : ZMod m × ZMod m, cellMass2D m ρ₀ p = 1) :
    ∑ p : ZMod m × ZMod m,
      cellMass2D m (eulerMaruyamaTraj2D m α β N δt dV₁ dV₂ ρ₀ W₁ W₂ k) p = 1 := by
  rw [sum_cellMass2D_eq_one_iff] at hsum ⊢
  rw [sum_eulerMaruyamaTraj2D m α N hβ hδt dV₁ dV₂ ρ₀ W₁ W₂ k, hsum]
/-- Zero-potential zero-noise diffusion smoothing into `Convexity.openSimplex`. -/
theorem cellMass2D_eulerMaruyamaStep2D_mem_openSimplex_of_zero (m : ℕ) [NeZero m]
    {α β N δt : ℝ} (hβ : 0 < β) (hδt : 0 < δt) {ρ : ZMod m × ZMod m → ℝ}
    (hnn : ∀ p, 0 ≤ ρ p) (hsum : ∑ p : ZMod m × ZMod m, cellMass2D m ρ p = 1) :
    cellMass2D m (eulerMaruyamaStep2D m α β N δt 0 0 ρ 0 0) ∈
      Convexity.openSimplex (ZMod m × ZMod m) := by
  rw [cellMass2D_mem_openSimplex_iff]
  have hsumρ : ∑ p : ZMod m × ZMod m, ρ p = (m : ℝ) ^ 2 := (sum_cellMass2D_eq_one_iff m ρ).mp hsum
  have hne : ρ ≠ 0 := fun h0 ↦ by
    have hm : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos m))
    simp [h0] at hsumρ; linarith
  have hcl : clamp5 0 = 0 := (clamp5_eq_self_iff 0).mpr ⟨by norm_num, by norm_num⟩
  have hrhs : eulerMaruyamaStep2D m α β N δt 0 0 ρ 0 0 =
      (implicitDiffMatrix2D m β δt)⁻¹ *ᵥ ρ := by
    rw [eulerMaruyamaStep2D_def, eulerMaruyamaStepRaw2D_def, eulerMaruyamaRhs2D_def]
    congr 1; ext p; simp [hcl]
  exact ⟨fun p ↦ hrhs ▸ pos_of_implicitDiffMatrix2D_inv_mulVec m hβ hδt hnn hne p,
    by rw [sum_eulerMaruyamaStep2D m α β N δt 0 0 ρ 0 0 hβ hδt.le, hsumρ]⟩
end EulerMaruyama2D
/-! ### 6. Section 4.3 2D Experiment Potentials -/
section Potentials2D
private lemma hasFDerivAt_add_coords {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (x : ℝ × ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ ↦ f y.1 + f y.2) (f' x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      f' x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  convert (((hf x.1).hasFDerivAt).comp x (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).add
    (((hf x.2).hasFDerivAt).comp x (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))) using 1
  · ext y; rfl
  · apply ContinuousLinearMap.ext; intro v; simp; ring
/-- 2D external confining potential
`V_1(x_1, x_2) = -15 cos(2π(x_1 - 1/2)) - 15 cos(2π(x_2 - 1/2))`. -/
noncomputable def externalPotential2D (x : ℝ × ℝ) : ℝ :=
  -15 * Real.cos (2 * Real.pi * (x.1 - 1 / 2)) - 15 * Real.cos (2 * Real.pi * (x.2 - 1 / 2))
theorem externalPotential2D_def (x : ℝ × ℝ) : externalPotential2D x =
    -15 * Real.cos (2 * Real.pi * (x.1 - 1 / 2)) -
      15 * Real.cos (2 * Real.pi * (x.2 - 1 / 2)) := rfl
/-- Exact gradient `(∂₁ V₁, ∂₂ V₁)` of `externalPotential2D`. -/
noncomputable def externalPotential2DGrad (x : ℝ × ℝ) : ℝ × ℝ :=
  (30 * Real.pi * Real.sin (2 * Real.pi * (x.1 - 1 / 2)),
    30 * Real.pi * Real.sin (2 * Real.pi * (x.2 - 1 / 2)))
theorem externalPotential2DGrad_def (x : ℝ × ℝ) : externalPotential2DGrad x =
    (30 * Real.pi * Real.sin (2 * Real.pi * (x.1 - 1 / 2)),
      30 * Real.pi * Real.sin (2 * Real.pi * (x.2 - 1 / 2))) := rfl
private lemma hasDerivAt_neg_fifteen_cos (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -15 * Real.cos (2 * Real.pi * (s - 1 / 2)))
      (30 * Real.pi * Real.sin (2 * Real.pi * (t - 1 / 2))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (s - 1 / 2)) (2 * Real.pi) t := by
    simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul (2 * Real.pi)
  have hcos := ((Real.hasDerivAt_cos (2 * Real.pi * (t - 1 / 2))).comp t hlin).const_mul (-15 : ℝ)
  simpa [Function.comp_def] using hcos.congr_deriv (by ring :
    -15 * (-Real.sin (2 * Real.pi * (t - 1 / 2)) * (2 * Real.pi)) =
      30 * Real.pi * Real.sin (2 * Real.pi * (t - 1 / 2)))
/-- Partial derivative of `externalPotential2D` with respect to the first
coordinate `x₁`. -/
theorem hasDerivAt_externalPotential2D_fst (x₁ x₂ : ℝ) :
    HasDerivAt (fun t ↦ externalPotential2D (t, x₂)) (externalPotential2DGrad (x₁, x₂)).1 x₁ := by
  simpa [externalPotential2D, externalPotential2DGrad] using
    (hasDerivAt_neg_fifteen_cos x₁).sub_const (15 * Real.cos (2 * Real.pi * (x₂ - 1 / 2)))
/-- Partial derivative of `externalPotential2D` with respect to the second
coordinate `x₂`. -/
theorem hasDerivAt_externalPotential2D_snd (x₁ x₂ : ℝ) :
    HasDerivAt (fun t ↦ externalPotential2D (x₁, t)) (externalPotential2DGrad (x₁, x₂)).2 x₂ := by
  rw [show (fun t ↦ externalPotential2D (x₁, t)) = fun t ↦ -15 * Real.cos
      (2 * Real.pi * (x₁ - 1 / 2)) + (-15 * Real.cos (2 * Real.pi * (t - 1 / 2))) from
    funext fun t ↦ by simp [externalPotential2D, sub_eq_add_neg]]
  simpa [externalPotential2DGrad] using
    (hasDerivAt_neg_fifteen_cos x₂).const_add (-15 * Real.cos (2 * Real.pi * (x₁ - 1 / 2)))
/-- Total Fréchet derivative of `externalPotential2D` on `ℝ × ℝ`. -/
theorem hasFDerivAt_externalPotential2D (x : ℝ × ℝ) :
    HasFDerivAt externalPotential2D ((externalPotential2DGrad x).1 •
      ContinuousLinearMap.fst ℝ ℝ ℝ + (externalPotential2DGrad x).2 •
      ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  convert hasFDerivAt_add_coords hasDerivAt_neg_fifteen_cos x using 1
  · ext y; simp [externalPotential2D, sub_eq_add_neg]
  · rfl
/-- Integer-lattice periodicity `V₁(x₁ + k, x₂ + l) = V₁(x₁, x₂)` of
`externalPotential2D`. -/
theorem externalPotential2D_periodic (x : ℝ × ℝ) (k l : ℤ) :
    externalPotential2D (x.1 + k, x.2 + l) = externalPotential2D x := by
  rw [externalPotential2D_def, externalPotential2D_def,
    show 2 * Real.pi * (x.1 + k - 1 / 2) = 2 * Real.pi * (x.1 - 1 / 2) + k * (2 * Real.pi) by ring,
    show 2 * Real.pi * (x.2 + l - 1 / 2) = 2 * Real.pi * (x.2 - 1 / 2) + l * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
/-- Unit periodicity of `externalPotential2D` in the first coordinate. -/
theorem externalPotential2D_add_one_fst (x : ℝ × ℝ) :
    externalPotential2D (x.1 + 1, x.2) = externalPotential2D x := by
  simpa using externalPotential2D_periodic x 1 0
/-- Unit periodicity of `externalPotential2D` in the second coordinate. -/
theorem externalPotential2D_add_one_snd (x : ℝ × ℝ) :
    externalPotential2D (x.1, x.2 + 1) = externalPotential2D x := by
  simpa using externalPotential2D_periodic x 0 1
/-- Global uniform bounds `-30 ≤ externalPotential2D x ≤ 30` on `ℝ × ℝ`. -/
theorem externalPotential2D_bounds (x : ℝ × ℝ) :
    -30 ≤ externalPotential2D x ∧ externalPotential2D x ≤ 30 := by
  rw [externalPotential2D_def]
  exact ⟨by linarith [Real.cos_le_one (2 * Real.pi * (x.1 - 1 / 2)),
      Real.cos_le_one (2 * Real.pi * (x.2 - 1 / 2))],
    by linarith [Real.neg_one_le_cos (2 * Real.pi * (x.1 - 1 / 2)),
      Real.neg_one_le_cos (2 * Real.pi * (x.2 - 1 / 2))]⟩
@[simp] theorem externalPotential2D_center : externalPotential2D (2⁻¹, 2⁻¹) = -30 := by
  simp [externalPotential2D]; norm_num
@[simp] theorem externalPotential2DGrad_center :
    externalPotential2DGrad (2⁻¹, 2⁻¹) = (0, 0) := by simp [externalPotential2DGrad]

/-- On `[0, 1] × [0, 1]`, `(1/2, 1/2)` is the unique global minimizer of `externalPotential2D`. -/
theorem externalPotential2D_eq_neg_thirty_iff_of_mem_unitSquare {x : ℝ × ℝ}
    (hx₁ : x.1 ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x.2 ∈ Set.Icc (0 : ℝ) 1) :
    externalPotential2D x = -30 ↔ x = (1 / 2, 1 / 2) := by
  constructor
  · intro heq; rw [externalPotential2D_def] at heq
    have hc₁ : Real.cos (2 * Real.pi * (x.1 - 1 / 2)) = 1 := by
      linarith [Real.cos_le_one (2 * Real.pi * (x.1 - 1 / 2)),
        Real.cos_le_one (2 * Real.pi * (x.2 - 1 / 2))]
    have hc₂ : Real.cos (2 * Real.pi * (x.2 - 1 / 2)) = 1 := by
      linarith [Real.cos_le_one (2 * Real.pi * (x.1 - 1 / 2)),
        Real.cos_le_one (2 * Real.pi * (x.2 - 1 / 2))]
    have hcos_one : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.cos (2 * Real.pi * (t - 1 / 2)) = 1 → t = 1 / 2 := fun t ht hc ↦ by
      have hlo : -Real.pi ≤ 2 * Real.pi * (t - 1 / 2) := by nlinarith [Real.pi_pos, ht.1]
      have hhi : 2 * Real.pi * (t - 1 / 2) ≤ Real.pi := by nlinarith [Real.pi_pos, ht.2]
      have h0 : Real.cos (2 * Real.pi * (t - 1 / 2)) = Real.cos 0 := by simpa using hc
      rcases le_total (2 * Real.pi * (t - 1 / 2)) 0 with hneg | hpos
      · have h0' : Real.cos (-(2 * Real.pi * (t - 1 / 2))) = Real.cos 0 := by
          rw [Real.cos_neg]; exact h0
        have hinj := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨le_rfl, Real.pi_pos.le⟩ h0'
        linarith [show t - 1 / 2 = 0 by nlinarith [Real.pi_pos, hinj]]
      · have hinj := Real.injOn_cos ⟨hpos, hhi⟩ ⟨le_rfl, Real.pi_pos.le⟩ h0
        linarith [show t - 1 / 2 = 0 by nlinarith [Real.pi_pos, hinj]]
    exact Prod.ext (hcos_one x.1 hx₁ hc₁) (hcos_one x.2 hx₂ hc₂)
  · rintro rfl; simp only [one_div, externalPotential2D_center]
/-- Coordinate-swap symmetry of `externalPotential2D`. -/
theorem externalPotential2D_swap (x : ℝ × ℝ) :
    externalPotential2D (x.2, x.1) = externalPotential2D x := by
  rw [externalPotential2D_def, externalPotential2D_def]; ring

/-- 2D regularized pairwise potential
`V_2(x_1, x_2) = -800 / (x_1^2 + 1/10) - 800 / (x_2^2 + 1/10)`. -/
noncomputable def pairwisePotential2D (x : ℝ × ℝ) : ℝ :=
  -800 / (x.1 ^ 2 + 1 / 10) - 800 / (x.2 ^ 2 + 1 / 10)
theorem pairwisePotential2D_def (x : ℝ × ℝ) :
    pairwisePotential2D x = -800 / (x.1 ^ 2 + 1 / 10) - 800 / (x.2 ^ 2 + 1 / 10) := rfl
/-- Exact gradient `(∂₁ V₂, ∂₂ V₂)` of `pairwisePotential2D`. -/
noncomputable def pairwisePotential2DGrad (x : ℝ × ℝ) : ℝ × ℝ :=
  (1600 * x.1 / (x.1 ^ 2 + 1 / 10) ^ 2, 1600 * x.2 / (x.2 ^ 2 + 1 / 10) ^ 2)
theorem pairwisePotential2DGrad_def (x : ℝ × ℝ) : pairwisePotential2DGrad x =
    (1600 * x.1 / (x.1 ^ 2 + 1 / 10) ^ 2, 1600 * x.2 / (x.2 ^ 2 + 1 / 10) ^ 2) := rfl

private lemma hasDerivAt_neg_800_div (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -800 / (s ^ 2 + 1 / 10))
      (1600 * t / (t ^ 2 + 1 / 10) ^ 2) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1 / 10) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const (1 / 10 : ℝ))
  rw [show (fun s : ℝ ↦ -800 / (s ^ 2 + 1 / 10)) =
      fun y : ℝ ↦ -800 * (fun s : ℝ ↦ s ^ 2 + 1 / 10)⁻¹ y from funext fun s ↦ div_eq_mul_inv _ _]
  exact ((hsq.inv (by positivity)).const_mul (-800 : ℝ)).congr_deriv
    (by ring : -800 * (-(2 * t) / (t ^ 2 + 1 / 10) ^ 2) = 1600 * t / (t ^ 2 + 1 / 10) ^ 2)
/-- Partial derivative of `pairwisePotential2D` with respect to the first
coordinate `x₁`. -/
theorem hasDerivAt_pairwisePotential2D_fst (x₁ x₂ : ℝ) :
    HasDerivAt (fun t ↦ pairwisePotential2D (t, x₂)) (pairwisePotential2DGrad (x₁, x₂)).1 x₁ := by
  rw [show (fun t ↦ pairwisePotential2D (t, x₂)) =
      fun t ↦ -800 / (t ^ 2 + 1 / 10) - 800 / (x₂ ^ 2 + 1 / 10) from
    funext fun t ↦ by simp [pairwisePotential2D]]
  simpa [pairwisePotential2DGrad] using
    (hasDerivAt_neg_800_div x₁).sub_const (800 / (x₂ ^ 2 + 1 / 10))
/-- Partial derivative of `pairwisePotential2D` with respect to the second
coordinate `x₂`. -/
theorem hasDerivAt_pairwisePotential2D_snd (x₁ x₂ : ℝ) :
    HasDerivAt (fun t ↦ pairwisePotential2D (x₁, t)) (pairwisePotential2DGrad (x₁, x₂)).2 x₂ := by
  rw [show (fun t ↦ pairwisePotential2D (x₁, t)) =
      fun t ↦ -800 / (x₁ ^ 2 + 1 / 10) + (-800 / (t ^ 2 + 1 / 10)) from
    funext fun t ↦ by simp [pairwisePotential2D]; ring]
  simpa [pairwisePotential2DGrad] using
    (hasDerivAt_neg_800_div x₂).const_add (-800 / (x₁ ^ 2 + 1 / 10))
/-- Total Fréchet derivative of `pairwisePotential2D` on `ℝ × ℝ`. -/
theorem hasFDerivAt_pairwisePotential2D (x : ℝ × ℝ) :
    HasFDerivAt pairwisePotential2D ((pairwisePotential2DGrad x).1 •
      ContinuousLinearMap.fst ℝ ℝ ℝ + (pairwisePotential2DGrad x).2 •
      ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  convert hasFDerivAt_add_coords hasDerivAt_neg_800_div x using 1
  · ext y; simp [pairwisePotential2D]; ring
  · rfl
/-- Reflection symmetry of `pairwisePotential2D` in the first coordinate. -/
theorem pairwisePotential2D_neg_fst (x : ℝ × ℝ) :
    pairwisePotential2D (-x.1, x.2) = pairwisePotential2D x := by simp [pairwisePotential2D]
/-- Reflection symmetry of `pairwisePotential2D` in the second coordinate. -/
theorem pairwisePotential2D_neg_snd (x : ℝ × ℝ) :
    pairwisePotential2D (x.1, -x.2) = pairwisePotential2D x := by simp [pairwisePotential2D]
/-- Joint sign-reflection symmetry `V₂(-x) = V₂(x)` of `pairwisePotential2D`. -/
theorem pairwisePotential2D_neg (x : ℝ × ℝ) : pairwisePotential2D (-x) = pairwisePotential2D x := by
  simp [pairwisePotential2D]
/-- Coordinate-swap symmetry of `pairwisePotential2D`. -/
theorem pairwisePotential2D_swap (x : ℝ × ℝ) :
    pairwisePotential2D (x.2, x.1) = pairwisePotential2D x := by
  rw [pairwisePotential2D_def, pairwisePotential2D_def]; ring
private lemma neg_800_div_ge (t : ℝ) : -8000 ≤ -(800 / (t ^ 2 + 1 / 10)) := by
  have hden : (1 / 10 : ℝ) ≤ t ^ 2 + 1 / 10 := by linarith [sq_nonneg t]
  linarith [(div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden).trans_eq
    (by norm_num : (800 : ℝ) / (1 / 10) = 8000)]
/-- Sharp global bounds `-16000 ≤ pairwisePotential2D x < 0`. -/
theorem pairwisePotential2D_bounds (x : ℝ × ℝ) :
    -16000 ≤ pairwisePotential2D x ∧ pairwisePotential2D x < 0 := by
  rw [pairwisePotential2D_def, neg_div]
  have h1 : 0 < 800 / (x.1 ^ 2 + 1 / 10) := by positivity
  have h2 : 0 < 800 / (x.2 ^ 2 + 1 / 10) := by positivity
  exact ⟨by linarith [neg_800_div_ge x.1, neg_800_div_ge x.2], by linarith⟩
@[simp] theorem pairwisePotential2D_zero : pairwisePotential2D (0, 0) = -16000 := by
  norm_num [pairwisePotential2D]
/-- Unique global minimizer characterization: `pairwisePotential2D x = -16000 ↔ x = (0, 0)`. -/
theorem pairwisePotential2D_eq_neg_16000_iff (x : ℝ × ℝ) :
    pairwisePotential2D x = -16000 ↔ x = (0, 0) := by
  constructor
  · intro heq; rw [pairwisePotential2D_def, neg_div] at heq
    have hg1 := neg_800_div_ge x.1; have hg2 := neg_800_div_ge x.2
    have hsq0 : ∀ t : ℝ, -(800 / (t ^ 2 + 1 / 10)) = -8000 → t = 0 := fun t ht ↦ by
      have ht' : 800 / (t ^ 2 + 1 / 10) = 8000 := by linarith
      rw [div_eq_iff (by positivity)] at ht'; exact sq_eq_zero_iff.mp (by linarith : t ^ 2 = 0)
    exact Prod.ext (hsq0 x.1 (by linarith)) (hsq0 x.2 (by linarith))
  · rintro rfl; exact pairwisePotential2D_zero
end Potentials2D
/-! ### 7. Nontrivial `2 × 2` (`m = 2`) Concrete Witnesses -/
section Witnesses2D
private lemma sum_zmod_two_prod (f : ZMod 2 × ZMod 2 → ℝ) :
    ∑ p : ZMod 2 × ZMod 2, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  have hs : ∀ g : ZMod 2 → ℝ, ∑ i : ZMod 2, g i = g 0 + g 1 := fun g ↦ by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  rw [Fintype.sum_prod_type]; simp only [hs]; ring
private lemma zmod2_pair_ne :
    ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) ∧ ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) ∧
      ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) ∧ ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 1) ∧
      ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) := by decide
/-- Concrete `2 × 2` (`m = 2`) grid cardinality and cell-center witness. -/
theorem witness_grid2_card_and_centers :
    Fintype.card (ZMod 2 × ZMod 2) = 4 ∧ cellCenter2D 2 (0, 0) = (1 / 4, 1 / 4) ∧
      cellCenter2D 2 (1, 1) = (3 / 4, 3 / 4) ∧
      ∀ p : ZMod 2 × ZMod 2, cellCenter2D 2 p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ((1 : ZMod 2).val : ℝ) = 1 := by rw [ZMod.val_one]; norm_num
  refine ⟨by rw [card_grid2D]; norm_num, ?_, ?_, cellCenter2D_mem_Ioo 2⟩
  · ext <;> simp [cellCenter2D] <;> norm_num
  · ext <;> simp [cellCenter2D, h1] <;> norm_num
/-- Uniform fixed-point witness on `ZMod 2 × ZMod 2`. -/
theorem witness_uniform_two_fixed_point :
    let ρ : ZMod 2 × ZMod 2 → ℝ := fun _ ↦ 1
    cellMass2D 2 ρ ∈ Convexity.openSimplex (ZMod 2 × ZMod 2) ∧
      periodicLaplacian2D 2 *ᵥ ρ = 0 ∧ ¬ (periodicLaplacian2D 2).PosDef ∧
      dkDrift2D 2 1 0 0 ρ = 0 ∧ dkStochDiv2D 2 1 1 1 ρ 0 0 = 0 ∧
      eulerMaruyamaStep2D 2 1 1 1 1 0 0 ρ 0 0 = ρ := by
  intro ρ
  have hnotpd : ¬ (periodicLaplacian2D 2).PosDef := fun hpd ↦ by
    have hne : ρ ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [ρ] using congrFun h0 (0, 0))
    have hpos := hpd.dotProduct_mulVec_pos hne
    rw [periodicLaplacian2D_mulVec_const, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  exact ⟨cellMass2D_const_one_mem_openSimplex 2, periodicLaplacian2D_mulVec_const 2 1, hnotpd,
    by ext p; rw [dkDrift2D_zero_potential_eq_laplacian, periodicLaplacian2D_mulVec_const,
      Pi.zero_apply, mul_zero],
    by ext p; simp [dkStochDiv2D_apply],
    eulerMaruyamaStep2D_const_zero 2 1 1 1 1 1 one_pos zero_le_one⟩
/-- Non-uniform positive witness on `ZMod 2 × ZMod 2` with the 2D external and pairwise
potentials. -/
theorem witness_nonuniform_two_positivity_and_conservation :
    let ρ : ZMod 2 × ZMod 2 → ℝ := fun p ↦
      if p = (0, 0) then 2 else if p = (0, 1) then 1 else 1 / 2
    let W₁ : ZMod 2 × ZMod 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else -1 / 2
    let W₂ : ZMod 2 × ZMod 2 → ℝ := fun p ↦ if p = (1, 1) then 3 / 4 else 0
    cellMass2D 2 ρ ∈ Convexity.openSimplex (ZMod 2 × ZMod 2) ∧
      dotProduct ρ (periodicLaplacian2D 2 *ᵥ ρ) = 7 ∧
      0 < dotProduct ρ (periodicLaplacian2D 2 *ᵥ ρ) ∧
      ∑ p : ZMod 2 × ZMod 2,
        dkDrift2D 2 (1 / 20) externalPotential2DGrad pairwisePotential2DGrad ρ p = 0 ∧
      ∑ p : ZMod 2 × ZMod 2, cellMass2D 2
        (eulerMaruyamaStep2D 2 (1 / 4) (1 / 20) 1000 (3 / 10000)
          externalPotential2DGrad pairwisePotential2DGrad ρ W₁ W₂) p = 1 := by
  intro ρ W₁ W₂; have hne := zmod2_pair_ne; have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hpos : ∀ p : ZMod 2 × ZMod 2, 0 < ρ p := fun ⟨i, j⟩ ↦ by
    rcases hz2 i with rfl | rfl <;> rcases hz2 j with rfl | rfl <;>
      simp [ρ, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
  have hsum : ∑ p : ZMod 2 × ZMod 2, ρ p = (2 : ℝ) ^ 2 := by
    rw [sum_zmod_two_prod]; simp [ρ, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]; norm_num
  have henergy : dotProduct ρ (periodicLaplacian2D 2 *ᵥ ρ) = 7 := by
    rw [dotProduct_periodicLaplacian2D_mulVec, sum_zmod_two_prod, sum_zmod_two_prod]; dsimp only
    simp [ρ, (by decide : (1 : ZMod 2) + 1 = 0),
      hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]; norm_num
  exact ⟨(cellMass2D_mem_openSimplex_iff 2 ρ).mpr ⟨hpos, hsum⟩, henergy, by linarith,
    sum_dkDrift2D 2 (1 / 20) externalPotential2DGrad pairwisePotential2DGrad ρ,
    sum_cellMass2D_eulerMaruyamaStep2D 2 (1 / 4) (1 / 20) 1000 (3 / 10000) (by norm_num)
      (by norm_num) externalPotential2DGrad pairwisePotential2DGrad ρ W₁ W₂
      ((sum_cellMass2D_eq_one_iff 2 ρ).mpr hsum)⟩
/-- Boundary-inward and strict diffusion-positivity witness on `ZMod 2 × ZMod 2`. -/
theorem witness_boundary_inward_and_strict_positivity_two :
    let ρ₀ : ZMod 2 × ZMod 2 → ℝ := fun p ↦ if p = (0, 0) then 4 else 0
    let W₁ : ZMod 2 × ZMod 2 → ℝ := fun _ ↦ 3
    let W₂ : ZMod 2 × ZMod 2 → ℝ := fun _ ↦ -2
    cellMass2D 2 ρ₀ ∈ Set.range (fun s : Convexity.StdSimplex ℝ (ZMod 2 × ZMod 2) ↦ ⇑s.weights) ∧
      cellMass2D 2 ρ₀ ∉ Convexity.openSimplex (ZMod 2 × ZMod 2) ∧
      0 < dkDrift2D 2 1 0 0 ρ₀ (1, 0) ∧ dkStochDiv2D 2 1 1 1 ρ₀ W₁ W₂ (1, 0) = 0 ∧
      cellMass2D 2 (eulerMaruyamaStep2D 2 1 1 1 1 0 0 ρ₀ 0 0) ∈
        Convexity.openSimplex (ZMod 2 × ZMod 2) := by
  intro ρ₀ W₁ W₂; have hne := zmod2_pair_ne
  have hnn : ∀ p : ZMod 2 × ZMod 2, 0 ≤ ρ₀ p := fun p ↦ by dsimp [ρ₀]; split_ifs <;> norm_num
  have hsum : ∑ p : ZMod 2 × ZMod 2, ρ₀ p = (2 : ℝ) ^ 2 := by
    rw [sum_zmod_two_prod]; simp [ρ₀, hne.1, hne.2.1, hne.2.2.1]; norm_num
  have hnot_open : cellMass2D 2 ρ₀ ∉ Convexity.openSimplex (ZMod 2 × ZMod 2) := fun h ↦ by
    have hpt := (cellMass2D_mem_openSimplex_iff 2 ρ₀).mp h |>.1 (1, 0); simp [ρ₀, hne.2.1] at hpt
  have hdrift_pos : 0 < dkDrift2D 2 1 0 0 ρ₀ (1, 0) := by
    simp only [dkDrift2D_apply, potentialInterfaceFlux2DX_zero_potential,
      potentialInterfaceFlux2DY_zero_potential, Pi.zero_apply, sub_zero, mul_zero, add_zero]
    simp [ρ₀, meshSize2D, (by decide : (1 : ZMod 2) + 1 = 0),
      (by decide : (0 : ZMod 2) - 1 = 1), hne.2.1, hne.2.2.1]
  exact ⟨(cellMass2D_mem_stdSimplex_iff 2 ρ₀).mpr ⟨hnn, hsum⟩, hnot_open, hdrift_pos,
    dkStochDiv2D_eq_zero_of_zero 2 1 1 1 ρ₀ W₁ W₂ (by simp [ρ₀, hne.2.1]),
    cellMass2D_eulerMaruyamaStep2D_mem_openSimplex_of_zero 2 one_pos one_pos hnn
      ((sum_cellMass2D_eq_one_iff 2 ρ₀).mpr hsum)⟩
/-- Negative sharpness witness for `0 < α` in `modArithMean2DX`. -/
theorem witness_modArithMean2DX_nonpos_alpha :
    modArithMean2DX 0 (fun _ : ZMod 2 × ZMod 2 ↦ (1 : ℝ)) (0, 0) = 0 ∧
      modArithMean2DX (-1) (fun _ : ZMod 2 × ZMod 2 ↦ (-1 : ℝ)) (0, 0) < 0 := by
  constructor <;> simp [modArithMean2DX_apply]
end Witnesses2D
end Papers.arxiv_2503_22816
