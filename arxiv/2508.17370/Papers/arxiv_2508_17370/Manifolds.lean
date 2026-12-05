module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florian Kogelbauer and Ilya Karlin, "A Note on Non-Hydrodynamic Solutions of Kinetic Systems",
arXiv:2508.17370 (staged 2025-10-21), https://arxiv.org/abs/2508.17370. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2508_17370.Spectral

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Three-Component Linear Grad System: Spectral Manifolds and Closure Laws

This module formalizes the invariant spectral manifolds, exact closure relations, and reduced
`2 × 2` hydrodynamic systems for the 1D three-component linear Grad system studied in Sections 2--3
of Kogelbauer--Karlin (`arXiv:2508.17370`):

1. **Slow and fast spectral manifolds and projections**: `slowManifold` (`dim = 2`),
   `fastManifold` (`dim = 1`), direct-sum complement `isCompl_slowManifold_fastManifold`,
   invariance under `gradMatrix` and `NormedSpace.exp (t • gradMatrix)`, spectral-gap uniqueness
   `slowManifold_unique_invariant_min_decay`, mode coordinates `modeCoord`, spectral projections
   `slowProj` / `fastProj`, and conjugation symmetries `slowProj_star` / `fastProj_star`.
2. **Slow closure functions `A(k^2, ε)` and `B(k^2, ε)`**: `slowDenom`, `slowClosureA`,
   `slowClosureB`, evenness in `k`, positivity `slowDenom_pos`, rational forms `slowClosureA_eq`
   / `slowClosureB_eq`, negativity `slowClosureA_neg` / `slowClosureB_neg`, and
   `slowClosureA_eq_neg_lambdaDiff_mul_slowClosureB`.
3. **Slow closure law and reduced `2 × 2` slow hydrodynamics**: `mem_slowManifold_iff_closure`,
   `slowHydroMatrix`, `IsSlowHydroODESolution`, `slowLift`,
   `isSlowHydroODESolution_iff_gradFreq`.
4. **Fast closure law and reduced `2 × 2` fast hydrodynamics**: `mem_fastManifold_iff_closure`,
   `fast_manifold_p_u_relation`, `fastDiagMatrix`, `fastHydroMatrix`, `fastLift`, and the full
   equivalences `isGradFreqODESolution_mem_fastManifold_iff_reduced`,
   `isGradFreqODESolution_fastLift_iff_fastDiag`, `isGradFreqODESolution_fastLift_iff_fastHydro`.

## Main declarations

* `Papers.arxiv_2508_17370.slowManifold`, `Papers.arxiv_2508_17370.fastManifold`,
  `Papers.arxiv_2508_17370.mem_slowManifold_iff`,
  `Papers.arxiv_2508_17370.mem_fastManifold_iff`,
  `Papers.arxiv_2508_17370.isCompl_slowManifold_fastManifold`,
  `Papers.arxiv_2508_17370.finrank_slowManifold`,
  `Papers.arxiv_2508_17370.finrank_fastManifold`,
  `Papers.arxiv_2508_17370.gradMatrix_mulVec_mem_slowManifold`,
  `Papers.arxiv_2508_17370.gradMatrix_mulVec_mem_fastManifold`,
  `Papers.arxiv_2508_17370.slowManifold_eq_of_finrank_two_of_invariant`,
  `Papers.arxiv_2508_17370.slowManifold_unique_invariant_min_decay`,
  `Papers.arxiv_2508_17370.modeCoord`, `Papers.arxiv_2508_17370.slowProj`,
  `Papers.arxiv_2508_17370.fastProj`, `Papers.arxiv_2508_17370.slowProj_add_fastProj`,
  `Papers.arxiv_2508_17370.slowProj_eq_self_iff`,
  `Papers.arxiv_2508_17370.fastProj_eq_self_iff`,
  `Papers.arxiv_2508_17370.slowProj_gradMatrix_mulVec`,
  `Papers.arxiv_2508_17370.fastProj_gradMatrix_mulVec`,
  `Papers.arxiv_2508_17370.slowProj_exp_smul_gradMatrix_mulVec`,
  `Papers.arxiv_2508_17370.fastProj_exp_smul_gradMatrix_mulVec`,
  `Papers.arxiv_2508_17370.isGradFreqODESolution_eq_exp_mulVec`,
  `Papers.arxiv_2508_17370.slowProj_star`, `Papers.arxiv_2508_17370.fastProj_star`
* `Papers.arxiv_2508_17370.slowDenom`, `Papers.arxiv_2508_17370.slowClosureA`,
  `Papers.arxiv_2508_17370.slowClosureB`, `Papers.arxiv_2508_17370.slowDenom_eq`,
  `Papers.arxiv_2508_17370.slowDenom_pos`, `Papers.arxiv_2508_17370.slowClosureA_eq`,
  `Papers.arxiv_2508_17370.slowClosureB_eq`, `Papers.arxiv_2508_17370.slowClosureA_neg`,
  `Papers.arxiv_2508_17370.slowClosureB_neg`,
  `Papers.arxiv_2508_17370.mem_slowManifold_iff_closure`,
  `Papers.arxiv_2508_17370.slowHydroMatrix`, `Papers.arxiv_2508_17370.IsSlowHydroODESolution`,
  `Papers.arxiv_2508_17370.slowLift`,
  `Papers.arxiv_2508_17370.isSlowHydroODESolution_iff_gradFreq`,
  `Papers.arxiv_2508_17370.isSlowHydroODESolution_of_isGradFreqODESolution`
* `Papers.arxiv_2508_17370.mem_fastManifold_iff_closure`,
  `Papers.arxiv_2508_17370.fast_manifold_p_u_relation`,
  `Papers.arxiv_2508_17370.fastDiagMatrix`,
  `Papers.arxiv_2508_17370.fastHydroMatrix`, `Papers.arxiv_2508_17370.fastLift`,
  `Papers.arxiv_2508_17370.isGradFreqODESolution_mem_fastManifold_iff_reduced`,
  `Papers.arxiv_2508_17370.fastManifold_reduced_odes_of_isGradFreqODESolution`,
  `Papers.arxiv_2508_17370.isGradFreqODESolution_fastLift_of_fastDiag`,
  `Papers.arxiv_2508_17370.isGradFreqODESolution_fastLift_iff_fastDiag`,
  `Papers.arxiv_2508_17370.isGradFreqODESolution_fastLift_iff_fastHydro`

## Source correspondence

* `main.tex` (`arXiv:2508.17370`, staged 2025-10-21):
  - `\eqref{Mslow}`, `\eqref{Mfast}` (lines 136--146, 162--169): `slowManifold`, `fastManifold`
  - `\eqref{sigma}`, `\eqref{defAB}` (lines 147--159): `slowDenom`, `slowClosureA`,
    `slowClosureB`, `mem_slowManifold_iff_closure`
  - `\eqref{sigmafast}` (lines 171--174): `mem_fastManifold_iff_closure`
  - Remark 2.2 (lines 206--208): `slowManifold_unique_invariant_min_decay`
  - `\eqref{slowhydro}` (lines 222--232): `slowHydroMatrix`, `IsSlowHydroODESolution`, `slowLift`,
    `isSlowHydroODESolution_iff_gradFreq`
  - `\eqref{fasthydro1}`, `\eqref{fastrelation}`, `\eqref{fasthydro2}` (lines 279--302):
    `fastDiagMatrix`, `fast_manifold_p_u_relation`, `fastHydroMatrix`,
    `isGradFreqODESolution_mem_fastManifold_iff_reduced`

## Formalization Notes

* Line 290 (`\eqref{fastrelation}`) writes `\hat{\rho}_f` for `\hat{p}_f`;
  `fast_manifold_p_u_relation` uses the pressure component `v 0`. Lines 247--248 omit the
  `-(4 / 3)` prefactors in the small-`ε` asymptotics of `A, B`; `slowClosureA_neg` and
  `slowClosureB_neg` record their negativity for all `0 < ε`.
-/

@[expose] public section
noncomputable section

open Matrix

namespace Papers.arxiv_2508_17370

/-! ### 1. Slow and Fast Spectral Manifolds and Projections -/

section SpectralManifolds

/-- The two-dimensional slow spectral manifold `M_slow` spanned by `eigVec ε k 0` and
`eigVec ε k 1`. -/
def slowManifold (ε k : ℝ) : Submodule ℂ (Fin 3 → ℂ) :=
  Submodule.span ℂ {eigVec ε k 0, eigVec ε k 1}

/-- Definitional formula for `slowManifold`. -/
theorem slowManifold_def (ε k : ℝ) :
    slowManifold ε k = Submodule.span ℂ {eigVec ε k 0, eigVec ε k 1} := rfl

/-- The one-dimensional fast spectral manifold `M_fast` spanned by `eigVec ε k 2`. -/
def fastManifold (ε k : ℝ) : Submodule ℂ (Fin 3 → ℂ) :=
  Submodule.span ℂ {eigVec ε k 2}

/-- Definitional formula for `fastManifold`. -/
theorem fastManifold_def (ε k : ℝ) :
    fastManifold ε k = Submodule.span ℂ {eigVec ε k 2} := rfl

/-- Membership characterization for `slowManifold ε k`. -/
theorem mem_slowManifold_iff (ε k : ℝ) (v : Fin 3 → ℂ) :
    v ∈ slowManifold ε k ↔ ∃ c₁ c₂ : ℂ, v = c₁ • eigVec ε k 0 + c₂ • eigVec ε k 1 := by
  rw [slowManifold_def, Submodule.mem_span_pair]; simp only [eq_comm]

/-- Membership characterization for `fastManifold ε k`. -/
theorem mem_fastManifold_iff (ε k : ℝ) (v : Fin 3 → ℂ) :
    v ∈ fastManifold ε k ↔ ∃ c : ℂ, v = c • eigVec ε k 2 := by
  rw [fastManifold_def, Submodule.mem_span_singleton]; simp only [eq_comm]

/-- The first acoustic eigenvector `eigVec ε k 0` lies in `slowManifold ε k`. -/
theorem eigVec_zero_mem_slowManifold (ε k : ℝ) : eigVec ε k 0 ∈ slowManifold ε k :=
  (mem_slowManifold_iff ε k _).mpr ⟨1, 0, by simp only [one_smul, zero_smul, add_zero]⟩

/-- The conjugate acoustic eigenvector `eigVec ε k 1` lies in `slowManifold ε k`. -/
theorem eigVec_one_mem_slowManifold (ε k : ℝ) : eigVec ε k 1 ∈ slowManifold ε k :=
  (mem_slowManifold_iff ε k _).mpr ⟨0, 1, by simp only [zero_smul, one_smul, zero_add]⟩

/-- The diffusion eigenvector `eigVec ε k 2` lies in `fastManifold ε k`. -/
theorem eigVec_two_mem_fastManifold (ε k : ℝ) : eigVec ε k 2 ∈ fastManifold ε k :=
  (mem_fastManifold_iff ε k _).mpr ⟨1, by simp only [one_smul]⟩

/-- Mode coordinate vector `modeCoord ε k v = (eigMatrix ε k)⁻¹ *ᵥ v` in the eigenvector basis
`Q = eigMatrix ε k`. -/
def modeCoord (ε k : ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ := (eigMatrix ε k)⁻¹ *ᵥ v

/-- Definitional formula for `modeCoord`. -/
theorem modeCoord_def (ε k : ℝ) (v : Fin 3 → ℂ) : modeCoord ε k v = (eigMatrix ε k)⁻¹ *ᵥ v := rfl

@[simp, grind =]
theorem modeCoord_apply (ε k : ℝ) (v : Fin 3 → ℂ) (i : Fin 3) :
    modeCoord ε k v i = ((eigMatrix ε k)⁻¹ *ᵥ v) i := rfl

private lemma eigMatrix_mulVec_single (ε k : ℝ) (j : Fin 3) :
    eigMatrix ε k *ᵥ Pi.single j 1 = eigVec ε k j := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single j]
  · simp only [eigMatrix_apply, Pi.single_eq_same, mul_one]
  · intro m hm; simp only [Pi.single_eq_of_ne hm, mul_zero]

private lemma eigMatrix_mulVec_eq_sum (ε k : ℝ) (c : Fin 3 → ℂ) :
    eigMatrix ε k *ᵥ c = c 0 • eigVec ε k 0 + c 1 • eigVec ε k 1 + c 2 • eigVec ε k 2 := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [eigMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Reconstruction of `v` from `modeCoord ε k v` when `0 < ε` and `k ≠ 0`. -/
theorem eigMatrix_mulVec_modeCoord {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    eigMatrix ε k *ᵥ modeCoord ε k v = v := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_eigMatrix hε hk)
  rw [modeCoord_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Expansion of any vector `v : Fin 3 → ℂ` in the eigenvector basis using `modeCoord`. -/
theorem eq_sum_modeCoord {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    v = modeCoord ε k v 0 • eigVec ε k 0 + modeCoord ε k v 1 • eigVec ε k 1 +
      modeCoord ε k v 2 • eigVec ε k 2 := by
  rw [← eigMatrix_mulVec_eq_sum, eigMatrix_mulVec_modeCoord hε hk v]

/-- Additivity of `modeCoord`. -/
theorem modeCoord_add (ε k : ℝ) (u v : Fin 3 → ℂ) :
    modeCoord ε k (u + v) = modeCoord ε k u + modeCoord ε k v := by
  rw [modeCoord_def, modeCoord_def, modeCoord_def, Matrix.mulVec_add]

/-- Homogeneity of `modeCoord`. -/
theorem modeCoord_smul (ε k : ℝ) (c : ℂ) (v : Fin 3 → ℂ) :
    modeCoord ε k (c • v) = c • modeCoord ε k v := by
  rw [modeCoord_def, modeCoord_def, Matrix.mulVec_smul]

/-- For `0 < ε` and `k ≠ 0`, `modeCoord ε k` sends `eigVec ε k j` to the `j`-th basis vector. -/
theorem modeCoord_eigVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (j : Fin 3) :
    modeCoord ε k (eigVec ε k j) = Pi.single j 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_eigMatrix hε hk)
  rw [modeCoord_def, ← eigMatrix_mulVec_single ε k j, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Spectral projection onto `slowManifold ε k` parallel to `fastManifold ε k`. -/
def slowProj (ε k : ℝ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := modeCoord ε k v 0 • eigVec ε k 0 + modeCoord ε k v 1 • eigVec ε k 1
  map_add' u v := by simp only [modeCoord_add, Pi.add_apply, add_smul]; abel
  map_smul' c v := by
    simp only [modeCoord_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

/-- Definitional formula for `slowProj`. -/
theorem slowProj_def (ε k : ℝ) (v : Fin 3 → ℂ) :
    slowProj ε k v = modeCoord ε k v 0 • eigVec ε k 0 + modeCoord ε k v 1 • eigVec ε k 1 := rfl

@[simp, grind =]
theorem slowProj_apply (ε k : ℝ) (v : Fin 3 → ℂ) :
    slowProj ε k v = modeCoord ε k v 0 • eigVec ε k 0 + modeCoord ε k v 1 • eigVec ε k 1 := rfl

/-- Spectral projection onto `fastManifold ε k` parallel to `slowManifold ε k`. -/
def fastProj (ε k : ℝ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := modeCoord ε k v 2 • eigVec ε k 2
  map_add' u v := by simp only [modeCoord_add, Pi.add_apply, add_smul]
  map_smul' c v := by
    simp only [modeCoord_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]

/-- Definitional formula for `fastProj`. -/
theorem fastProj_def (ε k : ℝ) (v : Fin 3 → ℂ) :
    fastProj ε k v = modeCoord ε k v 2 • eigVec ε k 2 := rfl

@[simp, grind =]
theorem fastProj_apply (ε k : ℝ) (v : Fin 3 → ℂ) :
    fastProj ε k v = modeCoord ε k v 2 • eigVec ε k 2 := rfl

/-- Complementary spectral projection identity `slowProj ε k v + fastProj ε k v = v` for `0 < ε`
and `k ≠ 0`. -/
theorem slowProj_add_fastProj {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    slowProj ε k v + fastProj ε k v = v := by
  rw [slowProj_def, fastProj_def]
  exact (eq_sum_modeCoord hε hk v).symm

/-- The image of `slowProj ε k` always lies in `slowManifold ε k`. -/
theorem slowProj_mem_slowManifold (ε k : ℝ) (v : Fin 3 → ℂ) :
    slowProj ε k v ∈ slowManifold ε k :=
  (mem_slowManifold_iff ε k _).mpr ⟨modeCoord ε k v 0, modeCoord ε k v 1, slowProj_def ε k v⟩

/-- The image of `fastProj ε k` always lies in `fastManifold ε k`. -/
theorem fastProj_mem_fastManifold (ε k : ℝ) (v : Fin 3 → ℂ) :
    fastProj ε k v ∈ fastManifold ε k :=
  (mem_fastManifold_iff ε k _).mpr ⟨modeCoord ε k v 2, fastProj_def ε k v⟩

/-- Action of `slowProj` on the eigenvectors `eigVec ε k j` for `0 < ε` and `k ≠ 0`. -/
theorem slowProj_eigVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (j : Fin 3) :
    slowProj ε k (eigVec ε k j) = if j = 2 then 0 else eigVec ε k j := by
  rw [slowProj_def, modeCoord_eigVec hε hk j]
  fin_cases j <;> simp

/-- Action of `fastProj` on the eigenvectors `eigVec ε k j` for `0 < ε` and `k ≠ 0`. -/
theorem fastProj_eigVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (j : Fin 3) :
    fastProj ε k (eigVec ε k j) = if j = 2 then eigVec ε k 2 else 0 := by
  rw [fastProj_def, modeCoord_eigVec hε hk j]
  fin_cases j <;> simp

/-- Characterization of `slowManifold ε k` as the fixed subspace of `slowProj ε k`. -/
theorem slowProj_eq_self_iff {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    v ∈ slowManifold ε k ↔ slowProj ε k v = v := by
  constructor
  · intro hv
    rw [mem_slowManifold_iff] at hv
    obtain ⟨c₁, c₂, rfl⟩ := hv
    rw [map_add, map_smul, map_smul, slowProj_eigVec hε hk 0, slowProj_eigVec hε hk 1]
    simp only [Fin.reduceEq, ↓reduceIte]
  · intro h
    rw [← h]
    exact slowProj_mem_slowManifold ε k v

/-- Characterization of `fastManifold ε k` as the fixed subspace of `fastProj ε k`. -/
theorem fastProj_eq_self_iff {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    v ∈ fastManifold ε k ↔ fastProj ε k v = v := by
  constructor
  · intro hv
    rw [mem_fastManifold_iff] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [map_smul, fastProj_eigVec hε hk 2]
    simp only [↓reduceIte]
  · intro h
    rw [← h]
    exact fastProj_mem_fastManifold ε k v

/-- `slowProj ε k` vanishes on `fastManifold ε k` for `0 < ε` and `k ≠ 0`. -/
theorem slowProj_eq_zero_of_mem_fastManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {v : Fin 3 → ℂ} (hv : v ∈ fastManifold ε k) : slowProj ε k v = 0 := by
  have hsum := slowProj_add_fastProj hε hk v
  rw [(fastProj_eq_self_iff hε hk v).mp hv] at hsum
  exact add_eq_right.mp hsum

/-- `fastProj ε k` vanishes on `slowManifold ε k` for `0 < ε` and `k ≠ 0`. -/
theorem fastProj_eq_zero_of_mem_slowManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {v : Fin 3 → ℂ} (hv : v ∈ slowManifold ε k) : fastProj ε k v = 0 := by
  have hsum := slowProj_add_fastProj hε hk v
  rw [(slowProj_eq_self_iff hε hk v).mp hv] at hsum
  exact add_eq_left.mp hsum

/-- `slowManifold ε k` and `fastManifold ε k` are complementary submodules of `ℂ³` for `0 < ε`
and `k ≠ 0`. -/
theorem isCompl_slowManifold_fastManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    IsCompl (slowManifold ε k) (fastManifold ε k) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]; ext v; simp only [Submodule.mem_inf, Submodule.mem_bot]
    exact ⟨fun ⟨hs, hf⟩ ↦ (fastProj_eq_zero_of_mem_slowManifold hε hk hs).symm.trans
        ((fastProj_eq_self_iff hε hk v).mp hf) |>.symm,
      fun h ↦ h ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
  · rw [codisjoint_iff, eq_top_iff]; intro v _
    rw [← slowProj_add_fastProj hε hk v]
    exact Submodule.add_mem_sup (slowProj_mem_slowManifold ε k v)
      (fastProj_mem_fastManifold ε k v)

/-- For `0 < ε` and `k ≠ 0`, `slowManifold ε k` has complex dimension `2`. -/
theorem finrank_slowManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    Module.finrank ℂ (slowManifold ε k) = 2 := by
  let f : Fin 2 → Fin 3 → ℂ := fun i ↦ eigVec ε k i.castSucc
  have hli : LinearIndependent ℂ f :=
    (linearIndependent_eigVec hε hk).comp Fin.castSucc (@Fin.castSucc_injective 2)
  have hspan : Submodule.span ℂ (Set.range f) = slowManifold ε k := by
    rw [slowManifold_def]; congr 1; ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.castSucc_zero, Fin.castSucc_one, eq_comm, f]
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- For all `ε, k : ℝ`, `fastManifold ε k` has complex dimension `1`. -/
theorem finrank_fastManifold (ε k : ℝ) : Module.finrank ℂ (fastManifold ε k) = 1 := by
  have hne : eigVec ε k 2 ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [eigVec_two] using congrFun h0 (2 : Fin 3))
  rw [fastManifold_def, finrank_span_singleton hne]

/-- Invariance of `slowManifold ε k` under `gradMatrix ε k *ᵥ ·` for `0 < ε` and `k ≠ 0`. -/
theorem gradMatrix_mulVec_mem_slowManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {v : Fin 3 → ℂ} (hv : v ∈ slowManifold ε k) :
    gradMatrix ε k *ᵥ v ∈ slowManifold ε k := by
  rw [mem_slowManifold_iff] at hv ⊢; obtain ⟨c₁, c₂, rfl⟩ := hv
  refine ⟨c₁ * gradMode ε k 0, c₂ * gradMode ε k 1, ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    gradMatrix_mulVec_eigVec hε hk 0, gradMatrix_mulVec_eigVec hε hk 1, smul_smul, smul_smul]

/-- Invariance of `fastManifold ε k` under `gradMatrix ε k *ᵥ ·` for `0 < ε` and `k ≠ 0`. -/
theorem gradMatrix_mulVec_mem_fastManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {v : Fin 3 → ℂ} (hv : v ∈ fastManifold ε k) :
    gradMatrix ε k *ᵥ v ∈ fastManifold ε k := by
  rw [mem_fastManifold_iff] at hv ⊢; obtain ⟨c, rfl⟩ := hv
  refine ⟨c * gradMode ε k 2, ?_⟩
  rw [Matrix.mulVec_smul, gradMatrix_mulVec_eigVec hε hk 2, smul_smul]

/-- `slowProj ε k` commutes with `gradMatrix ε k *ᵥ ·` for `0 < ε` and `k ≠ 0`. -/
theorem slowProj_gradMatrix_mulVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    slowProj ε k (gradMatrix ε k *ᵥ v) = gradMatrix ε k *ᵥ slowProj ε k v := by
  conv_lhs => rw [← slowProj_add_fastProj hε hk v]
  rw [Matrix.mulVec_add, map_add, (slowProj_eq_self_iff hε hk _).mp
      (gradMatrix_mulVec_mem_slowManifold hε hk (slowProj_mem_slowManifold ε k v)),
    slowProj_eq_zero_of_mem_fastManifold hε hk
      (gradMatrix_mulVec_mem_fastManifold hε hk (fastProj_mem_fastManifold ε k v)), add_zero]

/-- `fastProj ε k` commutes with `gradMatrix ε k *ᵥ ·` for `0 < ε` and `k ≠ 0`. -/
theorem fastProj_gradMatrix_mulVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    fastProj ε k (gradMatrix ε k *ᵥ v) = gradMatrix ε k *ᵥ fastProj ε k v := by
  conv_lhs => rw [← slowProj_add_fastProj hε hk v]
  rw [Matrix.mulVec_add, map_add, fastProj_eq_zero_of_mem_slowManifold hε hk
      (gradMatrix_mulVec_mem_slowManifold hε hk (slowProj_mem_slowManifold ε k v)),
    (fastProj_eq_self_iff hε hk _).mp
      (gradMatrix_mulVec_mem_fastManifold hε hk (fastProj_mem_fastManifold ε k v)), zero_add]

private lemma exp_smul_gradMatrix_eq {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • gradMatrix ε k) =
      eigMatrix ε k * Matrix.diagonal (fun j ↦ Complex.exp ((t : ℂ) * gradMode ε k j)) *
        (eigMatrix ε k)⁻¹ := by
  have hunit := isUnit_eigMatrix hε hk
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hconj_L : gradMatrix ε k =
      eigMatrix ε k * Matrix.diagonal (gradMode ε k) * (eigMatrix ε k)⁻¹ := by
    rw [← gradMatrix_mul_eigMatrix hε hk, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.mul_one]
  have hsmul : t • gradMatrix ε k =
      eigMatrix ε k * Matrix.diagonal (fun j ↦ (t : ℂ) * gradMode ε k j) * (eigMatrix ε k)⁻¹ := by
    rw [hconj_L, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  rw [hsmul, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal]
  congr 2; ext j; rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- Action of the matrix exponential `exp (t • gradMatrix ε k)` on the eigenvector `eigVec ε k j`
for `0 < ε` and `k ≠ 0`. -/
theorem exp_smul_gradMatrix_mulVec_eigVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (t : ℝ)
    (j : Fin 3) :
    NormedSpace.exp (t • gradMatrix ε k) *ᵥ eigVec ε k j =
      Complex.exp ((t : ℂ) * gradMode ε k j) • eigVec ε k j := by
  rw [exp_smul_gradMatrix_eq hε hk t, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change eigMatrix ε k *ᵥ (Matrix.diagonal (fun m ↦ Complex.exp ((t : ℂ) * gradMode ε k m)) *ᵥ
    modeCoord ε k (eigVec ε k j)) = _
  rw [modeCoord_eigVec hε hk j]
  have hdiag : Matrix.diagonal (fun m ↦ Complex.exp ((t : ℂ) * gradMode ε k m)) *ᵥ
      Pi.single j (1 : ℂ) = Complex.exp ((t : ℂ) * gradMode ε k j) • Pi.single j 1 := by
    ext i; rw [Matrix.mulVec_diagonal]; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mulVec_smul, eigMatrix_mulVec_single]

/-- Invariance of `slowManifold ε k` under `NormedSpace.exp (t • gradMatrix ε k) *ᵥ ·` for
`0 < ε` and `k ≠ 0`. -/
theorem exp_smul_gradMatrix_mulVec_mem_slowManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (t : ℝ)
    {v : Fin 3 → ℂ} (hv : v ∈ slowManifold ε k) :
    NormedSpace.exp (t • gradMatrix ε k) *ᵥ v ∈ slowManifold ε k := by
  rw [mem_slowManifold_iff] at hv ⊢; obtain ⟨c₁, c₂, rfl⟩ := hv
  refine ⟨c₁ * Complex.exp ((t : ℂ) * gradMode ε k 0),
    c₂ * Complex.exp ((t : ℂ) * gradMode ε k 1), ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    exp_smul_gradMatrix_mulVec_eigVec hε hk t 0, exp_smul_gradMatrix_mulVec_eigVec hε hk t 1,
    smul_smul, smul_smul]

/-- Invariance of `fastManifold ε k` under `NormedSpace.exp (t • gradMatrix ε k) *ᵥ ·` for
`0 < ε` and `k ≠ 0`. -/
theorem exp_smul_gradMatrix_mulVec_mem_fastManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (t : ℝ)
    {v : Fin 3 → ℂ} (hv : v ∈ fastManifold ε k) :
    NormedSpace.exp (t • gradMatrix ε k) *ᵥ v ∈ fastManifold ε k := by
  rw [mem_fastManifold_iff] at hv ⊢; obtain ⟨c, rfl⟩ := hv
  refine ⟨c * Complex.exp ((t : ℂ) * gradMode ε k 2), ?_⟩
  rw [Matrix.mulVec_smul, exp_smul_gradMatrix_mulVec_eigVec hε hk t 2, smul_smul]

/-- `slowProj ε k` commutes with `NormedSpace.exp (t • gradMatrix ε k) *ᵥ ·` for `0 < ε` and
`k ≠ 0`. -/
theorem slowProj_exp_smul_gradMatrix_mulVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (t : ℝ)
    (v : Fin 3 → ℂ) :
    slowProj ε k (NormedSpace.exp (t • gradMatrix ε k) *ᵥ v) =
      NormedSpace.exp (t • gradMatrix ε k) *ᵥ slowProj ε k v := by
  conv_lhs => rw [← slowProj_add_fastProj hε hk v]
  rw [Matrix.mulVec_add, map_add, (slowProj_eq_self_iff hε hk _).mp
      (exp_smul_gradMatrix_mulVec_mem_slowManifold hε hk t (slowProj_mem_slowManifold ε k v)),
    slowProj_eq_zero_of_mem_fastManifold hε hk
      (exp_smul_gradMatrix_mulVec_mem_fastManifold hε hk t (fastProj_mem_fastManifold ε k v)),
    add_zero]

/-- `fastProj ε k` commutes with `NormedSpace.exp (t • gradMatrix ε k) *ᵥ ·` for `0 < ε` and
`k ≠ 0`. -/
theorem fastProj_exp_smul_gradMatrix_mulVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (t : ℝ)
    (v : Fin 3 → ℂ) :
    fastProj ε k (NormedSpace.exp (t • gradMatrix ε k) *ᵥ v) =
      NormedSpace.exp (t • gradMatrix ε k) *ᵥ fastProj ε k v := by
  conv_lhs => rw [← slowProj_add_fastProj hε hk v]
  rw [Matrix.mulVec_add, map_add, fastProj_eq_zero_of_mem_slowManifold hε hk
      (exp_smul_gradMatrix_mulVec_mem_slowManifold hε hk t (slowProj_mem_slowManifold ε k v)),
    (fastProj_eq_self_iff hε hk _).mp
      (exp_smul_gradMatrix_mulVec_mem_fastManifold hε hk t (fastProj_mem_fastManifold ε k v)),
    zero_add]

private lemma ofReal_hasDerivAt (t : ℝ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 t :=
  Complex.ofRealCLM.hasFDerivAt.hasDerivAt

section MatrixExpODE
open scoped Matrix.Norms.L2Operator

private noncomputable def mulVecCLM {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    { toFun := fun M ↦
        let g : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) :=
          { toFun := fun v ↦ M *ᵥ v
            map_add' := fun u v ↦ Matrix.mulVec_add M u v
            map_smul' := fun r v ↦ by
              ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul,
                mul_left_comm] }
        g.toContinuousLinearMap
      map_add' := fun A B ↦ by ext v i; simp [Matrix.add_mulVec]
      map_smul' := fun r A ↦ by
        ext v i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_assoc] }
  f.toContinuousLinearMap

private lemma exp_smul_neg_mul_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  have hcomm : Commute (t • A) ((-t) • A) := ((Commute.refl A).smul_left t).smul_right (-t)
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

/-- Uniqueness representation for any solution `y` of `IsGradFreqODESolution ε k`:
`y t = NormedSpace.exp (t • gradMatrix ε k) *ᵥ y 0`. -/
theorem isGradFreqODESolution_eq_exp_mulVec (ε k : ℝ) {y : ℝ → Fin 3 → ℂ}
    (hy : IsGradFreqODESolution ε k y) (t : ℝ) :
    y t = NormedSpace.exp (t • gradMatrix ε k) *ᵥ y 0 := by
  rw [isGradFreqODESolution_def] at hy
  let A := gradMatrix ε k
  let z : ℝ → Fin 3 → ℂ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ y s
  have hderiv : ∀ s : ℝ, HasDerivAt z 0 s := fun s ↦ by
    have hE_c : HasDerivAt (fun u : ℂ ↦ NormedSpace.exp (u • (-A)))
        (NormedSpace.exp ((s : ℂ) • (-A)) * (-A)) (s : ℂ) :=
      hasDerivAt_exp_smul_const (-A) (s : ℂ)
    have hE : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
        (NormedSpace.exp ((-s) • A) * (-A)) s := by
      simpa [Function.comp_def, Complex.coe_smul, smul_neg, neg_smul] using
        hE_c.scomp s (ofReal_hasDerivAt s)
    refine ((mulVecCLM.hasFDerivAt.comp_hasDerivAt s hE).clm_apply (hy s)).congr_deriv ?_
    change (NormedSpace.exp ((-s) • A) * (-A)) *ᵥ y s +
        NormedSpace.exp ((-s) • A) *ᵥ (A *ᵥ y s) = 0
    rw [Matrix.mul_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have hz0 : z 0 = y 0 := by
    simp only [z, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  rw [hz0] at hconst
  calc y t = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) *ᵥ y t := by
        rw [exp_smul_neg_mul_exp A t, Matrix.one_mulVec]
    _ = NormedSpace.exp (t • A) *ᵥ z t := by rw [← Matrix.mulVec_mulVec]
    _ = NormedSpace.exp (t • A) *ᵥ y 0 := by rw [hconst]

end MatrixExpODE

/-- Any solution of `IsGradFreqODESolution ε k` starting in `slowManifold ε k` stays in
`slowManifold ε k` for all time `t : ℝ`. -/
theorem isGradFreqODESolution_mem_slowManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {y : ℝ → Fin 3 → ℂ} (hy : IsGradFreqODESolution ε k y) (hy0 : y 0 ∈ slowManifold ε k)
    (t : ℝ) : y t ∈ slowManifold ε k :=
  (isGradFreqODESolution_eq_exp_mulVec ε k hy t).symm ▸
    exp_smul_gradMatrix_mulVec_mem_slowManifold hε hk t hy0

/-- Any solution of `IsGradFreqODESolution ε k` starting in `fastManifold ε k` stays in
`fastManifold ε k` for all time `t : ℝ`. -/
theorem isGradFreqODESolution_mem_fastManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {y : ℝ → Fin 3 → ℂ} (hy : IsGradFreqODESolution ε k y) (hy0 : y 0 ∈ fastManifold ε k)
    (t : ℝ) : y t ∈ fastManifold ε k :=
  (isGradFreqODESolution_eq_exp_mulVec ε k hy t).symm ▸
    exp_smul_gradMatrix_mulVec_mem_fastManifold hε hk t hy0

/-- Conjugation symmetry of `modeCoord`: complex conjugation negates `k` and swaps the two
acoustic coordinates `0 ↔ 1` while preserving coordinate `2`. -/
theorem modeCoord_star {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    modeCoord ε (-k) (star v) 0 = star (modeCoord ε k v 1) ∧
    modeCoord ε (-k) (star v) 1 = star (modeCoord ε k v 0) ∧
    modeCoord ε (-k) (star v) 2 = star (modeCoord ε k v 2) := by
  have hneg : -k ≠ 0 := neg_ne_zero.mpr hk
  have hstar : star v =
      star (modeCoord ε k v 1) • eigVec ε (-k) 0 +
      star (modeCoord ε k v 0) • eigVec ε (-k) 1 +
      star (modeCoord ε k v 2) • eigVec ε (-k) 2 := by
    have hsv := congrArg star (eq_sum_modeCoord hε hk v)
    have h0 : star (eigVec ε k 0) = eigVec ε (-k) 1 := funext (eigVec_zero_conj_symm ε k)
    have h1 : star (eigVec ε k 1) = eigVec ε (-k) 0 := funext (eigVec_one_conj_symm ε k)
    have h2 : star (eigVec ε k 2) = eigVec ε (-k) 2 := funext (eigVec_two_conj_symm ε k)
    rw [star_add, star_add, star_smul, star_smul, star_smul, h0, h1, h2] at hsv
    rw [hsv]
    abel
  have hmc : modeCoord ε (-k) (star v) =
      star (modeCoord ε k v 1) • Pi.single 0 (1 : ℂ) +
      star (modeCoord ε k v 0) • Pi.single 1 (1 : ℂ) +
      star (modeCoord ε k v 2) • Pi.single 2 (1 : ℂ) := by
    rw [hstar, modeCoord_add, modeCoord_add, modeCoord_smul, modeCoord_smul, modeCoord_smul,
      modeCoord_eigVec hε hneg 0, modeCoord_eigVec hε hneg 1, modeCoord_eigVec hε hneg 2]
  have h0 := congrFun hmc 0
  have h1 := congrFun hmc 1
  have h2 := congrFun hmc 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- Wave-number conjugation symmetry of the slow spectral projection:
`star (slowProj ε k v) = slowProj ε (-k) (star v)`. -/
theorem slowProj_star {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    star (slowProj ε k v) = slowProj ε (-k) (star v) := by
  have hm := modeCoord_star hε hk v
  have h0 : star (eigVec ε k 0) = eigVec ε (-k) 1 := funext (eigVec_zero_conj_symm ε k)
  have h1 : star (eigVec ε k 1) = eigVec ε (-k) 0 := funext (eigVec_one_conj_symm ε k)
  rw [slowProj_def, slowProj_def, star_add, star_smul, star_smul, h0, h1, hm.1, hm.2.1]
  abel

/-- Wave-number conjugation symmetry of the fast spectral projection:
`star (fastProj ε k v) = fastProj ε (-k) (star v)`. -/
theorem fastProj_star {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    star (fastProj ε k v) = fastProj ε (-k) (star v) := by
  have hm := modeCoord_star hε hk v
  have h2 : star (eigVec ε k 2) = eigVec ε (-k) 2 := funext (eigVec_two_conj_symm ε k)
  rw [fastProj_def, fastProj_def, star_smul, h2, hm.2.2]

private lemma modeCoord_gradMatrix_mulVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    (v : Fin 3 → ℂ) (j : Fin 3) :
    modeCoord ε k (gradMatrix ε k *ᵥ v) j = gradMode ε k j * modeCoord ε k v j := by
  have hL : gradMatrix ε k *ᵥ v =
      (modeCoord ε k v 0 * gradMode ε k 0) • eigVec ε k 0 +
      (modeCoord ε k v 1 * gradMode ε k 1) • eigVec ε k 1 +
      (modeCoord ε k v 2 * gradMode ε k 2) • eigVec ε k 2 := by
    conv_lhs => rw [eq_sum_modeCoord hε hk v]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, gradMatrix_mulVec_eigVec hε hk 0, gradMatrix_mulVec_eigVec hε hk 1,
      gradMatrix_mulVec_eigVec hε hk 2, smul_smul, smul_smul, smul_smul]
  rw [hL, modeCoord_add, modeCoord_add, modeCoord_smul, modeCoord_smul, modeCoord_smul,
    modeCoord_eigVec hε hk 0, modeCoord_eigVec hε hk 1, modeCoord_eigVec hε hk 2]
  fin_cases j <;> simp [mul_comm]

private lemma inv_sub_mode2_contradiction {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {W : Submodule ℂ (Fin 3 → ℂ)} (hinv : ∀ v ∈ W, gradMatrix ε k *ᵥ v ∈ W)
    (hv2 : eigVec ε k 2 ∉ W) {i j : Fin 2} (hij : i ≠ j) (hi : eigVec ε k i.castSucc ∈ W)
    {w : Fin 3 → ℂ} (hw : w ∈ W) (hc2 : modeCoord ε k w 2 ≠ 0) : False := by
  have hj2 : j.castSucc ≠ 2 := by fin_cases j <;> decide
  have hne_eig : gradMode ε k j.castSucc ≠ gradMode ε k 2 :=
    fun h ↦ hj2 ((gradMode_injective hε hk) h)
  let w₁ : Fin 3 → ℂ := (modeCoord ε k w 2)⁻¹ • w
  have hw₁ : w₁ ∈ W := W.smul_mem _ hw
  have hw₁_2 : modeCoord ε k w₁ 2 = 1 := by
    simp only [w₁, modeCoord_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc2]
  let w' : Fin 3 → ℂ := w₁ - modeCoord ε k w₁ i.castSucc • eigVec ε k i.castSucc
  have hw' : w' ∈ W := W.sub_mem hw₁ (W.smul_mem _ hi)
  have hw'_2 : modeCoord ε k w' 2 = 1 := by
    have hci : modeCoord ε k (eigVec ε k i.castSucc) 2 = 0 := by
      rw [modeCoord_eigVec hε hk]; simp [show (2 : Fin 3) ≠ i.castSucc by fin_cases i <;> decide]
    simp only [w', sub_eq_add_neg, modeCoord_add, Pi.add_apply, ← neg_smul, modeCoord_smul,
      Pi.smul_apply, smul_eq_mul, hci, mul_zero, add_zero, hw₁_2]
  have hw'_i : modeCoord ε k w' i.castSucc = 0 := by
    have hci : modeCoord ε k (eigVec ε k i.castSucc) i.castSucc = 1 := by
      rw [modeCoord_eigVec hε hk]; simp
    simp only [w', sub_eq_add_neg, modeCoord_add, Pi.add_apply, ← neg_smul, modeCoord_smul,
      Pi.smul_apply, smul_eq_mul, hci]; ring
  have hw'_sum : w' = modeCoord ε k w' j.castSucc • eigVec ε k j.castSucc + eigVec ε k 2 := by
    have h012 := eq_sum_modeCoord hε hk w'
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact absurd rfl hij
    · simp only [Fin.castSucc_zero, Fin.castSucc_one] at hw'_i ⊢
      rw [hw'_i, zero_smul, zero_add, hw'_2, one_smul] at h012; exact h012
    · simp only [Fin.castSucc_one, Fin.castSucc_zero] at hw'_i ⊢
      rw [hw'_i, zero_smul, add_zero, hw'_2, one_smul] at h012; exact h012
    · exact absurd rfl hij
  have hLw' := W.sub_mem (hinv w' hw') (W.smul_mem (gradMode ε k 2) hw')
  have hdiff : gradMatrix ε k *ᵥ w' - gradMode ε k 2 • w' =
      (modeCoord ε k w' j.castSucc * (gradMode ε k j.castSucc - gradMode ε k 2)) •
        eigVec ε k j.castSucc := by
    conv_lhs => rw [hw'_sum]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, gradMatrix_mulVec_eigVec hε hk,
      gradMatrix_mulVec_eigVec hε hk 2, smul_add, smul_smul, smul_smul]; module
  rw [hdiff] at hLw'
  by_cases ha : modeCoord ε k w' j.castSucc = 0
  · rw [ha, zero_smul, zero_add] at hw'_sum; exact hv2 (hw'_sum ▸ hw')
  · have hcoeff := mul_ne_zero ha (sub_ne_zero.mpr hne_eig)
    have hsm := W.smul_mem
      (modeCoord ε k w' j.castSucc * (gradMode ε k j.castSucc - gradMode ε k 2))⁻¹ hLw'
    rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hsm
    have hsub := eq_sub_of_add_eq' hw'_sum.symm
    exact hv2 (hsub ▸ W.sub_mem hw' (W.smul_mem _ hsm))

/-- Uniqueness of the `2`-dimensional `gradMatrix ε k`-invariant subspace avoiding `eigVec ε k 2`:
any `2`-dimensional `gradMatrix ε k`-invariant subspace `W` with `eigVec ε k 2 ∉ W` equals
`slowManifold ε k`. -/
theorem slowManifold_eq_of_finrank_two_of_invariant {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {W : Submodule ℂ (Fin 3 → ℂ)} (hdim : Module.finrank ℂ W = 2)
    (hinv : ∀ v ∈ W, gradMatrix ε k *ᵥ v ∈ W) (hv2 : eigVec ε k 2 ∉ W) :
    W = slowManifold ε k := by
  by_cases hzero : ∀ w ∈ W, modeCoord ε k w 2 = 0
  · refine Submodule.eq_of_le_of_finrank_eq (fun w hw ↦ ?_)
        (by rw [hdim, finrank_slowManifold hε hk])
    rw [slowProj_eq_self_iff hε hk w]
    have hsum := slowProj_add_fastProj hε hk w
    have hf0 : fastProj ε k w = 0 := by rw [fastProj_def, hzero w hw, zero_smul]
    rwa [hf0, add_zero] at hsum
  · exfalso; push Not at hzero; obtain ⟨w, hw, hwc2⟩ := hzero
    let φ : W →ₗ[ℂ] ℂ :=
      { toFun := fun u ↦ modeCoord ε k u 2
        map_add' := fun u v ↦ by simp only [Submodule.coe_add, modeCoord_add, Pi.add_apply]
        map_smul' := fun c u ↦ by
          simp only [SetLike.val_smul, modeCoord_smul, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply] }
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]; intro c _; refine ⟨(c * (modeCoord ε k w 2)⁻¹) • ⟨w, hw⟩, ?_⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, modeCoord_smul,
        Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hwc2, mul_one]
    have hker_dim : Module.finrank ℂ (LinearMap.ker φ) = 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      rw [hsurj, finrank_top, Module.finrank_self ℂ, hdim] at hrk; omega
    have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_dim; omega
    obtain ⟨u, hu_ker, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have huW : (u : Fin 3 → ℂ) ∈ W := u.2
    have hu_ne : (u : Fin 3 → ℂ) ≠ 0 := fun h0 ↦ hu0 (Subtype.ext h0)
    have hu_m2 : modeCoord ε k (u : Fin 3 → ℂ) 2 = 0 := hu_ker
    let Lu : W := ⟨gradMatrix ε k *ᵥ (u : Fin 3 → ℂ), hinv _ huW⟩
    have hLu_ker : Lu ∈ LinearMap.ker φ := by
      change modeCoord ε k (gradMatrix ε k *ᵥ (u : Fin 3 → ℂ)) 2 = 0
      rw [modeCoord_gradMatrix_mulVec hε hk, hu_m2, mul_zero]
    have hspan_ker : LinearMap.ker φ = Submodule.span ℂ {u} :=
      (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by simp [hu_ker]))
        (by rw [finrank_span_singleton hu0, hker_dim])).symm
    obtain ⟨μ, hμ_sub⟩ := Submodule.mem_span_singleton.mp (hspan_ker ▸ hLu_ker)
    have hμ : gradMatrix ε k *ᵥ (u : Fin 3 → ℂ) = μ • (u : Fin 3 → ℂ) :=
      congrArg Subtype.val hμ_sub.symm
    have hmc_eq : ∀ j : Fin 3,
        modeCoord ε k (u : Fin 3 → ℂ) j * gradMode ε k j = modeCoord ε k (u : Fin 3 → ℂ) j * μ :=
      fun j ↦ by
        have hj := congrFun (congrArg (modeCoord ε k) hμ) j
        rw [modeCoord_gradMatrix_mulVec hε hk, modeCoord_smul, Pi.smul_apply, smul_eq_mul,
          mul_comm (gradMode ε k j), mul_comm μ] at hj; exact hj
    have hboth : ¬ (modeCoord ε k (u : Fin 3 → ℂ) 0 ≠ 0 ∧
        modeCoord ε k (u : Fin 3 → ℂ) 1 ≠ 0) := fun ⟨h0, h1⟩ ↦
      lambdaAc_ne_lambdaAcConj hε hk
        ((mul_left_cancel₀ h0 (hmc_eq 0)).trans (mul_left_cancel₀ h1 (hmc_eq 1)).symm)
    have hsum := eq_sum_modeCoord hε hk (u : Fin 3 → ℂ)
    rw [hu_m2, zero_smul, add_zero] at hsum
    by_cases hm0 : modeCoord ε k (u : Fin 3 → ℂ) 0 = 0
    · set c1 := modeCoord ε k (u : Fin 3 → ℂ) 1
      have hm1 : c1 ≠ 0 := fun hm1 ↦ by
        rw [hm0, hm1, zero_smul, zero_smul, zero_add] at hsum; exact hu_ne hsum
      have hsm := W.smul_mem c1⁻¹ huW
      rw [hsum, hm0, zero_smul, zero_add, smul_smul, inv_mul_cancel₀ hm1, one_smul] at hsm
      exact inv_sub_mode2_contradiction hε hk hinv hv2 (i := 1) (j := 0) (by decide) hsm hw hwc2
    · set c0 := modeCoord ε k (u : Fin 3 → ℂ) 0
      have hm1 : modeCoord ε k (u : Fin 3 → ℂ) 1 = 0 := by by_contra h1; exact hboth ⟨hm0, h1⟩
      have hsm := W.smul_mem c0⁻¹ huW
      rw [hsum, hm1, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hm0, one_smul] at hsm
      exact inv_sub_mode2_contradiction hε hk hinv hv2 (i := 0) (j := 1) (by decide) hsm hw hwc2

/-- Every eigenvector `(lam, v)` lying in `slowManifold ε k` satisfies `-5 / (9 * ε) < lam.re`
(in fact `-2 / (9 * ε) < lam.re`). -/
theorem slowManifold_eigenvector_decay_gt {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {lam : ℂ} {v : Fin 3 → ℂ} (hv0 : v ≠ 0) (hv : v ∈ slowManifold ε k)
    (heig : gradMatrix ε k *ᵥ v = lam • v) :
    -5 / (9 * ε) < lam.re := by
  have hmc0 := congrFun (congrArg (modeCoord ε k) heig) 0
  have hmc1 := congrFun (congrArg (modeCoord ε k) heig) 1
  rw [modeCoord_gradMatrix_mulVec hε hk, modeCoord_smul, Pi.smul_apply, smul_eq_mul] at hmc0 hmc1
  have h2 : modeCoord ε k v 2 = 0 := by
    have hf0 := fastProj_eq_zero_of_mem_slowManifold hε hk hv
    rw [fastProj_def] at hf0
    have hf2 := congrFun hf0 2
    simpa only [Pi.smul_apply, smul_eq_mul, eigVec_two, mul_one, Pi.zero_apply] using hf2
  have hgap : -5 / (9 * ε) < -2 / (9 * ε) := by
    have hpos : 0 < (9 * ε)⁻¹ := by positivity
    linarith [show -5 / (9 * ε) = -5 * (9 * ε)⁻¹ by ring,
      show -2 / (9 * ε) = -2 * (9 * ε)⁻¹ by ring]
  have hlam : lam = gradMode ε k 0 ∨ lam = gradMode ε k 1 := by
    by_cases c0 : modeCoord ε k v 0 = 0
    · by_cases c1 : modeCoord ε k v 1 = 0
      · exfalso; have hvsum := eq_sum_modeCoord hε hk v
        rw [c0, c1, h2, zero_smul, zero_smul, zero_smul, zero_add, add_zero] at hvsum
        exact hv0 hvsum
      · exact Or.inr (mul_right_cancel₀ c1 hmc1).symm
    · exact Or.inl (mul_right_cancel₀ c0 hmc0).symm
  rcases hlam with rfl | rfl
  · rw [gradMode_zero]; exact lt_trans hgap (neg_two_ninths_lt_lambdaAc_re hε k)
  · rw [gradMode_one, lambdaAcConj_re]
    have hre : (lambdaAc ε k).re = -(ε⁻¹ + lambdaDiff ε k) / 2 := lambdaAc_re ε k
    linarith [neg_two_ninths_lt_lambdaAc_re hε k]

/-- Spectral-gap characterization of `slowManifold ε k`: any `2`-dimensional
`gradMatrix ε k`-invariant subspace whose eigenvectors all satisfy `lam.re > -5 / (9 * ε)`
equals `slowManifold ε k`. -/
theorem slowManifold_unique_invariant_min_decay {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {W : Submodule ℂ (Fin 3 → ℂ)} (hdim : Module.finrank ℂ W = 2)
    (hinv : ∀ v ∈ W, gradMatrix ε k *ᵥ v ∈ W)
    (hdecay : ∀ (lam : ℂ) (v : Fin 3 → ℂ), v ≠ 0 → v ∈ W →
      gradMatrix ε k *ᵥ v = lam • v → -5 / (9 * ε) < lam.re) :
    W = slowManifold ε k := by
  refine slowManifold_eq_of_finrank_two_of_invariant hε hk hdim hinv ?_
  intro hv2
  have hne : eigVec ε k 2 ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [eigVec_two] using congrFun h0 (2 : Fin 3))
  have hlt := hdecay (lambdaDiff ε k : ℂ) (eigVec ε k 2) hne hv2
    (by simpa [gradMode_two] using gradMatrix_mulVec_eigVec hε hk 2)
  rw [Complex.ofReal_re] at hlt
  linarith [lambdaDiff_lt_neg_five_ninths hε k]

end SpectralManifolds

/-! ### 2. Slow Closure Functions `A(k^2, ε)` and `B(k^2, ε)` -/

section SlowClosureFunctions

/-- Common denominator `3 + 3 ε (λ₁ + λ₂) + ε² (3 λ₁ λ₂ - 4 k²)` of the slow spectral closure
functions `slowClosureA` and `slowClosureB`. -/
def slowDenom (ε k : ℝ) : ℝ :=
  3 + 3 * ε * ((lambdaAc ε k + lambdaAcConj ε k).re) +
    ε ^ 2 * (3 * (lambdaAc ε k * lambdaAcConj ε k).re - 4 * k ^ 2)

/-- Definitional formula for `slowDenom`. -/
theorem slowDenom_def (ε k : ℝ) :
    slowDenom ε k =
      3 + 3 * ε * ((lambdaAc ε k + lambdaAcConj ε k).re) +
        ε ^ 2 * (3 * (lambdaAc ε k * lambdaAcConj ε k).re - 4 * k ^ 2) := rfl

/-- Slow closure viscosity coefficient `A(k^2, ε)` on the slow spectral manifold. -/
def slowClosureA (ε k : ℝ) : ℝ :=
  -(4 * ε * (1 + ε * (lambdaAc ε k + lambdaAcConj ε k).re)) / slowDenom ε k

/-- Definitional formula for `slowClosureA`. -/
theorem slowClosureA_def (ε k : ℝ) :
    slowClosureA ε k =
      -(4 * ε * (1 + ε * (lambdaAc ε k + lambdaAcConj ε k).re)) / slowDenom ε k := rfl

/-- Slow closure capillarity coefficient `B(k^2, ε)` on the slow spectral manifold. -/
def slowClosureB (ε k : ℝ) : ℝ :=
  -(4 * ε ^ 2) / slowDenom ε k

/-- Definitional formula for `slowClosureB`. -/
theorem slowClosureB_def (ε k : ℝ) :
    slowClosureB ε k = -(4 * ε ^ 2) / slowDenom ε k := rfl

/-- `slowDenom ε k` is even in `k`. -/
theorem slowDenom_neg_k (ε k : ℝ) : slowDenom ε (-k) = slowDenom ε k := by
  rw [slowDenom_def, slowDenom_def, lambdaAc_neg_k, lambdaAcConj_neg_k, neg_sq]

/-- `slowClosureA ε k` is even in `k` (depends only on `k^2`). -/
theorem slowClosureA_neg_k (ε k : ℝ) : slowClosureA ε (-k) = slowClosureA ε k := by
  rw [slowClosureA_def, slowClosureA_def, lambdaAc_neg_k, lambdaAcConj_neg_k, slowDenom_neg_k]

/-- `slowClosureB ε k` is even in `k` (depends only on `k^2`). -/
theorem slowClosureB_neg_k (ε k : ℝ) : slowClosureB ε (-k) = slowClosureB ε k := by
  rw [slowClosureB_def, slowClosureB_def, slowDenom_neg_k]

private lemma lambdaAc_add_re_eq (ε k : ℝ) :
    (lambdaAc ε k + lambdaAcConj ε k).re = -(ε⁻¹ + lambdaDiff ε k) := by
  have h := congrArg Complex.re (lambdaAc_add_lambdaAcConj_eq ε k)
  rw [Complex.neg_re, Complex.ofReal_re] at h; exact h

private lemma lambdaAc_mul_re_eq {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    (lambdaAc ε k * lambdaAcConj ε k).re = 3 * k ^ 2 + (ε⁻¹ + lambdaDiff ε k) * lambdaDiff ε k := by
  have hv := vieta_pair_eigenvalues hε k
  have hcast : (3 * (k : ℂ) ^ 2 : ℂ) = ((3 * k ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [lambdaAc_add_lambdaAcConj_eq, hcast] at hv
  have hre := congrArg Complex.re hv
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_im, neg_zero, mul_zero, sub_zero] at hre
  rw [Complex.mul_re]; linarith

private lemma lambdaAc_mul_im_eq (ε k : ℝ) : (lambdaAc ε k * lambdaAcConj ε k).im = 0 := by
  simp only [Complex.mul_im, lambdaAc_re, lambdaAc_im, lambdaAcConj_re, lambdaAcConj_im]; ring

private lemma quad_lambdaDiff_ne_zero {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2 ≠ 0 := by
  have hsq : 0 < lambdaDiff ε k ^ 2 := sq_pos_of_ne_zero (lambdaDiff_ne_zero hε k); positivity

/-- Simplified positive expression `slowDenom ε k = ε^2 * (3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2)`
for `0 < ε`. -/
theorem slowDenom_eq {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    slowDenom ε k = ε ^ 2 * (3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2) := by
  rw [slowDenom_def, lambdaAc_add_re_eq, lambdaAc_mul_re_eq hε k]; field_simp [hε.ne']; ring

/-- Strict positivity of `slowDenom ε k` for all `0 < ε` and `k : ℝ`. -/
theorem slowDenom_pos {ε : ℝ} (hε : 0 < ε) (k : ℝ) : 0 < slowDenom ε k := by
  rw [slowDenom_eq hε k]
  have hsq : 0 < lambdaDiff ε k ^ 2 := sq_pos_of_ne_zero (lambdaDiff_ne_zero hε k); positivity

/-- Simplified rational formula `slowClosureA ε k = 4 * lambdaDiff ε k / (3 * lambdaDiff ε k ^ 2 +
5 * k ^ 2)` for `0 < ε`. -/
theorem slowClosureA_eq {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    slowClosureA ε k = 4 * lambdaDiff ε k / (3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2) := by
  rw [slowClosureA_def, slowDenom_eq hε k, lambdaAc_add_re_eq]
  field_simp [hε.ne', quad_lambdaDiff_ne_zero hε k]; ring

/-- Simplified rational formula `slowClosureB ε k = -4 / (3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2)`
for `0 < ε`. -/
theorem slowClosureB_eq {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    slowClosureB ε k = -4 / (3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2) := by
  rw [slowClosureB_def, slowDenom_eq hε k]; field_simp [hε.ne', quad_lambdaDiff_ne_zero hε k]

/-- Exact proportionality `slowClosureA ε k = -lambdaDiff ε k * slowClosureB ε k` for `0 < ε`. -/
theorem slowClosureA_eq_neg_lambdaDiff_mul_slowClosureB {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    slowClosureA ε k = -lambdaDiff ε k * slowClosureB ε k := by
  rw [slowClosureA_eq hε k, slowClosureB_eq hε k]; ring

/-- `slowClosureA ε k < 0` for all `0 < ε` and `k : ℝ`. -/
theorem slowClosureA_neg {ε : ℝ} (hε : 0 < ε) (k : ℝ) : slowClosureA ε k < 0 := by
  rw [slowClosureA_eq hε k]
  have hlam := lambdaDiff_neg hε k; have hsq : 0 < lambdaDiff ε k ^ 2 := sq_pos_of_ne_zero hlam.ne
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- `slowClosureB ε k < 0` for all `0 < ε` and `k : ℝ`. -/
theorem slowClosureB_neg {ε : ℝ} (hε : 0 < ε) (k : ℝ) : slowClosureB ε k < 0 := by
  rw [slowClosureB_eq hε k]
  have hsq : 0 < lambdaDiff ε k ^ 2 := sq_pos_of_ne_zero (lambdaDiff_ne_zero hε k)
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

end SlowClosureFunctions

/-! ### 3. Slow Closure Law and Reduced `2 × 2` Slow Hydrodynamics -/

section SlowHydrodynamics

private lemma eigVec_slow_closure_aux {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    (lam lam' : ℂ) (hsum : lam + lam' = ((lambdaAc ε k + lambdaAcConj ε k).re : ℂ))
    (hprod : lam * lam' = ((lambdaAc ε k * lambdaAcConj ε k).re : ℂ)) :
    let b : ℂ := (3 : ℂ) / (4 * (ε : ℂ) * (k : ℂ)) * (1 + (ε : ℂ) * lam)
    let a : ℂ := lam / (k : ℂ)
    1 = Complex.I * (k : ℂ) * (slowClosureA ε k : ℂ) * (Complex.I * b) -
      (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ) * (-1 - a * b) := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hDC : (slowDenom ε k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (slowDenom_pos hε k).ne'
  have hA : (slowClosureA ε k : ℂ) =
      -(4 * (ε : ℂ) * (1 + (ε : ℂ) * (lam + lam'))) / (slowDenom ε k : ℂ) := by
    rw [slowClosureA_def, hsum]; push_cast; rfl
  have hB : (slowClosureB ε k : ℂ) = -(4 * (ε : ℂ) ^ 2) / (slowDenom ε k : ℂ) := by
    rw [slowClosureB_def]; push_cast; rfl
  have hD : (slowDenom ε k : ℂ) =
      3 + 3 * (ε : ℂ) * (lam + lam') + (ε : ℂ) ^ 2 * (3 * (lam * lam') - 4 * (k : ℂ) ^ 2) := by
    rw [slowDenom_def, hsum, hprod]; push_cast; rfl
  dsimp only; rw [hA, hB]; field_simp [hεC, hkC, hDC]; rw [hD, Complex.I_sq]; ring

private lemma eigVec_slow_closure {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (j : Fin 2) :
    eigVec ε k j.castSucc 2 =
      Complex.I * (k : ℂ) * (slowClosureA ε k : ℂ) * eigVec ε k j.castSucc 1 -
        (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ) * eigVec ε k j.castSucc 0 := by
  have him_sum : (lambdaAc ε k + lambdaAcConj ε k).im = 0 := by
    simp only [Complex.add_im, lambdaAc_im, lambdaAcConj_im]; ring
  have hsum0 : lambdaAc ε k + lambdaAcConj ε k = ((lambdaAc ε k + lambdaAcConj ε k).re : ℂ) :=
    Complex.ext (by simp) (by rw [Complex.ofReal_im, him_sum])
  have hprod0 : lambdaAc ε k * lambdaAcConj ε k = ((lambdaAc ε k * lambdaAcConj ε k).re : ℂ) :=
    Complex.ext (by simp) (by rw [Complex.ofReal_im, lambdaAc_mul_im_eq])
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simpa only [Fin.castSucc_zero, eigVec_zero, eigVec_one, eigVec_two, eigCoeffA_apply,
      eigCoeffB_apply, gradMode_zero] using
      eigVec_slow_closure_aux hε hk (lambdaAc ε k) (lambdaAcConj ε k) hsum0 hprod0
  · have hsum1 : lambdaAcConj ε k + lambdaAc ε k = ((lambdaAc ε k + lambdaAcConj ε k).re : ℂ) := by
      rw [add_comm (lambdaAcConj ε k)]; exact hsum0
    have hprod1 : lambdaAcConj ε k * lambdaAc ε k = ((lambdaAc ε k * lambdaAcConj ε k).re : ℂ) := by
      rw [mul_comm (lambdaAcConj ε k)]; exact hprod0
    simpa only [Fin.castSucc_one, eigVec_zero, eigVec_one, eigVec_two, eigCoeffA_apply,
      eigCoeffB_apply, gradMode_one] using
      eigVec_slow_closure_aux hε hk (lambdaAcConj ε k) (lambdaAc ε k) hsum1 hprod1

/-- Exact constitutive closure characterization `\eqref{sigma}` of the slow manifold
`slowManifold ε k`: `v ∈ slowManifold ε k` if and only if
`v 2 = Complex.I * k * A(k^2, ε) * v 1 - k^2 * B(k^2, ε) * v 0`. -/
theorem mem_slowManifold_iff_closure {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    v ∈ slowManifold ε k ↔
      v 2 = Complex.I * (k : ℂ) * (slowClosureA ε k : ℂ) * v 1 -
        (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ) * v 0 := by
  let φ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ u 2 - (Complex.I * (k : ℂ) * (slowClosureA ε k : ℂ) * u 1 -
        (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ) * u 0)
      map_add' := fun u w ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c u ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hle : slowManifold ε k ≤ LinearMap.ker φ := by
    rw [slowManifold_def, Submodule.span_le]
    rintro x (rfl | rfl)
    · change φ (eigVec ε k 0) = 0; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
      exact eigVec_slow_closure hε hk 0
    · change φ (eigVec ε k 1) = 0; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
      exact eigVec_slow_closure hε hk 1
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]; intro c _; refine ⟨fun i ↦ if i = 2 then c else 0, ?_⟩; simp [φ]
  have hker_dim : Module.finrank ℂ (LinearMap.ker φ) = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self ℂ, Module.finrank_fin_fun] at hrk; omega
  have heq : slowManifold ε k = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_slowManifold hε hk, hker_dim])
  rw [heq, LinearMap.mem_ker]; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]

/-- The `2 × 2` reduced hydrodynamic matrix on the slow manifold (`\eqref{slowhydro}`). -/
def slowHydroMatrix (ε k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
    | 1, 0 => -(Complex.I * (k : ℂ) * (1 - (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ)))
    | 1, 1 => (k : ℂ) ^ 2 * (slowClosureA ε k : ℂ)
    | _, _ => 0

/-- Definitional formula for `slowHydroMatrix`. -/
theorem slowHydroMatrix_def (ε k : ℝ) :
    slowHydroMatrix ε k = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 0 => -(Complex.I * (k : ℂ) * (1 - (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ)))
      | 1, 1 => (k : ℂ) ^ 2 * (slowClosureA ε k : ℂ)
      | _, _ => 0 := rfl

@[simp, grind =]
theorem slowHydroMatrix_apply (ε k : ℝ) (i j : Fin 2) :
    slowHydroMatrix ε k i j =
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 0 => -(Complex.I * (k : ℂ) * (1 - (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ)))
      | 1, 1 => (k : ℂ) ^ 2 * (slowClosureA ε k : ℂ)
      | _, _ => 0 := rfl

/-- Entrywise complex conjugation of `slowHydroMatrix ε k` negates `k`. -/
theorem slowHydroMatrix_map_conj (ε k : ℝ) :
    (slowHydroMatrix ε k).map (starRingEnd ℂ) = slowHydroMatrix ε (-k) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [slowHydroMatrix_apply, slowClosureA_neg_k, slowClosureB_neg_k, map_neg, map_mul,
      map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]

/-- Solution predicate for the reduced `2 × 2` slow hydrodynamic ODE
`w'(t) = slowHydroMatrix ε k *ᵥ w(t)`. -/
def IsSlowHydroODESolution (ε k : ℝ) (w : ℝ → Fin 2 → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt w ((slowHydroMatrix ε k) *ᵥ w t) t

/-- Definitional expansion of `IsSlowHydroODESolution`. -/
theorem isSlowHydroODESolution_def (ε k : ℝ) (w : ℝ → Fin 2 → ℂ) :
    IsSlowHydroODESolution ε k w = (∀ t : ℝ, HasDerivAt w ((slowHydroMatrix ε k) *ᵥ w t) t) := rfl

/-- Lifting map `slowLift ε k` embedding `(p, u) : Fin 2 → ℂ` into `slowManifold ε k ⊆ ℂ³` via
`\eqref{sigma}`. -/
def slowLift (ε k : ℝ) (w : Fin 2 → ℂ) : Fin 3 → ℂ :=
  fun i ↦
    match i with
    | 0 => w 0
    | 1 => w 1
    | 2 => Complex.I * (k : ℂ) * (slowClosureA ε k : ℂ) * w 1 -
      (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ) * w 0

/-- Definitional formula for `slowLift`. -/
theorem slowLift_def (ε k : ℝ) (w : Fin 2 → ℂ) :
    slowLift ε k w = fun i : Fin 3 ↦
      match i with
      | 0 => w 0
      | 1 => w 1
      | 2 => Complex.I * (k : ℂ) * (slowClosureA ε k : ℂ) * w 1 -
        (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ) * w 0 := rfl

@[simp, grind =]
theorem slowLift_apply (ε k : ℝ) (w : Fin 2 → ℂ) (i : Fin 3) :
    slowLift ε k w i =
      match i with
      | 0 => w 0
      | 1 => w 1
      | 2 => Complex.I * (k : ℂ) * (slowClosureA ε k : ℂ) * w 1 -
        (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ) * w 0 := rfl

/-- For `0 < ε` and `k ≠ 0`, `slowLift ε k w` lies in `slowManifold ε k`. -/
theorem slowLift_mem_slowManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (w : Fin 2 → ℂ) :
    slowLift ε k w ∈ slowManifold ε k := by
  rw [mem_slowManifold_iff_closure hε hk]; simp [slowLift_apply]

/-- Any vector in `slowManifold ε k` equals `slowLift ε k` of its first two components. -/
theorem eq_slowLift_of_mem_slowManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {v : Fin 3 → ℂ} (hv : v ∈ slowManifold ε k) :
    v = slowLift ε k (fun i ↦ v i.castSucc) := by
  ext i; fin_cases i
  · rfl
  · rfl
  · exact (mem_slowManifold_iff_closure hε hk v).mp hv

/-- Intertwining identity `gradMatrix ε k *ᵥ slowLift ε k w = slowLift ε k (slowHydroMatrix ε k *ᵥ
w)` for all `0 < ε`, `k : ℝ`, and `w : Fin 2 → ℂ`. -/
theorem gradMatrix_mulVec_slowLift {ε : ℝ} (hε : 0 < ε) (k : ℝ) (w : Fin 2 → ℂ) :
    gradMatrix ε k *ᵥ slowLift ε k w = slowLift ε k (slowHydroMatrix ε k *ᵥ w) := by
  have h0 : (gradMatrix ε k *ᵥ slowLift ε k w) 0 = (slowHydroMatrix ε k *ᵥ w) 0 := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [gradMatrix_apply, slowLift_apply, slowHydroMatrix_apply]
  have h1 : (gradMatrix ε k *ᵥ slowLift ε k w) 1 = (slowHydroMatrix ε k *ᵥ w) 1 := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [gradMatrix_apply, slowLift_apply, slowHydroMatrix_apply, zero_mul, add_zero]
    linear_combination -(k : ℂ) ^ 2 * (slowClosureA ε k : ℂ) * w 1 * Complex.I_sq
  by_cases hk : k = 0
  · subst hk; ext i; fin_cases i
    · exact h0
    · exact h1
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp [gradMatrix_apply, slowLift_apply]
  · have hmem := gradMatrix_mulVec_mem_slowManifold hε hk (slowLift_mem_slowManifold hε hk w)
    have h2 : (gradMatrix ε k *ᵥ slowLift ε k w) 2 =
        Complex.I * (k : ℂ) * (slowClosureA ε k : ℂ) * (slowHydroMatrix ε k *ᵥ w) 1 -
          (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ) * (slowHydroMatrix ε k *ᵥ w) 0 := by
      rw [← h0, ← h1]; exact (mem_slowManifold_iff_closure hε hk _).mp hmem
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2

private noncomputable def projTwoCLM : (Fin 3 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  let f : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) :=
    { toFun := fun v i ↦ v i.castSucc, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  f.toContinuousLinearMap

private noncomputable def slowLiftCLM (ε k : ℝ) : (Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  let f : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) :=
    { toFun := slowLift ε k
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [slowLift_apply]; ring
      map_smul' := fun c u ↦ by
        ext i; fin_cases i <;> simp [slowLift_apply, Complex.real_smul]; ring }
  f.toContinuousLinearMap

/-- Equivalence between `IsSlowHydroODESolution ε k w` and `IsGradFreqODESolution ε k` of the
lifted trajectory `t ↦ slowLift ε k (w t)` for `0 < ε` and any `k : ℝ`. -/
theorem isSlowHydroODESolution_iff_gradFreq {ε : ℝ} (hε : 0 < ε) (k : ℝ) (w : ℝ → Fin 2 → ℂ) :
    IsSlowHydroODESolution ε k w ↔ IsGradFreqODESolution ε k (fun t ↦ slowLift ε k (w t)) := by
  rw [isSlowHydroODESolution_def, isGradFreqODESolution_def]
  constructor
  · intro hw t
    refine ((slowLiftCLM ε k).hasFDerivAt.comp_hasDerivAt t (hw t)).congr_deriv ?_
    exact (gradMatrix_mulVec_slowLift hε k (w t)).symm
  · intro hy t
    have hd := projTwoCLM.hasFDerivAt.comp_hasDerivAt t (hy t)
    have hfun : projTwoCLM ∘ (fun s ↦ slowLift ε k (w s)) = w := by ext s i; fin_cases i <;> rfl
    rw [hfun] at hd
    refine hd.congr_deriv ?_
    change (gradMatrix ε k *ᵥ slowLift ε k (w t)) ∘ Fin.castSucc = slowHydroMatrix ε k *ᵥ w t
    rw [gradMatrix_mulVec_slowLift hε k (w t)]; ext i; fin_cases i <;> rfl

/-- Projection of any `IsGradFreqODESolution ε k y` starting in `slowManifold ε k` onto the
first two components `(p̂, û)` solves `IsSlowHydroODESolution ε k`. -/
theorem isSlowHydroODESolution_of_isGradFreqODESolution {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {y : ℝ → Fin 3 → ℂ} (hy : IsGradFreqODESolution ε k y) (hy0 : y 0 ∈ slowManifold ε k) :
    IsSlowHydroODESolution ε k (fun t i ↦ y t i.castSucc) := by
  have hy_eq : (fun t ↦ slowLift ε k (fun i ↦ y t i.castSucc)) = y := by
    ext t i; exact (congrFun (eq_slowLift_of_mem_slowManifold hε hk
      (isGradFreqODESolution_mem_slowManifold hε hk hy hy0 t)) i).symm
  rw [isSlowHydroODESolution_iff_gradFreq hε k, hy_eq]; exact hy

end SlowHydrodynamics

/-! ### 4. Fast Closure Law and Reduced `2 × 2` Fast Hydrodynamics -/

section FastHydrodynamics

/-- Exact constitutive closure characterization `\eqref{sigmafast}` of the fast manifold
`fastManifold ε k`: `v ∈ fastManifold ε k` if and only if
`v 2 = (Complex.I * eigCoeffB ε k 2)⁻¹ * v 1 ∧
v 2 = -(1 + eigCoeffA ε k 2 * eigCoeffB ε k 2)⁻¹ * v 0`. -/
theorem mem_fastManifold_iff_closure {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) (v : Fin 3 → ℂ) :
    v ∈ fastManifold ε k ↔
      v 2 = (Complex.I * eigCoeffB ε k 2)⁻¹ * v 1 ∧
      v 2 = -(1 + eigCoeffA ε k 2 * eigCoeffB ε k 2)⁻¹ * v 0 := by
  have hb0 := eigCoeffB_two_ne_zero hε hk
  have hab := one_add_eigCoeffA_mul_eigCoeffB_two_ne_zero hε hk
  rw [mem_fastManifold_iff]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, eigVec_two, eigVec_one, eigVec_zero, mul_one]
    exact ⟨by field_simp [Complex.I_ne_zero, hb0], by field_simp [hab]; ring⟩
  · rintro ⟨h1, h0⟩
    refine ⟨v 2, ?_⟩
    ext i; fin_cases i
    · have hv0 : v 0 = -(1 + eigCoeffA ε k 2 * eigCoeffB ε k 2) * v 2 := by
        rw [h0]; field_simp [hab]
      dsimp only [Fin.zero_eta, Fin.isValue]; rw [Pi.smul_apply, smul_eq_mul, eigVec_zero, hv0]
      ring
    · have hv1 : v 1 = (Complex.I * eigCoeffB ε k 2) * v 2 := by
        rw [h1]; field_simp [Complex.I_ne_zero, hb0]
      dsimp only [Fin.mk_one, Fin.isValue]; rw [Pi.smul_apply, smul_eq_mul, eigVec_one, hv1]; ring
    · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul, eigVec_two, mul_one]

/-- Fast-mode proportionality relation `\eqref{fastrelation}`: on `fastManifold ε k`,
`(lambdaDiff ε k : ℂ) * v 0 = -((5 / 3 : ℂ) * Complex.I * k) * v 1`. -/
theorem fast_manifold_p_u_relation {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {v : Fin 3 → ℂ} (hv : v ∈ fastManifold ε k) :
    (lambdaDiff ε k : ℂ) * v 0 = -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * v 1 := by
  rw [mem_fastManifold_iff] at hv; obtain ⟨c, rfl⟩ := hv
  have hmv := congrFun (gradMatrix_mulVec_eigVec hε hk 2) 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hmv
  simp only [gradMatrix_apply, gradMode_two, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero,
    zero_add] at hmv
  calc (lambdaDiff ε k : ℂ) * (c * eigVec ε k 2 0)
        = c * ((lambdaDiff ε k : ℂ) * eigVec ε k 2 0) := by ring
    _ = c * (-((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * eigVec ε k 2 1) := by rw [hmv]
    _ = -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * (c * eigVec ε k 2 1) := by ring

/-- Diagonal `2 × 2` fast hydrodynamic matrix `lambdaDiff ε k • 1` (`\eqref{fasthydro1}`). -/
def fastDiagMatrix (ε k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (lambdaDiff ε k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional formula for `fastDiagMatrix`. -/
theorem fastDiagMatrix_def (ε k : ℝ) :
    fastDiagMatrix ε k = (lambdaDiff ε k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

@[simp, grind =]
theorem fastDiagMatrix_apply (ε k : ℝ) (i j : Fin 2) :
    fastDiagMatrix ε k i j = if i = j then (lambdaDiff ε k : ℂ) else 0 := by
  rw [fastDiagMatrix_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Action of `fastDiagMatrix ε k` on vectors `w : Fin 2 → ℂ`. -/
theorem fastDiagMatrix_mulVec (ε k : ℝ) (w : Fin 2 → ℂ) :
    fastDiagMatrix ε k *ᵥ w = (lambdaDiff ε k : ℂ) • w := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp [fastDiagMatrix_apply]

/-- Upper-triangular `2 × 2` fast hydrodynamic matrix (`\eqref{fasthydro2}`). -/
def fastHydroMatrix (ε k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
    | 1, 1 => (lambdaDiff ε k : ℂ)
    | _, _ => 0

/-- Definitional formula for `fastHydroMatrix`. -/
theorem fastHydroMatrix_def (ε k : ℝ) :
    fastHydroMatrix ε k = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 1 => (lambdaDiff ε k : ℂ)
      | _, _ => 0 := rfl

@[simp, grind =]
theorem fastHydroMatrix_apply (ε k : ℝ) (i j : Fin 2) :
    fastHydroMatrix ε k i j =
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 1 => (lambdaDiff ε k : ℂ)
      | _, _ => 0 := rfl

/-- Entrywise complex conjugation of `fastHydroMatrix ε k` negates `k`. -/
theorem fastHydroMatrix_map_conj (ε k : ℝ) :
    (fastHydroMatrix ε k).map (starRingEnd ℂ) = fastHydroMatrix ε (-k) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fastHydroMatrix_apply, lambdaDiff_neg_k, map_neg, map_mul, map_div₀, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal]

/-- Lifting map `fastLift ε k` embedding `(p, u) : Fin 2 → ℂ` into `ℂ³` via `\eqref{sigmafast}`
for the stress component `σ̂ = (i b_3)⁻¹ û`. -/
def fastLift (ε k : ℝ) (w : Fin 2 → ℂ) : Fin 3 → ℂ :=
  fun i ↦
    match i with
    | 0 => w 0
    | 1 => w 1
    | 2 => (Complex.I * eigCoeffB ε k 2)⁻¹ * w 1

/-- Definitional formula for `fastLift`. -/
theorem fastLift_def (ε k : ℝ) (w : Fin 2 → ℂ) :
    fastLift ε k w = fun i : Fin 3 ↦
      match i with
      | 0 => w 0
      | 1 => w 1
      | 2 => (Complex.I * eigCoeffB ε k 2)⁻¹ * w 1 := rfl

@[simp, grind =]
theorem fastLift_apply (ε k : ℝ) (w : Fin 2 → ℂ) (i : Fin 3) :
    fastLift ε k w i =
      match i with
      | 0 => w 0
      | 1 => w 1
      | 2 => (Complex.I * eigCoeffB ε k 2)⁻¹ * w 1 := rfl

/-- `fastLift ε k w` lies in `fastManifold ε k` whenever `w` satisfies the compatibility relation
`(lambdaDiff ε k : ℂ) * w 0 = -((5 / 3 : ℂ) * Complex.I * k) * w 1`. -/
theorem fastLift_mem_fastManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) {w : Fin 2 → ℂ}
    (hw : (lambdaDiff ε k : ℂ) * w 0 = -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * w 1) :
    fastLift ε k w ∈ fastManifold ε k := by
  rw [mem_fastManifold_iff_closure hε hk]
  refine ⟨rfl, ?_⟩
  have hrel := fast_manifold_p_u_relation hε hk (eigVec_two_mem_fastManifold ε k)
  simp only [eigVec_zero, eigVec_one] at hrel
  have hb0 : eigCoeffB ε k 2 ≠ 0 := eigCoeffB_two_ne_zero hε hk
  have hbI : Complex.I * eigCoeffB ε k 2 ≠ 0 := mul_ne_zero Complex.I_ne_zero hb0
  have hab : 1 + eigCoeffA ε k 2 * eigCoeffB ε k 2 ≠ 0 :=
    one_add_eigCoeffA_mul_eigCoeffB_two_ne_zero hε hk
  have hlam : (lambdaDiff ε k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lambdaDiff_ne_zero hε k)
  have hid : (lambdaDiff ε k : ℂ) * ((1 + eigCoeffA ε k 2 * eigCoeffB ε k 2) * w 1) =
      -(Complex.I * eigCoeffB ε k 2) * ((lambdaDiff ε k : ℂ) * w 0) := by
    rw [hw]; linear_combination -w 1 * hrel
  have hcross : (1 + eigCoeffA ε k 2 * eigCoeffB ε k 2) * w 1 =
      -(Complex.I * eigCoeffB ε k 2) * w 0 := mul_left_cancel₀ hlam (by linear_combination hid)
  simp only [fastLift_apply]
  apply mul_left_cancel₀ hab
  apply mul_left_cancel₀ hbI
  calc (Complex.I * eigCoeffB ε k 2) * ((1 + eigCoeffA ε k 2 * eigCoeffB ε k 2) *
      ((Complex.I * eigCoeffB ε k 2)⁻¹ * w 1))
      = (1 + eigCoeffA ε k 2 * eigCoeffB ε k 2) * ((Complex.I * eigCoeffB ε k 2) *
          (Complex.I * eigCoeffB ε k 2)⁻¹ * w 1) := by ring
    _ = (1 + eigCoeffA ε k 2 * eigCoeffB ε k 2) * w 1 := by rw [mul_inv_cancel₀ hbI, one_mul]
    _ = -(Complex.I * eigCoeffB ε k 2) * w 0 := hcross
    _ = (Complex.I * eigCoeffB ε k 2) * ((1 + eigCoeffA ε k 2 * eigCoeffB ε k 2) *
          (-(1 + eigCoeffA ε k 2 * eigCoeffB ε k 2)⁻¹ * w 0)) := by
          simp only [mul_neg, neg_mul]
          rw [mul_comm (1 + _), mul_right_comm ((1 + _)⁻¹), inv_mul_cancel₀ hab, one_mul,
            mul_assoc]

/-- Any vector in `fastManifold ε k` equals `fastLift ε k` of its first two components. -/
theorem eq_fastLift_of_mem_fastManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {v : Fin 3 → ℂ} (hv : v ∈ fastManifold ε k) :
    v = fastLift ε k (fun i ↦ v i.castSucc) := by
  ext i; fin_cases i
  · rfl
  · rfl
  · exact ((mem_fastManifold_iff_closure hε hk v).mp hv).1

private noncomputable def fastLiftCLM (ε k : ℝ) : (Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  let f : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) :=
    { toFun := fastLift ε k
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [fastLift_apply]; ring
      map_smul' := fun c u ↦ by
        ext i; fin_cases i <;> simp [fastLift_apply, Complex.real_smul]; ring }
  f.toContinuousLinearMap

private lemma gradMatrix_mulVec_of_mem_fastManifold {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {v : Fin 3 → ℂ} (hv : v ∈ fastManifold ε k) :
    gradMatrix ε k *ᵥ v = (lambdaDiff ε k : ℂ) • v := by
  obtain ⟨c, rfl⟩ := (mem_fastManifold_iff ε k _).mp hv
  rw [Matrix.mulVec_smul, gradMatrix_mulVec_eigVec hε hk 2, gradMode_two, smul_smul, mul_comm,
    ← smul_smul]

private lemma fastLift_castSucc (ε k : ℝ) (w : ℝ → Fin 2 → ℂ) :
    (fun s i ↦ fastLift ε k (w s) i.castSucc) = w := by ext s i; fin_cases i <;> rfl

private lemma fastDiagMatrix_mulVec_eq_fastHydroMatrix_mulVec {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {v : Fin 3 → ℂ} (hv : v ∈ fastManifold ε k) :
    fastHydroMatrix ε k *ᵥ (fun i ↦ v i.castSucc) =
      fastDiagMatrix ε k *ᵥ (fun i ↦ v i.castSucc) := by
  have hrel := fast_manifold_p_u_relation hε hk hv
  ext i; fin_cases i
  · rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [fastHydroMatrix_apply, fastDiagMatrix_apply]; simpa using hrel.symm
  · rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_two]
    simp [fastHydroMatrix_apply, fastDiagMatrix_apply]

private lemma scalar_exp_ode_sol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (lam : ℂ) {f : ℝ → E} (hf : ∀ t : ℝ, HasDerivAt f (lam • f t) t) (t : ℝ) :
    f t = Complex.exp ((t : ℂ) * lam) • f 0 := by
  let g : ℝ → E := fun s ↦ Complex.exp (-(s : ℂ) * lam) • f s
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(r : ℂ) * lam) (-lam) s :=
      ((ofReal_hasDerivAt s).neg.mul_const lam).congr_deriv (by ring)
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(r : ℂ) * lam))
        (Complex.exp (-(s : ℂ) * lam) * (-lam)) s := (Complex.hasDerivAt_exp _).comp s hlin
    refine (hexp.smul (hf s)).congr_deriv ?_
    rw [smul_smul, neg_mul, mul_neg, neg_smul, add_neg_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have hg0 : g 0 = f 0 := by simp [g]
  rw [hg0] at hconst
  calc f t = (Complex.exp ((t : ℂ) * lam) * Complex.exp (-(t : ℂ) * lam)) • f t := by
        rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]
    _ = Complex.exp ((t : ℂ) * lam) • g t := by rw [smul_smul]
    _ = Complex.exp ((t : ℂ) * lam) • f 0 := by rw [hconst]

private lemma fastDiag_ode_eq_exp_smul (ε k : ℝ) {w : ℝ → Fin 2 → ℂ}
    (hw : ∀ t : ℝ, HasDerivAt w (fastDiagMatrix ε k *ᵥ w t) t) (t : ℝ) :
    w t = Complex.exp ((t : ℂ) * (lambdaDiff ε k : ℂ)) • w 0 :=
  scalar_exp_ode_sol (lambdaDiff ε k : ℂ)
    (fun s ↦ by simpa only [fastDiagMatrix_mulVec] using hw s) t

private lemma fastHydro_ode_implies_fastDiag_ode (ε k : ℝ) {w : ℝ → Fin 2 → ℂ}
    (hw_ode : ∀ t : ℝ, HasDerivAt w (fastHydroMatrix ε k *ᵥ w t) t)
    (hw_rel : (lambdaDiff ε k : ℂ) * w 0 0 = -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * w 0 1)
    (t : ℝ) : HasDerivAt w (fastDiagMatrix ε k *ᵥ w t) t := by
  let lam : ℂ := (lambdaDiff ε k : ℂ)
  let c : ℂ := -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
  let p₀ : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 0
  let p₁ : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 1
  have h1_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ w r 1) (lam • w s 1) s := fun s ↦ by
    refine (p₁.hasFDerivAt.comp_hasDerivAt s (hw_ode s)).congr_deriv ?_
    change (fastHydroMatrix ε k *ᵥ w s) 1 = lam * w s 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [fastHydroMatrix_apply, lam]
  have hw1_eq : ∀ s : ℝ, w s 1 = Complex.exp ((s : ℂ) * lam) * w 0 1 := fun s ↦ by
    simpa [smul_eq_mul] using scalar_exp_ode_sol lam h1_deriv s
  have h0_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ w r 0) (c * w s 1) s := fun s ↦ by
    refine (p₀.hasFDerivAt.comp_hasDerivAt s (hw_ode s)).congr_deriv ?_
    change (fastHydroMatrix ε k *ᵥ w s) 0 = c * w s 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [fastHydroMatrix_apply, c]
  have hw0_eq : ∀ s : ℝ, w s 0 = Complex.exp ((s : ℂ) * lam) * w 0 0 := fun s ↦ by
    let g : ℝ → ℂ := fun r ↦ w r 0 - Complex.exp ((r : ℂ) * lam) * w 0 0
    have hg_deriv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * lam) lam r :=
        ((ofReal_hasDerivAt r).mul_const lam).congr_deriv (one_mul lam)
      have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * lam))
          (Complex.exp ((r : ℂ) * lam) * lam) r := (Complex.hasDerivAt_exp _).comp r hlin
      refine ((h0_deriv r).sub (hexp.mul_const (w 0 0))).congr_deriv ?_
      rw [hw1_eq r]; linear_combination -Complex.exp ((r : ℂ) * lam) * hw_rel
    have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hg_deriv r).differentiableAt)
      (fun r ↦ (hg_deriv r).deriv) s 0
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hconst; exact sub_eq_zero.mp hconst
  have hrel_t : lam * w t 0 = c * w t 1 := by
    rw [hw0_eq t, hw1_eq t]; linear_combination Complex.exp ((t : ℂ) * lam) * hw_rel
  refine (hw_ode t).congr_deriv ?_
  ext i; fin_cases i
  · rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [fastHydroMatrix_apply, fastDiagMatrix_apply]; simpa [lam, c] using hrel_t.symm
  · rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_two]
    simp [fastHydroMatrix_apply, fastDiagMatrix_apply]

/-- Any solution `y` of `IsGradFreqODESolution ε k` starting in `fastManifold ε k` satisfies both
reduced `2 × 2` fast hydrodynamic systems `\eqref{fasthydro1}` (`fastDiagMatrix`) and
`\eqref{fasthydro2}` (`fastHydroMatrix`). -/
theorem fastManifold_reduced_odes_of_isGradFreqODESolution {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {y : ℝ → Fin 3 → ℂ} (hy : IsGradFreqODESolution ε k y) (hy0 : y 0 ∈ fastManifold ε k) :
    (∀ t : ℝ, HasDerivAt (fun s i ↦ y s i.castSucc)
        (fastDiagMatrix ε k *ᵥ fun i ↦ y t i.castSucc) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s i ↦ y s i.castSucc)
        (fastHydroMatrix ε k *ᵥ fun i ↦ y t i.castSucc) t) := by
  rw [isGradFreqODESolution_def] at hy
  have hdiag : ∀ t : ℝ, HasDerivAt (fun s i ↦ y s i.castSucc)
      (fastDiagMatrix ε k *ᵥ fun i ↦ y t i.castSucc) t := fun t ↦ by
    have hmem := isGradFreqODESolution_mem_fastManifold hε hk hy hy0 t
    refine (projTwoCLM.hasFDerivAt.comp_hasDerivAt t (hy t)).congr_deriv ?_
    change (gradMatrix ε k *ᵥ y t) ∘ Fin.castSucc = fastDiagMatrix ε k *ᵥ fun i ↦ y t i.castSucc
    rw [gradMatrix_mulVec_of_mem_fastManifold hε hk hmem, fastDiagMatrix_mulVec]; rfl
  refine ⟨hdiag, fun t ↦ ?_⟩
  rw [fastDiagMatrix_mulVec_eq_fastHydroMatrix_mulVec hε hk
    (isGradFreqODESolution_mem_fastManifold hε hk hy hy0 t)]
  exact hdiag t

/-- Lifting any solution of `w' = fastDiagMatrix ε k *ᵥ w` satisfying the compatibility
`(lambdaDiff ε k : ℂ) * w 0 0 = -((5 / 3 : ℂ) * Complex.I * k) * w 0 1` yields a
`fastManifold`-valued solution of `IsGradFreqODESolution ε k`. -/
theorem isGradFreqODESolution_fastLift_of_fastDiag {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {w : ℝ → Fin 2 → ℂ} (hw_ode : ∀ t : ℝ, HasDerivAt w (fastDiagMatrix ε k *ᵥ w t) t)
    (hw_rel : (lambdaDiff ε k : ℂ) * w 0 0 = -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * w 0 1) :
    IsGradFreqODESolution ε k (fun t ↦ fastLift ε k (w t)) ∧
      ∀ t : ℝ, fastLift ε k (w t) ∈ fastManifold ε k := by
  have hrel_t : ∀ t : ℝ,
      (lambdaDiff ε k : ℂ) * w t 0 = -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * w t 1 := fun t ↦ by
    rw [fastDiag_ode_eq_exp_smul ε k hw_ode t]; simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination Complex.exp ((t : ℂ) * (lambdaDiff ε k : ℂ)) * hw_rel
  have hmem : ∀ t : ℝ, fastLift ε k (w t) ∈ fastManifold ε k :=
    fun t ↦ fastLift_mem_fastManifold hε hk (hrel_t t)
  refine ⟨?_, hmem⟩
  rw [isGradFreqODESolution_def]
  intro t
  refine ((fastLiftCLM ε k).hasFDerivAt.comp_hasDerivAt t (hw_ode t)).congr_deriv ?_
  change fastLift ε k (fastDiagMatrix ε k *ᵥ w t) = gradMatrix ε k *ᵥ fastLift ε k (w t)
  rw [fastDiagMatrix_mulVec, gradMatrix_mulVec_of_mem_fastManifold hε hk (hmem t)]
  ext i; fin_cases i
  · simp [fastLift_apply]
  · simp [fastLift_apply]
  · simp [fastLift_apply]; ring

/-- Equivalence between `w' = fastDiagMatrix ε k *ᵥ w` and `IsGradFreqODESolution ε k` of
`t ↦ fastLift ε k (w t)` under the initial compatibility relation `\eqref{fastrelation}`. -/
theorem isGradFreqODESolution_fastLift_iff_fastDiag {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {w : ℝ → Fin 2 → ℂ}
    (hw_rel : (lambdaDiff ε k : ℂ) * w 0 0 = -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * w 0 1) :
    (∀ t : ℝ, HasDerivAt w (fastDiagMatrix ε k *ᵥ w t) t) ↔
      IsGradFreqODESolution ε k (fun t ↦ fastLift ε k (w t)) := by
  constructor
  · exact fun hw_ode ↦ (isGradFreqODESolution_fastLift_of_fastDiag hε hk hw_ode hw_rel).1
  · intro hy
    have hred := (fastManifold_reduced_odes_of_isGradFreqODESolution hε hk hy
      (fastLift_mem_fastManifold hε hk hw_rel)).1
    rwa [fastLift_castSucc] at hred

/-- Equivalence between `w' = fastHydroMatrix ε k *ᵥ w` and `IsGradFreqODESolution ε k` of
`t ↦ fastLift ε k (w t)` under the initial compatibility relation `\eqref{fastrelation}`. -/
theorem isGradFreqODESolution_fastLift_iff_fastHydro {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {w : ℝ → Fin 2 → ℂ}
    (hw_rel : (lambdaDiff ε k : ℂ) * w 0 0 = -((5 / 3 : ℂ) * Complex.I * (k : ℂ)) * w 0 1) :
    (∀ t : ℝ, HasDerivAt w (fastHydroMatrix ε k *ᵥ w t) t) ↔
      IsGradFreqODESolution ε k (fun t ↦ fastLift ε k (w t)) := by
  constructor
  · exact fun hw_ode ↦ (isGradFreqODESolution_fastLift_iff_fastDiag hε hk hw_rel).mp
      (fastHydro_ode_implies_fastDiag_ode ε k hw_ode hw_rel)
  · intro hy
    have hred := (fastManifold_reduced_odes_of_isGradFreqODESolution hε hk hy
      (fastLift_mem_fastManifold hε hk hw_rel)).2
    rwa [fastLift_castSucc] at hred

/-- Full equivalence characterizing trajectories of `IsGradFreqODESolution ε k` starting in
`fastManifold ε k` in terms of the fast closure lifting and both reduced `2 × 2` fast ODEs. -/
theorem isGradFreqODESolution_mem_fastManifold_iff_reduced {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {y : ℝ → Fin 3 → ℂ} (hy0 : y 0 ∈ fastManifold ε k) :
    IsGradFreqODESolution ε k y ↔
      (∀ t : ℝ, y t = fastLift ε k (fun i ↦ y t i.castSucc)) ∧
      (∀ t : ℝ, HasDerivAt (fun s i ↦ y s i.castSucc)
        (fastDiagMatrix ε k *ᵥ fun i ↦ y t i.castSucc) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s i ↦ y s i.castSucc)
        (fastHydroMatrix ε k *ᵥ fun i ↦ y t i.castSucc) t) := by
  constructor
  · exact fun hy ↦ ⟨fun t ↦ eq_fastLift_of_mem_fastManifold hε hk
        (isGradFreqODESolution_mem_fastManifold hε hk hy hy0 t),
      fastManifold_reduced_odes_of_isGradFreqODESolution hε hk hy hy0⟩
  · rintro ⟨hlift, hdiag, _⟩
    have hy_eq : (fun t ↦ fastLift ε k (fun i ↦ y t i.castSucc)) = y :=
      funext fun t ↦ (hlift t).symm
    have hy_lift := (isGradFreqODESolution_fastLift_iff_fastDiag hε hk
      (fast_manifold_p_u_relation hε hk hy0)).mp hdiag
    rwa [hy_eq] at hy_lift

end FastHydrodynamics

end Papers.arxiv_2508_17370

end
