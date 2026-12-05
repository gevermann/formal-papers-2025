module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Jeffrey W. Banks, William D.
   Henshaw, Donald W. Schwendeman, "An Optimal O(N) Helmholtz Solver for Complex Geometry using
   WaveHoltz and Overset Grids", arXiv:2504.03074, https://arxiv.org/abs/2504.03074. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import Papers.arxiv_2504_03074.ContinuousWaveHoltz
public import Papers.arxiv_2504_03074.Defs

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Acceleration Techniques and Mesh-Independent Convergence for WaveHoltz

Deflation, Krylov/GMRES acceleration, and mesh-independent spectral convergence for the
WaveHoltz Helmholtz solver from `arXiv:2504.03074` under standard Lean axioms.

## Main declarations

* Deflation (`deflation.tex`, `deflationAlgorithm.tex`): `deflateProj`,
  `deflateProj_finset_eq_sub_sum`, `deflateProj_comm_waveHoltzLinOp`, `deflatedWaveHoltzLinOp`,
  `deflatedWaveHoltzIter`, `deflatedWaveHoltzIter_sub_proj`, `inflateSol`,
  `inflateSol_eq_add_sub_deflateProj`, `waveHoltz_deflation_convergence_rate_of_isMax`,
  `waveHoltz_deflation_convergence_rate`, `tendsto_inflateSol_deflatedWaveHoltzIter`,
  `generalized_eig_reverse`, `generalized_eig_reverse_of_isUnit`.
* Krylov/GMRES (`krylov.tex`, `optimalScheme.tex`): `affine_waveHoltz_decomp`,
  `one_sub_waveHoltzLinOp_basis`, `one_sub_cosineFilter_half_bounds`, `discreteWaveHoltzFPI`,
  `fpi_residual_eq`, `one_sub_X_pow_mem_residualPolySet`, `gmres_residual_le_fpi_residual`.
* Mesh-independent convergence and witness (`optimalScheme.tex`): `dirichlet1DGridSpacing`,
  `dirichlet1DDiscreteEig`, `dirichlet1DDiscreteEig_sq_eq_poissonTridiagEig`,
  `tendsto_dirichlet1D_discreteEig`, `tendsto_cosineFilter_dirichlet1D_discreteEig`,
  `tendsto_dirichlet1D_maxEig_atTop`, `tendsto_dirichlet1D_maxEig_sq_mul_h_sq`,
  `tendsto_cosineFilter_dirichlet1D_maxEig`, `waveHoltz_deflation_dirichlet1D_witness`.

## Source correspondence

* `deflation.tex`, `deflationAlgorithm.tex`: deflation projection, iteration, inflation, rate, and
  generalized eigenvalue reversal.
* `krylov.tex`, `optimalScheme.tex`: affine decomposition, $(I - S)$ spectrum, GMRES dominance, 1D
  Dirichlet Laplacian spectral limits and damping, and $\ell^2(\mathbb{N}, \mathbb{R})$ witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_03074

open Filter Set Polynomial
open scoped Topology InnerProductSpace Matrix

/-! ### Deflation projection, iteration, inflation, and convergence rate -/

section Deflation
variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma l2_norm_le_mul_of_abs_le {x y : lp (fun _ : ι ↦ ℝ) 2} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, |x m| ≤ C * |y m|) : ‖x‖ ≤ C * ‖y‖ := by
  have hmono : ‖x‖ ≤ ‖C • y‖ := lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) fun m ↦ by
    change |x m| ≤ |(C • y) m|
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hC]; exact h m
  calc ‖x‖ ≤ ‖C • y‖ := hmono
    _ = ‖C‖ * ‖y‖ := lp.norm_const_smul (by norm_num : (2 : ENNReal) ≠ 0) y
    _ = C * ‖y‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hC]

private noncomputable def l2DeflateOp (D : Set ι) :
    lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨Dᶜ.indicator f,
        Memℓp.mono' (lp.memℓp f) fun m ↦ by
          by_cases hm : m ∈ D
          · simp [Set.indicator_of_notMem (show m ∉ Dᶜ by simpa using hm)]
          · simp [Set.indicator_of_mem (show m ∈ Dᶜ from hm)]⟩
      map_add' := fun f g ↦ by
        ext m
        change Dᶜ.indicator (fun j ↦ f j + g j) m = Dᶜ.indicator f m + Dᶜ.indicator g m
        by_cases hm : m ∈ D
        · simp [Set.indicator_of_notMem (show m ∉ Dᶜ by simpa using hm)]
        · simp [Set.indicator_of_mem (show m ∈ Dᶜ from hm)]
      map_smul' := fun c f ↦ by
        ext m
        change Dᶜ.indicator (fun j ↦ c * f j) m = c * Dᶜ.indicator f m
        by_cases hm : m ∈ D
        · simp [Set.indicator_of_notMem (show m ∉ Dᶜ by simpa using hm)]
        · simp [Set.indicator_of_mem (show m ∈ Dᶜ from hm)] }
    1 fun f ↦ l2_norm_le_mul_of_abs_le zero_le_one fun m ↦ by
      change |Dᶜ.indicator f m| ≤ 1 * |f m|
      by_cases hm : m ∈ D
      · simp [Set.indicator_of_notMem (show m ∉ Dᶜ by simpa using hm)]
      · simp [Set.indicator_of_mem (show m ∈ Dᶜ from hm)]

private lemma lp_sum_apply {κ : Type*} (s : Finset κ) (f : κ → lp (fun _ : ι ↦ ℝ) 2) (j : ι) :
    (∑ m ∈ s, f m) j = ∑ m ∈ s, f m j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]

/-- Orthogonal deflation projection $P_D : H \to_L H$ removing eigenmodes indexed by $D$. -/
noncomputable def deflateProj (b : HilbertBasis ι ℝ H) (D : Set ι) : H →L[ℝ] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((l2DeflateOp D).comp b.repr.toLinearIsometry.toContinuousLinearMap)

/-- Coordinate formula for `deflateProj` in the Hilbert basis `b`. -/
@[simp] theorem deflateProj_repr_apply (b : HilbertBasis ι ℝ H) (D : Set ι) (v : H) (m : ι) :
    b.repr (deflateProj b D v) m = Dᶜ.indicator (b.repr v) m := by
  simp only [deflateProj, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]; rfl

/-- Deflated eigenmodes lie in the kernel of `deflateProj`. -/
theorem deflateProj_basis_of_mem (b : HilbertBasis ι ℝ H) (D : Set ι) {m : ι} (hm : m ∈ D) :
    deflateProj b D (b m) = 0 := by
  classical
  apply b.repr.injective; ext j
  rw [deflateProj_repr_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  by_cases hj : j ∈ D
  · exact Set.indicator_of_notMem (show j ∉ Dᶜ by simpa using hj) _
  · rw [Set.indicator_of_mem (show j ∈ Dᶜ from hj), b.repr_self, lp.single_apply, Pi.single_apply]
    have hne : j ≠ m := fun h ↦ hj (h ▸ hm)
    simp [hne]

/-- Non-deflated eigenmodes are fixed by `deflateProj`. -/
theorem deflateProj_basis_of_not_mem (b : HilbertBasis ι ℝ H) (D : Set ι) {m : ι} (hm : m ∉ D) :
    deflateProj b D (b m) = b m := by
  classical
  apply b.repr.injective; ext j
  rw [deflateProj_repr_apply]
  by_cases hj : j ∈ D
  · rw [Set.indicator_of_notMem (show j ∉ Dᶜ by simpa using hj), b.repr_self, lp.single_apply,
      Pi.single_apply]
    have hne : j ≠ m := fun h ↦ hm (h ▸ hj)
    simp [hne]
  · exact Set.indicator_of_mem (show j ∈ Dᶜ from hj) _

/-- Idempotence of `deflateProj`. -/
theorem deflateProj_idempotent (b : HilbertBasis ι ℝ H) (D : Set ι) (v : H) :
    deflateProj b D (deflateProj b D v) = deflateProj b D v := by
  apply b.repr.injective; ext m
  by_cases hm : m ∈ D
  · simp [deflateProj_repr_apply, Set.indicator_of_notMem (show m ∉ Dᶜ by simpa using hm)]
  · simp [deflateProj_repr_apply, Set.indicator_of_mem (show m ∈ Dᶜ from hm)]

/-- Symmetry of `deflateProj` with respect to the real inner product. -/
theorem deflateProj_isSymmetric (b : HilbertBasis ι ℝ H) (D : Set ι) :
    ∀ x y : H, ⟪deflateProj b D x, y⟫_ℝ = ⟪x, deflateProj b D y⟫_ℝ := fun x y ↦ by
  rw [← b.repr.inner_map_map (deflateProj b D x) y,
    ← b.repr.inner_map_map x (deflateProj b D y), lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m ∈ D
  · simp [deflateProj_repr_apply, Set.indicator_of_notMem (show m ∉ Dᶜ by simpa using hm)]
  · simp [deflateProj_repr_apply, Set.indicator_of_mem (show m ∈ Dᶜ from hm)]

/-- Finite-sum formula $P_D v = v - \sum_{m \in D} \langle \phi_m, v \rangle \phi_m$. -/
theorem deflateProj_finset_eq_sub_sum (b : HilbertBasis ι ℝ H) (D : Finset ι) (v : H) :
    deflateProj b (D : Set ι) v = v - ∑ m ∈ D, ⟪b m, v⟫_ℝ • b m := by
  classical
  apply b.repr.injective; ext j
  rw [deflateProj_repr_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, map_sum, lp_sum_apply]
  have hterm : ∀ m ∈ D, b.repr (⟪b m, v⟫_ℝ • b m) j = if m = j then b.repr v m else 0 := fun m _ ↦
    by rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply,
      Pi.single_apply, b.repr_apply_apply]; by_cases h : m = j <;> simp [h, Ne.symm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hj : j ∈ D
  · simp [hj]
  · simp [hj]

/-- Commutativity of `deflateProj` with `waveHoltzLinOp`. -/
theorem deflateProj_comm_waveHoltzLinOp (b : HilbertBasis ι ℝ H) (D : Set ι) (ω Tbar α : ℝ)
    (lam : ι → ℝ) (v : H) :
    deflateProj b D (waveHoltzLinOp b ω Tbar α lam v) =
      waveHoltzLinOp b ω Tbar α lam (deflateProj b D v) := by
  apply b.repr.injective; ext m
  by_cases hm : m ∈ D
  · simp [deflateProj_repr_apply, Set.indicator_of_notMem (show m ∉ Dᶜ by simpa using hm)]
  · simp [deflateProj_repr_apply, Set.indicator_of_mem (show m ∈ Dᶜ from hm)]

/-- Deflated WaveHoltz linear operator $S_D = P_D \circ S$. -/
noncomputable def deflatedWaveHoltzLinOp (b : HilbertBasis ι ℝ H) (D : Set ι) (ω Tbar α : ℝ)
    (lam : ι → ℝ) : H →L[ℝ] H := (deflateProj b D).comp (waveHoltzLinOp b ω Tbar α lam)

theorem deflatedWaveHoltzLinOp_def :
    deflatedWaveHoltzLinOp = fun (b : HilbertBasis ι ℝ H) (D : Set ι) (ω Tbar α : ℝ)
      (lam : ι → ℝ) ↦ (deflateProj b D).comp (waveHoltzLinOp b ω Tbar α lam) := by rfl

/-- Coordinate formula for `deflatedWaveHoltzLinOp` in the Hilbert basis `b`. -/
@[simp] theorem deflatedWaveHoltzLinOp_repr_apply (b : HilbertBasis ι ℝ H) (D : Set ι)
    (ω Tbar α : ℝ) (lam : ι → ℝ) (v : H) (m : ι) :
    b.repr (deflatedWaveHoltzLinOp b D ω Tbar α lam v) m =
      Dᶜ.indicator (fun j ↦ Real.cosineFilter ω Tbar α (lam j) * b.repr v j) m := by
  rw [deflatedWaveHoltzLinOp, ContinuousLinearMap.comp_apply, deflateProj_repr_apply]
  by_cases hm : m ∈ D
  · simp [Set.indicator_of_notMem (show m ∉ Dᶜ by simpa using hm)]
  · simp [Set.indicator_of_mem (show m ∈ Dᶜ from hm)]

/-- Deflated eigenmodes are annihilated by `deflatedWaveHoltzLinOp`. -/
theorem deflatedWaveHoltzLinOp_basis_of_mem (b : HilbertBasis ι ℝ H) (D : Set ι) (ω Tbar α : ℝ)
    (lam : ι → ℝ) {m : ι} (hm : m ∈ D) : deflatedWaveHoltzLinOp b D ω Tbar α lam (b m) = 0 := by
  rw [deflatedWaveHoltzLinOp, ContinuousLinearMap.comp_apply, waveHoltzLinOp_basis, map_smul,
    deflateProj_basis_of_mem b D hm, smul_zero]

/-- Eigenvalue action of `deflatedWaveHoltzLinOp` on non-deflated eigenmodes. -/
theorem deflatedWaveHoltzLinOp_basis_of_not_mem (b : HilbertBasis ι ℝ H) (D : Set ι)
    (ω Tbar α : ℝ) (lam : ι → ℝ) {m : ι} (hm : m ∉ D) :
    deflatedWaveHoltzLinOp b D ω Tbar α lam (b m) = Real.cosineFilter ω Tbar α (lam m) • b m := by
  rw [deflatedWaveHoltzLinOp, ContinuousLinearMap.comp_apply, waveHoltzLinOp_basis, map_smul,
    deflateProj_basis_of_not_mem b D hm]

/-- Symmetry of `deflatedWaveHoltzLinOp` with respect to the real inner product. -/
theorem deflatedWaveHoltzLinOp_isSymmetric (b : HilbertBasis ι ℝ H) (D : Set ι) (ω Tbar α : ℝ)
    (lam : ι → ℝ) :
    ∀ x y : H, ⟪deflatedWaveHoltzLinOp b D ω Tbar α lam x, y⟫_ℝ =
      ⟪x, deflatedWaveHoltzLinOp b D ω Tbar α lam y⟫_ℝ := fun x y ↦ by
  rw [deflatedWaveHoltzLinOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    deflateProj_isSymmetric, waveHoltzLinOp_isSymmetric, deflateProj_comm_waveHoltzLinOp]

/-- Coordinate formula for positive powers of `deflatedWaveHoltzLinOp`. -/
theorem deflatedWaveHoltzLinOp_pow_repr_apply (b : HilbertBasis ι ℝ H) (D : Set ι)
    (ω Tbar α : ℝ) (lam : ι → ℝ) {k : ℕ} (hk : 1 ≤ k) (v : H) (m : ι) :
    b.repr ((deflatedWaveHoltzLinOp b D ω Tbar α lam ^ k) v) m =
      Dᶜ.indicator (fun j ↦ Real.cosineFilter ω Tbar α (lam j) ^ k * b.repr v j) m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); clear hk
  induction n with
  | zero => simp [pow_one]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      deflatedWaveHoltzLinOp_repr_apply]
    by_cases hm : m ∈ D
    · simp [Set.indicator_of_notMem (show m ∉ Dᶜ by simpa using hm)]
    · rw [Set.indicator_of_mem (show m ∈ Dᶜ from hm), ih,
        Set.indicator_of_mem (show m ∈ Dᶜ from hm), Set.indicator_of_mem (show m ∈ Dᶜ from hm),
        ← mul_assoc, ← pow_succ']

/-- Action of powers of `deflatedWaveHoltzLinOp` on non-deflated eigenmodes. -/
theorem deflatedWaveHoltzLinOp_pow_basis_of_not_mem (b : HilbertBasis ι ℝ H) (D : Set ι)
    (ω Tbar α : ℝ) (lam : ι → ℝ) (k : ℕ) {m : ι} (hm : m ∉ D) :
    (deflatedWaveHoltzLinOp b D ω Tbar α lam ^ k) (b m) =
      Real.cosineFilter ω Tbar α (lam m) ^ k • b m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
      deflatedWaveHoltzLinOp_basis_of_not_mem b D ω Tbar α lam hm, smul_smul, mul_comm,
      ← pow_succ']

/-- Positive powers of `deflatedWaveHoltzLinOp` absorb `deflateProj` on the right. -/
theorem deflatedWaveHoltzLinOp_pow_deflateProj (b : HilbertBasis ι ℝ H) (D : Set ι)
    (ω Tbar α : ℝ) (lam : ι → ℝ) {k : ℕ} (hk : 1 ≤ k) (v : H) :
    (deflatedWaveHoltzLinOp b D ω Tbar α lam ^ k) (deflateProj b D v) =
      (deflatedWaveHoltzLinOp b D ω Tbar α lam ^ k) v := by
  apply b.repr.injective; ext m
  rw [deflatedWaveHoltzLinOp_pow_repr_apply b D ω Tbar α lam hk,
    deflatedWaveHoltzLinOp_pow_repr_apply b D ω Tbar α lam hk]
  by_cases hm : m ∈ D
  · simp [Set.indicator_of_notMem (show m ∉ Dᶜ by simpa using hm)]
  · simp [Set.indicator_of_mem (show m ∈ Dᶜ from hm)]

/-- Exact operator norm of `deflatedWaveHoltzLinOp` when $|\beta(\lambda_m)|$ attains its
maximum over $D^c$. -/
theorem deflatedWaveHoltzLinOp_norm_eq (b : HilbertBasis ι ℝ H) (D : Set ι) (ω Tbar α : ℝ)
    (lam : ι → ℝ) {m₀ : ι} (hm₀ : m₀ ∉ D)
    (hmax : ∀ m : ι, m ∉ D →
      |Real.cosineFilter ω Tbar α (lam m)| ≤ |Real.cosineFilter ω Tbar α (lam m₀)|) :
    ‖deflatedWaveHoltzLinOp b D ω Tbar α lam‖ = |Real.cosineFilter ω Tbar α (lam m₀)| := by
  set SD := deflatedWaveHoltzLinOp b D ω Tbar α lam
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound SD (abs_nonneg _) fun v ↦ ?_) ?_
  · rw [← b.repr.norm_map (SD v), ← b.repr.norm_map v]
    refine l2_norm_le_mul_of_abs_le (abs_nonneg _) fun m ↦ ?_
    rw [deflatedWaveHoltzLinOp_repr_apply]
    by_cases hm : m ∈ D
    · rw [Set.indicator_of_notMem (show m ∉ Dᶜ by simpa using hm), abs_zero]
      exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    · rw [Set.indicator_of_mem (show m ∈ Dᶜ from hm), abs_mul]
      exact mul_le_mul_of_nonneg_right (hmax m hm) (abs_nonneg _)
  · have hle := ContinuousLinearMap.le_opNorm SD (b m₀)
    rwa [deflatedWaveHoltzLinOp_basis_of_not_mem b D ω Tbar α lam hm₀, norm_smul,
      Real.norm_eq_abs, b.orthonormal.1 m₀, mul_one, mul_one] at hle

/-- Deflated WaveHoltz fixed-point iteration applying one WaveHoltz step then deflation. -/
noncomputable def deflatedWaveHoltzIter (b : HilbertBasis ι ℝ H) (D : Set ι) (ω Tbar α : ℝ)
    (lam : ι → ℝ) (u v₀ : H) : ℕ → H
  | 0 => v₀
  | k + 1 => deflateProj b D
      (waveHoltzLinOp b ω Tbar α lam (deflatedWaveHoltzIter b D ω Tbar α lam u v₀ k) +
        (u - waveHoltzLinOp b ω Tbar α lam u))

@[simp] theorem deflatedWaveHoltzIter_zero (b : HilbertBasis ι ℝ H) (D : Set ι) (ω Tbar α : ℝ)
    (lam : ι → ℝ) (u v₀ : H) : deflatedWaveHoltzIter b D ω Tbar α lam u v₀ 0 = v₀ := by rfl

@[simp] theorem deflatedWaveHoltzIter_succ (b : HilbertBasis ι ℝ H) (D : Set ι) (ω Tbar α : ℝ)
    (lam : ι → ℝ) (u v₀ : H) (k : ℕ) :
    deflatedWaveHoltzIter b D ω Tbar α lam u v₀ (k + 1) = deflateProj b D
      (waveHoltzLinOp b ω Tbar α lam (deflatedWaveHoltzIter b D ω Tbar α lam u v₀ k) +
        (u - waveHoltzLinOp b ω Tbar α lam u)) := by rfl

private lemma deflatedWaveHoltzIter_succ_sub_proj (b : HilbertBasis ι ℝ H) (D : Set ι)
    (ω Tbar α : ℝ) (lam : ι → ℝ) (u v₀ : H) (k : ℕ) :
    deflatedWaveHoltzIter b D ω Tbar α lam u v₀ (k + 1) - deflateProj b D u =
      deflatedWaveHoltzLinOp b D ω Tbar α lam
        (deflatedWaveHoltzIter b D ω Tbar α lam u v₀ k - deflateProj b D u) := by
  have hPSu : deflateProj b D (waveHoltzLinOp b ω Tbar α lam (deflateProj b D u)) =
      deflateProj b D (waveHoltzLinOp b ω Tbar α lam u) := by
    rw [← deflateProj_comm_waveHoltzLinOp, deflateProj_idempotent]
  rw [deflatedWaveHoltzIter_succ, deflatedWaveHoltzLinOp, ContinuousLinearMap.comp_apply,
    map_add, map_sub, map_sub, map_sub, hPSu]; abel

/-- Exact error propagation $v^{(k)} - P_D u = S_D^k (v^{(0)} - P_D u)$ for all $k \ge 0$. -/
theorem deflatedWaveHoltzIter_sub_proj_all (b : HilbertBasis ι ℝ H) (D : Set ι) (ω Tbar α : ℝ)
    (lam : ι → ℝ) (u v₀ : H) (k : ℕ) :
    deflatedWaveHoltzIter b D ω Tbar α lam u v₀ k - deflateProj b D u =
      (deflatedWaveHoltzLinOp b D ω Tbar α lam ^ k) (v₀ - deflateProj b D u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [deflatedWaveHoltzIter_succ_sub_proj, ih, pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]

/-- Exact error propagation $v^{(k)} - P_D u = S_D^k (v^{(0)} - u)$ for all $k \ge 1$. -/
theorem deflatedWaveHoltzIter_sub_proj (b : HilbertBasis ι ℝ H) (D : Set ι) (ω Tbar α : ℝ)
    (lam : ι → ℝ) (u v₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    deflatedWaveHoltzIter b D ω Tbar α lam u v₀ k - deflateProj b D u =
      (deflatedWaveHoltzLinOp b D ω Tbar α lam ^ k) (v₀ - u) := by
  have hdiff : deflateProj b D (v₀ - deflateProj b D u) = deflateProj b D (v₀ - u) := by
    rw [map_sub, map_sub, deflateProj_idempotent]
  rw [deflatedWaveHoltzIter_sub_proj_all,
    ← deflatedWaveHoltzLinOp_pow_deflateProj b D ω Tbar α lam hk, hdiff,
    deflatedWaveHoltzLinOp_pow_deflateProj b D ω Tbar α lam hk]

/-- Post-convergence inflation $v + \sum_{m \in D} \frac{\langle \phi_m, f \rangle}{\omega^2 -
\lambda_m^2} \phi_m$. -/
noncomputable def inflateSol (b : HilbertBasis ι ℝ H) (D : Finset ι) (ω : ℝ) (lam : ι → ℝ)
    (f v : H) : H := v + ∑ m ∈ D, (⟪b m, f⟫_ℝ / (ω ^ 2 - lam m ^ 2)) • b m

theorem inflateSol_def :
    inflateSol = fun (b : HilbertBasis ι ℝ H) (D : Finset ι) (ω : ℝ) (lam : ι → ℝ) (f v : H) ↦
      v + ∑ m ∈ D, (⟪b m, f⟫_ℝ / (ω ^ 2 - lam m ^ 2)) • b m := by rfl

@[simp] theorem inflateSol_apply (b : HilbertBasis ι ℝ H) (D : Finset ι) (ω : ℝ) (lam : ι → ℝ)
    (f v : H) :
    inflateSol b D ω lam f v = v + ∑ m ∈ D, (⟪b m, f⟫_ℝ / (ω ^ 2 - lam m ^ 2)) • b m := by rfl

/-- Error identity for post-convergence inflation under the modal Helmholtz relation on $D$. -/
theorem inflateSol_eq_add_sub_deflateProj (b : HilbertBasis ι ℝ H) (D : Finset ι) (ω : ℝ)
    (lam : ι → ℝ) (f u v : H)
    (hu : ∀ m ∈ D, b.repr u m = ⟪b m, f⟫_ℝ / (ω ^ 2 - lam m ^ 2)) :
    inflateSol b D ω lam f v - u = v - deflateProj b (D : Set ι) u := by
  have hsum : ∑ m ∈ D, (⟪b m, f⟫_ℝ / (ω ^ 2 - lam m ^ 2)) • b m = ∑ m ∈ D, ⟪b m, u⟫_ℝ • b m :=
    Finset.sum_congr rfl fun m hm ↦ by rw [← b.repr_apply_apply u m, hu m hm]
  rw [inflateSol_apply, deflateProj_finset_eq_sub_sum, hsum]; abel

/-- Inflating `deflateProj b D u` recovers `u`. -/
theorem inflateSol_deflateProj (b : HilbertBasis ι ℝ H) (D : Finset ι) (ω : ℝ) (lam : ι → ℝ)
    (f u : H) (hu : ∀ m ∈ D, b.repr u m = ⟪b m, f⟫_ℝ / (ω ^ 2 - lam m ^ 2)) :
    inflateSol b D ω lam f (deflateProj b (D : Set ι) u) = u :=
  sub_eq_zero.mp (by rw [inflateSol_eq_add_sub_deflateProj b D ω lam f u _ hu, sub_self])

/-- Attainment of the maximum of $|\beta(\lambda_m)|$ over $D^c \subset \mathbb{N}$. -/
theorem exists_isMaxOn_abs_cosineFilter_nat_compl {ω Tbar α : ℝ} (hTbar : Tbar ≠ 0)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {D : Set ℕ} (hDc : Dᶜ.Nonempty) :
    ∃ m₀ : ℕ, m₀ ∉ D ∧ ∀ m : ℕ, m ∉ D →
      |Real.cosineFilter ω Tbar α (lam m)| ≤ |Real.cosineFilter ω Tbar α (lam m₀)| := by
  classical
  let g : ℕ → ℝ := fun m ↦ |Real.cosineFilter ω Tbar α (lam m)|
  by_cases hall : ∀ m : ℕ, m ∉ D → g m = 0
  · obtain ⟨k₀, hk₀⟩ := hDc
    exact ⟨k₀, hk₀, fun m hm ↦ show g m ≤ g k₀ by rw [hall m hm, hall k₀ hk₀]⟩
  · push Not at hall; obtain ⟨k, hkD, hgk_ne⟩ := hall
    have hlim : Tendsto g atTop (𝓝 0) := by
      simpa [g, abs_zero] using ((tendsto_cosineFilter_atTop ω hTbar α).comp hlam).abs
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (Iio_mem_nhds (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hgk_ne))))
    set M := max N (k + 1); set Sfin := (Finset.range M).filter (fun m ↦ m ∉ D)
    have hk_mem : k ∈ Sfin := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right N (k + 1))), hkD⟩
    obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := Finset.exists_max_image Sfin g ⟨k, hk_mem⟩
    refine ⟨m₀, (Finset.mem_filter.mp hm₀_mem).2, fun m hmD ↦ ?_⟩
    by_cases hm : m < M
    · exact hm₀_max m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hmD⟩)
    · push Not at hm
      exact le_trans (hN m (le_trans (le_max_left N (k + 1)) hm)).le (hm₀_max k hk_mem)

/-- Deflated WaveHoltz convergence rate for an arbitrary spectrum whose filter modulus attains a
maximum strictly below $1$ outside $D$. -/
theorem waveHoltz_deflation_convergence_rate_of_isMax (b : HilbertBasis ι ℝ H) (D : Set ι)
    (ω Tbar α : ℝ) (lam : ι → ℝ) (u : H)
    (hmax : ∃ m₀ : ι, m₀ ∉ D ∧
      (∀ m : ι, m ∉ D →
        |Real.cosineFilter ω Tbar α (lam m)| ≤ |Real.cosineFilter ω Tbar α (lam m₀)|) ∧
      |Real.cosineFilter ω Tbar α (lam m₀)| < 1) :
    let μD := ⨆ m : {m : ι // m ∉ D}, |Real.cosineFilter ω Tbar α (lam m.1)|
    (∃ m₀ : ι, m₀ ∉ D ∧ μD = |Real.cosineFilter ω Tbar α (lam m₀)|) ∧
      (0 ≤ μD ∧ μD < 1) ∧
      ‖deflatedWaveHoltzLinOp b D ω Tbar α lam‖ = μD ∧
      (∀ v₀ : H, ∀ k : ℕ, 1 ≤ k →
        ‖deflatedWaveHoltzIter b D ω Tbar α lam u v₀ k - deflateProj b D u‖ ≤
          μD ^ k * ‖deflateProj b D (v₀ - u)‖) ∧
      (∃ v₀ : H, deflateProj b D v₀ = v₀ ∧ v₀ ≠ deflateProj b D u ∧
        ∀ k : ℕ,
          ‖deflatedWaveHoltzIter b D ω Tbar α lam u v₀ k - deflateProj b D u‖ =
            μD ^ k * ‖v₀ - deflateProj b D u‖) ∧
      (∀ v₀ : H,
        Tendsto (deflatedWaveHoltzIter b D ω Tbar α lam u v₀) atTop (𝓝 (deflateProj b D u))) := by
  intro μD; obtain ⟨m₀, hm₀D, hm₀_max, hm₀_lt⟩ := hmax
  have : Nonempty {m : ι // m ∉ D} := ⟨⟨m₀, hm₀D⟩⟩
  set SD := deflatedWaveHoltzLinOp b D ω Tbar α lam
  have hμ_eq : μD = |Real.cosineFilter ω Tbar α (lam m₀)| := by
    dsimp only [μD]
    exact le_antisymm (ciSup_le fun m ↦ hm₀_max m.1 m.2) (le_ciSup
      (f := fun m : {m : ι // m ∉ D} ↦ |Real.cosineFilter ω Tbar α (lam m.1)|)
      ⟨|Real.cosineFilter ω Tbar α (lam m₀)|, forall_mem_range.mpr fun m ↦ hm₀_max m.1 m.2⟩
      ⟨m₀, hm₀D⟩)
  have hμ_nn : 0 ≤ μD := by rw [hμ_eq]; exact abs_nonneg _
  have hμ_lt : μD < 1 := by rwa [hμ_eq]
  have hnorm : ‖SD‖ = μD := by
    rw [hμ_eq]; exact deflatedWaveHoltzLinOp_norm_eq b D ω Tbar α lam hm₀D hm₀_max
  have hpow : ∀ w : H, ∀ k : ℕ, ‖(SD ^ k) w‖ ≤ μD ^ k * ‖w‖ := fun w k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      calc ‖SD ((SD ^ k) w)‖ ≤ ‖SD‖ * ‖(SD ^ k) w‖ := ContinuousLinearMap.le_opNorm SD _
        _ = μD * ‖(SD ^ k) w‖ := by rw [hnorm]
        _ ≤ μD * (μD ^ k * ‖w‖) := mul_le_mul_of_nonneg_left ih hμ_nn
        _ = μD ^ (k + 1) * ‖w‖ := by rw [pow_succ']; ring
  have hbound : ∀ v₀ : H, ∀ k : ℕ, 1 ≤ k →
      ‖deflatedWaveHoltzIter b D ω Tbar α lam u v₀ k - deflateProj b D u‖ ≤
        μD ^ k * ‖deflateProj b D (v₀ - u)‖ := fun v₀ k hk ↦ by
    rw [deflatedWaveHoltzIter_sub_proj b D ω Tbar α lam u v₀ hk,
      ← deflatedWaveHoltzLinOp_pow_deflateProj b D ω Tbar α lam hk]
    exact hpow _ k
  have hsharp : ∃ v₀ : H, deflateProj b D v₀ = v₀ ∧ v₀ ≠ deflateProj b D u ∧
      ∀ k : ℕ, ‖deflatedWaveHoltzIter b D ω Tbar α lam u v₀ k - deflateProj b D u‖ =
        μD ^ k * ‖v₀ - deflateProj b D u‖ :=
    ⟨deflateProj b D u + b m₀,
      by rw [map_add, deflateProj_idempotent, deflateProj_basis_of_not_mem b D hm₀D],
      fun h ↦ by
        have h0 : b m₀ = 0 := by simpa using congrArg (fun z ↦ z - deflateProj b D u) h
        have h1 : ‖b m₀‖ = 1 := b.orthonormal.1 m₀
        rw [h0, norm_zero] at h1; norm_num at h1, fun k ↦ by
        rw [deflatedWaveHoltzIter_sub_proj_all, add_sub_cancel_left,
          deflatedWaveHoltzLinOp_pow_basis_of_not_mem b D ω Tbar α lam k hm₀D,
          norm_smul, Real.norm_eq_abs, abs_pow, hμ_eq, b.orthonormal.1 m₀, mul_one]⟩
  refine ⟨⟨m₀, hm₀D, hμ_eq⟩, ⟨hμ_nn, hμ_lt⟩, hnorm, hbound, hsharp, fun v₀ ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk; exact hbound v₀ k hk) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ_nn hμ_lt).mul_const
    (‖deflateProj b D (v₀ - u)‖)

/-- Deflated WaveHoltz convergence rate for nonnegative eigenvalues $\lambda_m \to +\infty$
avoiding $\omega$ at $\alpha = 1/2$, including monotonicity and strict rate reduction when all
maximizing modes are deflated. -/
theorem waveHoltz_deflation_convergence_rate (b : HilbertBasis ℕ ℝ H)
    {ω : ℝ} {Np : ℕ} (hω : 0 < ω) (hNp : 1 ≤ Np)
    {lam : ℕ → ℝ} (hlam_nonneg : ∀ m, 0 ≤ lam m) (hlam_ne : ∀ m, lam m ≠ ω)
    (hlam_tendsto : Tendsto lam atTop atTop) {D : Set ℕ} (hDc : Dᶜ.Nonempty) (u : H) :
    let Tbar := waveHoltzFinalTime ω Np
    let μD := ⨆ m : {m : ℕ // m ∉ D}, |Real.cosineFilter ω Tbar (1 / 2) (lam m.1)|
    let μ := ⨆ m : ℕ, |Real.cosineFilter ω Tbar (1 / 2) (lam m)|
    (∃ m₀ : ℕ, m₀ ∉ D ∧ μD = |Real.cosineFilter ω Tbar (1 / 2) (lam m₀)|) ∧
      (0 ≤ μD ∧ μD < 1) ∧
      (μD ≤ μ ∧ ((∀ m : ℕ, |Real.cosineFilter ω Tbar (1 / 2) (lam m)| = μ → m ∈ D) → μD < μ)) ∧
      ‖deflatedWaveHoltzLinOp b D ω Tbar (1 / 2) lam‖ = μD ∧
      (∀ v₀ : H, ∀ k : ℕ, 1 ≤ k →
        ‖deflatedWaveHoltzIter b D ω Tbar (1 / 2) lam u v₀ k - deflateProj b D u‖ ≤
          μD ^ k * ‖deflateProj b D (v₀ - u)‖) ∧
      (∃ v₀ : H, deflateProj b D v₀ = v₀ ∧ v₀ ≠ deflateProj b D u ∧
        ∀ k : ℕ,
          ‖deflatedWaveHoltzIter b D ω Tbar (1 / 2) lam u v₀ k - deflateProj b D u‖ =
            μD ^ k * ‖v₀ - deflateProj b D u‖) ∧
      (∀ v₀ : H,
        Tendsto (deflatedWaveHoltzIter b D ω Tbar (1 / 2) lam u v₀)
          atTop (𝓝 (deflateProj b D u))) := by
  intro Tbar μD μ
  obtain ⟨m₀, hm₀D, hm₀_max⟩ := exists_isMaxOn_abs_cosineFilter_nat_compl (ω := ω) (α := 1 / 2)
    (waveHoltzFinalTime_pos hω hNp).ne' hlam_tendsto hDc
  obtain ⟨⟨m₁, hm₁D, hm₁_eq⟩, hμ_bounds, hnorm, hbound, hsharp, htend⟩ :=
    waveHoltz_deflation_convergence_rate_of_isMax b D ω Tbar (1 / 2) lam u
      ⟨m₀, hm₀D, hm₀_max, abs_cosineFilter_half_lt_one hω hNp (hlam_nonneg m₀) (hlam_ne m₀)⟩
  have hmono : μD ≤ μ := by
    change (⨆ m : {m : ℕ // m ∉ D}, |Real.cosineFilter ω Tbar (1 / 2) (lam m.1)|) ≤ μ
    rw [hm₁_eq]
    exact le_ciSup (f := fun m : ℕ ↦ |Real.cosineFilter ω Tbar (1 / 2) (lam m)|)
      ⟨2 + |(1 / 2 : ℝ)|, forall_mem_range.mpr fun _ ↦ Real.abs_cosineFilter_le ..⟩ m₁
  have hstrict : (∀ m : ℕ, |Real.cosineFilter ω Tbar (1 / 2) (lam m)| = μ → m ∈ D) → μD < μ :=
    fun hall ↦ lt_of_le_of_ne hmono fun heq ↦ hm₁D (hall m₁ (hm₁_eq.symm.trans heq))
  exact ⟨⟨m₁, hm₁D, hm₁_eq⟩, hμ_bounds, ⟨hmono, hstrict⟩, hnorm, hbound, hsharp, htend⟩

/-- Convergence of the inflated deflated WaveHoltz iterates to `u` for finite $D$. -/
theorem tendsto_inflateSol_deflatedWaveHoltzIter (b : HilbertBasis ℕ ℝ H) (D : Finset ℕ)
    {ω : ℝ} {Np : ℕ} (hω : 0 < ω) (hNp : 1 ≤ Np)
    {lam : ℕ → ℝ} (hlam_nonneg : ∀ m, 0 ≤ lam m) (hlam_ne : ∀ m, lam m ≠ ω)
    (hlam_tendsto : Tendsto lam atTop atTop) (f u : H)
    (hu : ∀ m ∈ D, b.repr u m = ⟪b m, f⟫_ℝ / (ω ^ 2 - lam m ^ 2)) (v₀ : H) :
    Tendsto (fun k ↦ inflateSol b D ω lam f
      (deflatedWaveHoltzIter b (D : Set ℕ) ω (waveHoltzFinalTime ω Np) (1 / 2) lam u v₀ k))
      atTop (𝓝 u) := by
  have hDc : ((D : Set ℕ)ᶜ).Nonempty := ⟨D.sup id + 1, fun hmem ↦ by
    have : D.sup id + 1 ≤ D.sup id := Finset.le_sup (f := id) (Finset.mem_coe.mp hmem); omega⟩
  have htend := (waveHoltz_deflation_convergence_rate b hω hNp hlam_nonneg hlam_ne hlam_tendsto
    hDc u).2.2.2.2.2.2 v₀
  have hcont : Continuous (fun v : H ↦ inflateSol b D ω lam f v) := by
    rw [show (fun v : H ↦ inflateSol b D ω lam f v) =
        fun v ↦ v + ∑ m ∈ D, (⟪b m, f⟫_ℝ / (ω ^ 2 - lam m ^ 2)) • b m from
      funext (inflateSol_apply b D ω lam f)]
    exact continuous_id.add continuous_const
  have hcomp := hcont.continuousAt.tendsto.comp htend
  rwa [inflateSol_deflateProj b D ω lam f u hu] at hcomp

/-- Algebraic reversal $A x = \lambda B x \iff B x = \lambda^{-1} A x$ for nonzero $\lambda$. -/
theorem generalized_eig_reverse {I 𝕜 : Type*} [Fintype I] [Field 𝕜]
    (A B : Matrix I I 𝕜) (x : I → 𝕜) {lam : 𝕜} (hlam : lam ≠ 0) :
    A *ᵥ x = lam • (B *ᵥ x) ↔ B *ᵥ x = lam⁻¹ • (A *ᵥ x) :=
  ⟨fun h ↦ by rw [h, inv_smul_smul₀ hlam], fun h ↦ by rw [h, smul_inv_smul₀ hlam]⟩

/-- When $A$ is nonsingular and $x \neq 0$, any generalized eigenpair $A x = \lambda B x$ has
$\lambda \neq 0$ and satisfies $B x = \lambda^{-1} A x$ and $(A^{-1} B) x = \lambda^{-1} x$. -/
theorem generalized_eig_reverse_of_isUnit {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [Field 𝕜]
    {A : Matrix I I 𝕜} (hA : IsUnit A) (B : Matrix I I 𝕜) {x : I → 𝕜} (hx : x ≠ 0) {lam : 𝕜}
    (heig : A *ᵥ x = lam • (B *ᵥ x)) :
    lam ≠ 0 ∧ B *ᵥ x = lam⁻¹ • (A *ᵥ x) ∧ (A⁻¹ * B) *ᵥ x = lam⁻¹ • x := by
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)
  have hlam : lam ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at heig
    exact hx (by calc x = (1 : Matrix I I 𝕜) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (A⁻¹ * A) *ᵥ x := by rw [hinvA]
      _ = A⁻¹ *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x A⁻¹ A).symm
      _ = 0 := by rw [heig, Matrix.mulVec_zero])
  have hrev : B *ᵥ x = lam⁻¹ • (A *ᵥ x) := (generalized_eig_reverse A B x hlam).mp heig
  refine ⟨hlam, hrev, ?_⟩
  rw [← Matrix.mulVec_mulVec, hrev, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinvA,
    Matrix.one_mulVec]

end Deflation

/-! ### Krylov / GMRES reformulation and optimality over fixed-point iteration -/

section Krylov

/-- Decomposition and matrix-free evaluation identities for $W(v, f) = S v + b(f)$ and
$A = I - S$. -/
theorem affine_waveHoltz_decomp {R V F : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup F] [Module R F] (S : V →ₗ[R] V) (b_op : F →ₗ[R] V) (v : V) (f : F) :
    let W : V → F → V := fun x g ↦ S x + b_op g
    let A : V →ₗ[R] V := LinearMap.id - S
    W 0 f = b_op f ∧ W v 0 = S v ∧ W v f - W 0 f = S v ∧
      (v = W v f ↔ A v = b_op f) ∧ A v = v - W v f + W 0 f ∧ A v = v - W v 0 := by
  refine ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.id_apply]
    exact ⟨fun h ↦ sub_eq_iff_eq_add'.mpr h, fun h ↦ sub_eq_iff_eq_add'.mp h⟩
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, map_zero, zero_add]; abel
  · simp only [LinearMap.sub_apply, LinearMap.id_apply, map_zero, add_zero]

section HilbertSpectrum
variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Eigenvalue action of $A = I - S$ on each Hilbert-basis vector. -/
theorem one_sub_waveHoltzLinOp_basis (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ)
    (m : ι) :
    ((1 : H →L[ℝ] H) - waveHoltzLinOp b ω Tbar α lam) (b m) =
      (1 - Real.cosineFilter ω Tbar α (lam m)) • b m := by
  rw [sub_apply, one_apply_eq_self, waveHoltzLinOp_basis, sub_smul, one_smul]

/-- Symmetry of $A = I - S$ with respect to the real inner product. -/
theorem one_sub_waveHoltzLinOp_isSymmetric (b : HilbertBasis ι ℝ H) (ω Tbar α : ℝ) (lam : ι → ℝ) :
    ∀ x y : H, ⟪((1 : H →L[ℝ] H) - waveHoltzLinOp b ω Tbar α lam) x, y⟫_ℝ =
      ⟪x, ((1 : H →L[ℝ] H) - waveHoltzLinOp b ω Tbar α lam) y⟫_ℝ := fun x y ↦ by
  simp only [sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
    waveHoltzLinOp_isSymmetric]

/-- Eigenvalue bounds $0 < 1 - \beta(\lambda) \le 3/2$ at $\alpha = 1/2$ away from resonance. -/
theorem one_sub_cosineFilter_half_bounds {ω : ℝ} {Np : ℕ} (hω : 0 < ω) (hNp : 1 ≤ Np)
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam_ne : lam ≠ ω) :
    0 < 1 - Real.cosineFilter ω (waveHoltzFinalTime ω Np) (1 / 2) lam ∧
      1 - Real.cosineFilter ω (waveHoltzFinalTime ω Np) (1 / 2) lam ≤ 3 / 2 := by
  have hmem := cosineFilter_half_mem_Icc hω hNp hlam
  have hlt := (abs_lt.mp (abs_cosineFilter_half_lt_one hω hNp hlam hlam_ne)).2
  exact ⟨by linarith, by linarith⟩
end HilbertSpectrum

section DiscreteGMRES
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Discrete WaveHoltz fixed-point iteration $x_{k+1} = S_h x_k + b$ in Euclidean space. -/
noncomputable def discreteWaveHoltzFPI (S_h : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ℕ → EuclideanSpace ℝ I
  | 0 => x₀
  | k + 1 => S_h.toEuclideanLin (discreteWaveHoltzFPI S_h b x₀ k) + b

@[simp] theorem discreteWaveHoltzFPI_zero (S_h : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    discreteWaveHoltzFPI S_h b x₀ 0 = x₀ := by rfl

@[simp] theorem discreteWaveHoltzFPI_succ (S_h : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (k : ℕ) :
    discreteWaveHoltzFPI S_h b x₀ (k + 1) =
      S_h.toEuclideanLin (discreteWaveHoltzFPI S_h b x₀ k) + b := by rfl

/-- Exact residual representation of `discreteWaveHoltzFPI` for $A = I - S_h$, both as $S_h^k r_0$
and via the residual polynomial $(1 - X)^k$ applied to $A$. -/
theorem fpi_residual_eq (S_h : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let A : Matrix I I ℝ := 1 - S_h
    b - A.toEuclideanLin (discreteWaveHoltzFPI S_h b x₀ k) =
      (S_h ^ k).toEuclideanLin (b - A.toEuclideanLin x₀) ∧
    b - A.toEuclideanLin (discreteWaveHoltzFPI S_h b x₀ k) =
      (Polynomial.aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
        ((1 - Polynomial.X : ℝ[X]) ^ k)) (b - A.toEuclideanLin x₀) := by
  intro A
  have hpow : b - A.toEuclideanLin (discreteWaveHoltzFPI S_h b x₀ k) =
      (S_h ^ k).toEuclideanLin (b - A.toEuclideanLin x₀) := by
    induction k with
    | zero => simp [Matrix.toEuclideanLin]
    | succ k ih =>
      have hA : ∀ y : EuclideanSpace ℝ I, A.toEuclideanLin y = y - S_h.toEuclideanLin y :=
        fun y ↦ by simp only [A, map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin,
          Matrix.toLpLin_one, LinearMap.id_apply]
      rw [discreteWaveHoltzFPI_succ, hA, map_add,
        show b - (S_h.toEuclideanLin (discreteWaveHoltzFPI S_h b x₀ k) + b -
          (S_h.toEuclideanLin (S_h.toEuclideanLin (discreteWaveHoltzFPI S_h b x₀ k)) +
            S_h.toEuclideanLin b)) =
          S_h.toEuclideanLin (b - (discreteWaveHoltzFPI S_h b x₀ k -
            S_h.toEuclideanLin (discreteWaveHoltzFPI S_h b x₀ k))) by
          rw [map_sub, map_sub]; abel, ← hA, ih, pow_succ']
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  refine ⟨hpow, ?_⟩
  rw [hpow, Matrix.aeval_toEuclideanLin_eq]
  simp only [map_pow, map_sub, map_one, aeval_X, A, sub_sub_cancel]

/-- The residual polynomial $(1 - X)^k$ belongs to `Polynomial.residualPolySet ℝ k`. -/
theorem one_sub_X_pow_mem_residualPolySet (k : ℕ) :
    (1 - Polynomial.X : ℝ[X]) ^ k ∈ Polynomial.residualPolySet ℝ k := by
  refine Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le (natDegree_pow_le.trans ?_)),
      by simp⟩
  have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  exact (Nat.mul_le_mul_left k h1).trans (Nat.mul_one k).le

/-- Step-by-step GMRES residual dominance over WaveHoltz FPI for $A = I - S_h$. -/
theorem gmres_residual_le_fpi_residual {S_h : Matrix I I ℝ}
    (hA : IsUnit ((1 : Matrix I I ℝ) - S_h)) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let A : Matrix I I ℝ := 1 - S_h
    ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
      ‖b - A.toEuclideanLin (discreteWaveHoltzFPI S_h b x₀ k)‖ := by
  intro A
  have hres := (fpi_residual_eq S_h b x₀ k).2
  have hmin := (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ k).2
    ⟨(1 - Polynomial.X : ℝ[X]) ^ k, one_sub_X_pow_mem_residualPolySet k, rfl⟩
  dsimp only at hres hmin; rwa [← hres] at hmin
end DiscreteGMRES

end Krylov

/-! ### Mesh-independent convergence for the 1D Dirichlet Laplacian on $[0, 2\pi]$ -/

section Dirichlet1D

/-- Uniform grid spacing $h(m) = 2\pi / (m + 1)$ for $m$ interior grid points on $[0, 2\pi]$. -/
noncomputable def dirichlet1DGridSpacing (m : ℕ) : ℝ := 2 * Real.pi / ((m : ℝ) + 1)

theorem dirichlet1DGridSpacing_def :
    dirichlet1DGridSpacing = fun m : ℕ ↦ 2 * Real.pi / ((m : ℝ) + 1) := by rfl

@[simp] theorem dirichlet1DGridSpacing_apply (m : ℕ) :
    dirichlet1DGridSpacing m = 2 * Real.pi / ((m : ℝ) + 1) := by rfl

/-- Square root $\lambda_{h,k} = \frac{2}{h(m)} \sin\!\left(\frac{k \pi}{2(m + 1)}\right)$ of the
$k$-th discrete eigenvalue of the 1D finite-difference Dirichlet Laplacian on $[0, 2\pi]$. -/
noncomputable def dirichlet1DDiscreteEig (m k : ℕ) : ℝ :=
  (2 / dirichlet1DGridSpacing m) * Real.sin ((k : ℝ) * Real.pi / (2 * ((m : ℝ) + 1)))

theorem dirichlet1DDiscreteEig_def :
    dirichlet1DDiscreteEig = fun m k : ℕ ↦
      (2 / dirichlet1DGridSpacing m) * Real.sin ((k : ℝ) * Real.pi / (2 * ((m : ℝ) + 1))) :=
  by rfl

@[simp] theorem dirichlet1DDiscreteEig_apply (m k : ℕ) :
    dirichlet1DDiscreteEig m k =
      (2 / dirichlet1DGridSpacing m) * Real.sin ((k : ℝ) * Real.pi / (2 * ((m : ℝ) + 1))) :=
  by rfl

/-- Exact match between `dirichlet1DDiscreteEig m k ^ 2` and `Matrix.poissonTridiagEig`. -/
theorem dirichlet1DDiscreteEig_sq_eq_poissonTridiagEig {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    dirichlet1DDiscreteEig m k ^ 2 =
      (1 / dirichlet1DGridSpacing m ^ 2) * Matrix.poissonTridiagEig m ⟨k - 1, by omega⟩ := by
  rw [dirichlet1DDiscreteEig_apply, Matrix.poissonTridiagEig_def]
  have hk_cast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
  simp only [hk_cast]; ring

/-- Sinc representation of `dirichlet1DDiscreteEig` as $(k / 2)\,\mathrm{sinc}(k\pi/(2(m+1)))$.
-/
theorem dirichlet1DDiscreteEig_eq_mul_sinc (m k : ℕ) :
    dirichlet1DDiscreteEig m k =
      ((k : ℝ) / 2) * Real.sinc ((k : ℝ) * Real.pi / (2 * ((m : ℝ) + 1))) := by
  rw [dirichlet1DDiscreteEig_apply, dirichlet1DGridSpacing_apply]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    rw [Real.sinc_of_ne_zero (by positivity : (k : ℝ) * Real.pi / (2 * ((m : ℝ) + 1)) ≠ 0)]
    field_simp [Real.pi_ne_zero, (by positivity : (m : ℝ) + 1 ≠ 0), hk_pos.ne']

/-- Convergence $\lambda_{h,k}(m) \to k / 2$ of each fixed discrete 1D Dirichlet eigenvalue. -/
theorem tendsto_dirichlet1D_discreteEig (k : ℕ) :
    Tendsto (fun m : ℕ ↦ dirichlet1DDiscreteEig m k) atTop (𝓝 ((k : ℝ) / 2)) := by
  simp_rw [dirichlet1DDiscreteEig_eq_mul_sinc]
  have harg : Tendsto (fun m : ℕ ↦ (k : ℝ) * Real.pi / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
        two_pos)
  have hsinc := Real.continuous_sinc.continuousAt.tendsto.comp harg
  rw [Real.sinc_zero] at hsinc; simpa using hsinc.const_mul ((k : ℝ) / 2)

/-- Mesh-independent convergence $\beta(\lambda_{h,k}(m)) \to \beta(k / 2)$ as $m \to \infty$. -/
theorem tendsto_cosineFilter_dirichlet1D_discreteEig (ω Tbar α : ℝ) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ Real.cosineFilter ω Tbar α (dirichlet1DDiscreteEig m k)) atTop
      (𝓝 (Real.cosineFilter ω Tbar α ((k : ℝ) / 2))) :=
  (Real.continuous_cosineFilter ω Tbar α).continuousAt.tendsto.comp
    (tendsto_dirichlet1D_discreteEig k)

/-- Unbounded growth $\lambda_{h,m}(m) \to +\infty$ of the largest discrete eigenvalue. -/
theorem tendsto_dirichlet1D_maxEig_atTop :
    Tendsto (fun m : ℕ ↦ dirichlet1DDiscreteEig m m) atTop atTop := by
  have hlow : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (2 * Real.pi)) atTop atTop := by
    simpa [div_eq_mul_inv] using ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
      (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hsin_ge : 1 / 2 ≤ Real.sin ((m : ℝ) * Real.pi / (2 * ((m : ℝ) + 1))) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      ((div_le_div_iff₀ (by positivity) two_pos).mpr (by nlinarith [Real.pi_pos]))
      ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [Real.pi_pos]))
  rw [dirichlet1DDiscreteEig_apply, dirichlet1DGridSpacing_apply,
    show 2 / (2 * Real.pi / ((m : ℝ) + 1)) = ((m : ℝ) + 1) / Real.pi by
      field_simp [Real.pi_ne_zero, (by positivity : (m : ℝ) + 1 ≠ 0)],
    show ((m : ℝ) + 1) / (2 * Real.pi) = ((m : ℝ) + 1) / Real.pi * (1 / 2) by ring]
  exact mul_le_mul_of_nonneg_left hsin_ge (by positivity)

/-- Quadratic $O(h^{-2})$ scaling $h(m)^2 \lambda_{h,m}(m)^2 \to 4$ as $m \to \infty$. -/
theorem tendsto_dirichlet1D_maxEig_sq_mul_h_sq :
    Tendsto (fun m : ℕ ↦ dirichlet1DGridSpacing m ^ 2 * dirichlet1DDiscreteEig m m ^ 2)
      atTop (𝓝 4) := by
  simp_rw [show ∀ m : ℕ, dirichlet1DGridSpacing m ^ 2 * dirichlet1DDiscreteEig m m ^ 2 =
      4 * Real.sin ((m : ℝ) * Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 from fun m ↦ by
    rw [dirichlet1DDiscreteEig_apply, dirichlet1DGridSpacing_apply]
    field_simp [Real.pi_ne_zero, (by positivity : (m : ℝ) + 1 ≠ 0)]; ring]
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    rw [sub_zero] at hsub
    exact hsub.congr fun m ↦ by field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  have harg : Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.pi / (2 * ((m : ℝ) + 1)))
      atTop (𝓝 (Real.pi / 2)) := by
    have hmul := hratio.mul_const (Real.pi / 2); rw [one_mul] at hmul
    exact hmul.congr fun m ↦ by field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  have hsin := Real.continuous_sin.continuousAt.tendsto.comp harg
  rw [Real.sin_pi_div_two] at hsin; simpa using (hsin.pow 2).const_mul (4 : ℝ)

/-- High-frequency WaveHoltz damping: $\beta(\lambda_{h,m}(m)) \to 0$ as $m \to \infty$. -/
theorem tendsto_cosineFilter_dirichlet1D_maxEig (ω : ℝ) {Tbar : ℝ} (hTbar : Tbar ≠ 0) (α : ℝ) :
    Tendsto (fun m : ℕ ↦ Real.cosineFilter ω Tbar α (dirichlet1DDiscreteEig m m))
      atTop (𝓝 0) :=
  (tendsto_cosineFilter_atTop ω hTbar α).comp tendsto_dirichlet1D_maxEig_atTop

end Dirichlet1D

/-! ### Intended-domain non-vacuity witness: deflated 1D Dirichlet Laplacian -/

section DeflationWitness

private lemma abs_cosineFilter_half_lt_half_of_gt_add_pi {ω : ℝ} {Np : ℕ} (hω : 0 < ω)
    (hNp : 1 ≤ Np) {lam : ℝ}
    (hgt : ω * waveHoltzFinalTime ω Np + Real.pi < lam * waveHoltzFinalTime ω Np) :
    |Real.cosineFilter ω (waveHoltzFinalTime ω Np) (1 / 2) lam| < 1 / 2 := by
  set Tbar := waveHoltzFinalTime ω Np; set a := ω * Tbar; set x := lam * Tbar
  have hNp_real : (1 : ℝ) ≤ Np := Nat.one_le_cast.mpr hNp
  have ha_ge : 2 * Real.pi ≤ a := by
    rw [show a = 2 * Real.pi * Np from mul_waveHoltzFinalTime hω.ne' Np]; nlinarith [Real.pi_pos]
  have hxa : 0 < x - a := by linarith [Real.pi_pos]
  have hx : 0 < x := by linarith [Real.pi_pos]
  have hxpa : 0 < x + a := by linarith [Real.pi_pos]
  have hsq : 0 < x ^ 2 - a ^ 2 := by nlinarith
  have hlam : 0 < lam := (mul_pos_iff_of_pos_right (waveHoltzFinalTime_pos hω hNp)).mp hx
  rw [cosineFilter_half_eq_sin_mul hω hNp hlam.ne'
    (fun h ↦ by linarith [show x = a by simp only [x, a, h], Real.pi_pos]) (by linarith)]
  have hfp : 0 < (3 * x ^ 2 + a ^ 2) / (2 * x * (x ^ 2 - a ^ 2)) :=
    div_pos (by positivity) (mul_pos (by positivity) hsq)
  have hg : (3 * x ^ 2 + a ^ 2) / (2 * x * (x ^ 2 - a ^ 2)) < 1 / 2 := by
    rw [show (3 * x ^ 2 + a ^ 2) / (2 * x * (x ^ 2 - a ^ 2)) =
        1 / (x - a) + 1 / (x + a) - 1 / (2 * x) by
      field_simp [hx.ne', hxa.ne', hxpa.ne', hsq.ne']; ring]
    have h1 := one_div_le_one_div_of_le Real.pi_pos (by linarith : Real.pi ≤ x - a)
    have h2 := one_div_le_one_div_of_le (by positivity) (by linarith : 5 * Real.pi ≤ x + a)
    have hsum : 1 / Real.pi + 1 / (5 * Real.pi) < 1 / 2 := by
      rw [show 1 / Real.pi + 1 / (5 * Real.pi) = 6 / (5 * Real.pi) by
        field_simp [Real.pi_ne_zero]; ring, div_lt_div_iff₀ (by positivity) two_pos]
      linarith [Real.pi_gt_three]
    linarith [show (0 : ℝ) < 1 / (2 * x) by positivity]
  rw [mul_div_assoc, abs_mul, abs_of_pos hfp]
  exact lt_of_le_of_lt (mul_le_of_le_one_left hfp.le (Real.abs_sin_le_one x)) hg

/-- Non-vacuity witness instantiating deflated WaveHoltz convergence on infinite-dimensional
$\ell^2(\mathbb{N}, \mathbb{R})$ with $\lambda_m = (m + 1)/2$, $\omega = 5/4$, $N_p = 1$, and
deflation set $D = \{1, 2\}$, establishing strict rate improvement $0 < \mu_D \le 1/2 < \mu < 1$
and convergence of both deflated and inflated iterates. -/
theorem waveHoltz_deflation_dirichlet1D_witness (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
    let lam : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) / 2
    let D : Finset ℕ := {1, 2}
    let Tbar := waveHoltzFinalTime (5 / 4) 1
    let f : lp (fun _ : ℕ ↦ ℝ) 2 :=
      (((5 / 4 : ℝ) ^ 2 - lam 1 ^ 2) * u 1) • b 1 +
        (((5 / 4 : ℝ) ^ 2 - lam 2 ^ 2) * u 2) • b 2
    let μD := ⨆ m : {m : ℕ // m ∉ (D : Set ℕ)}, |Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam m.1)|
    let μ := ⨆ m : ℕ, |Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam m)|
    (0 < μD ∧ μD ≤ 1 / 2 ∧ μD < μ ∧ μ < 1) ∧
      ‖deflatedWaveHoltzLinOp b (D : Set ℕ) (5 / 4) Tbar (1 / 2) lam‖ = μD ∧
      (∀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2,
        Tendsto (deflatedWaveHoltzIter b (D : Set ℕ) (5 / 4) Tbar (1 / 2) lam u v₀)
          atTop (𝓝 (deflateProj b (D : Set ℕ) u))) ∧
      (∀ v₀ : lp (fun _ : ℕ ↦ ℝ) 2,
        Tendsto (fun k ↦ inflateSol b D (5 / 4) lam f
          (deflatedWaveHoltzIter b (D : Set ℕ) (5 / 4) Tbar (1 / 2) lam u v₀ k))
          atTop (𝓝 u)) := by
  intro b lam D Tbar f μD μ
  have hω : (0 : ℝ) < 5 / 4 := by norm_num
  have hlam_ne : ∀ m : ℕ, lam m ≠ 5 / 4 := fun m hm ↦ by
    have : 2 * (m + 1) = 5 := by
      exact_mod_cast (show (2 : ℝ) * ((m + 1 : ℕ) : ℝ) = 5 by simp only [lam] at hm; linarith)
    omega
  have hlam_tendsto : Tendsto lam atTop atTop := by
    simpa [lam, div_eq_mul_inv] using ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1)).atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have h0D : (0 : ℕ) ∉ (D : Set ℕ) := by simp [D]
  obtain ⟨⟨m₀, hm₀D, hm₀_eq⟩, _, _, hnorm, _, _, htend⟩ := waveHoltz_deflation_convergence_rate
    b hω le_rfl (fun _ ↦ by positivity) hlam_ne hlam_tendsto ⟨0, h0D⟩ u
  have hμ_lt : μ < 1 := (waveHoltz_fpi_convergence_rate b hω le_rfl (fun _ ↦ by positivity)
    hlam_ne hlam_tendsto u).2.1.2
  have hTbar : Tbar = 8 * Real.pi / 5 := by simp [Tbar]; ring
  have hβ0_neg : Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam 0) < 0 := by
    have hβ0 := cosineFilter_half_eq_sin_mul hω le_rfl (lam := lam 0)
      (by norm_num [lam]) (by norm_num [lam]) (by norm_num [lam])
    rw [show lam 0 * Tbar = 4 * Real.pi / 5 by simp [lam, hTbar]; ring,
      show (5 / 4 : ℝ) * Tbar = 2 * Real.pi by rw [hTbar]; ring] at hβ0
    rw [hβ0]; exact div_neg_of_pos_of_neg
      (mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
        (by positivity))
      (mul_neg_of_pos_of_neg (by positivity) (by nlinarith [Real.pi_pos]))
  have hμD_pos : 0 < μD := by
    dsimp only [μD]
    exact lt_of_lt_of_le (abs_pos.mpr hβ0_neg.ne) (le_ciSup
      (f := fun m : {m : ℕ // m ∉ (D : Set ℕ)} ↦
        |Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam m.1)|)
      ⟨2 + |(1 / 2 : ℝ)|, forall_mem_range.mpr fun _ ↦ Real.abs_cosineFilter_le ..⟩ ⟨0, h0D⟩)
  have hμD_le_half : μD ≤ 1 / 2 := by
    change (⨆ m : {m : ℕ // m ∉ (D : Set ℕ)},
      |Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam m.1)|) ≤ 1 / 2
    rw [hm₀_eq]
    rcases eq_or_ne m₀ 0 with rfl | hm₀0
    · have hge := (cosineFilter_half_mem_Icc hω le_rfl (lam := lam 0) (by positivity)).1
      rw [abs_of_neg hβ0_neg]; linarith
    · have hm₀_ge3 : 3 ≤ m₀ := by
        have : m₀ ≠ 1 := fun h ↦ hm₀D (by simp [D, h])
        have : m₀ ≠ 2 := fun h ↦ hm₀D (by simp [D, h]); omega
      have : (4 : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm₀_ge3
      exact (abs_cosineFilter_half_lt_half_of_gt_add_pi hω le_rfl (by
        rw [show (5 / 4 : ℝ) * Tbar = 2 * Real.pi by rw [hTbar]; ring,
          show lam m₀ * Tbar = ((m₀ + 1 : ℕ) : ℝ) * (4 * Real.pi / 5) by
            simp [lam, hTbar]; ring]; nlinarith [Real.pi_pos])).le
  have hhalf_lt_μ : 1 / 2 < μ := by
    have hle : |Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam 1)| ≤ μ :=
      le_ciSup (f := fun m : ℕ ↦ |Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam m)|)
        ⟨2 + |(1 / 2 : ℝ)|, forall_mem_range.mpr fun _ ↦ Real.abs_cosineFilter_le ..⟩ 1
    have hβ1 := cosineFilter_half_eq_sin_mul hω le_rfl (lam := lam 1)
      (by norm_num [lam]) (by norm_num [lam]) (by norm_num [lam])
    rw [show lam 1 * Tbar = 8 * Real.pi / 5 by simp [lam, hTbar],
      show (5 / 4 : ℝ) * Tbar = 2 * Real.pi by rw [hTbar]; ring] at hβ1
    have hsin_ge : 4 / 5 < Real.sin (2 * Real.pi / 5) := by
      have h1 : Real.sqrt 3 / 2 ≤ Real.sin (2 * Real.pi / 5) := by
        rw [← Real.sin_pi_div_three]; exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hsqrt : (8 / 5 : ℝ) < Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 5)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hβ1_gt : 1 / 2 < Real.cosineFilter (5 / 4) Tbar (1 / 2) (lam 1) := by
      rw [hβ1, show Real.sin (8 * Real.pi / 5) = -Real.sin (2 * Real.pi / 5) by
        rw [show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.sin_two_pi_sub],
        show (-Real.sin (2 * Real.pi / 5)) * (3 * (8 * Real.pi / 5) ^ 2 + (2 * Real.pi) ^ 2) /
          (2 * (8 * Real.pi / 5) * ((8 * Real.pi / 5) ^ 2 - (2 * Real.pi) ^ 2)) =
          Real.sin (2 * Real.pi / 5) * (365 / (144 * Real.pi)) by
        field_simp [Real.pi_ne_zero]; ring]
      have : 365 / (144 * (4 : ℝ)) < 365 / (144 * Real.pi) :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith [Real.pi_lt_four])
      nlinarith
    exact lt_of_lt_of_le (lt_of_lt_of_le hβ1_gt (le_abs_self _)) hle
  have hu : ∀ m ∈ D, b.repr u m = ⟪b m, f⟫_ℝ / ((5 / 4 : ℝ) ^ 2 - lam m ^ 2) := fun m hm ↦ by
    have hself : ∀ j : ℕ, ⟪b j, b j⟫_ℝ = 1 := fun j ↦ by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    rw [show b.repr u m = u m by simp [b]]
    simp only [f, inner_add_right, inner_smul_right]
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [hself 1, b.orthonormal.2 (by decide : (1 : ℕ) ≠ 2)]; simp only [mul_one, mul_zero,
        add_zero]
      exact (mul_div_cancel_left₀ (u 1) (by norm_num [lam] : (5 / 4 : ℝ) ^ 2 - lam 1 ^ 2 ≠ 0)
        ).symm
    · rw [b.orthonormal.2 (by decide : (2 : ℕ) ≠ 1), hself 2]; simp only [mul_one, mul_zero,
        zero_add]
      exact (mul_div_cancel_left₀ (u 2) (by norm_num [lam] : (5 / 4 : ℝ) ^ 2 - lam 2 ^ 2 ≠ 0)
        ).symm
  exact ⟨⟨hμD_pos, hμD_le_half, lt_of_le_of_lt hμD_le_half hhalf_lt_μ, hμ_lt⟩, hnorm, htend,
    tendsto_inflateSol_deflatedWaveHoltzIter b D hω le_rfl (fun _ ↦ by positivity) hlam_ne
      hlam_tendsto f u hu⟩

end DeflationWitness

end Papers.arxiv_2504_03074
