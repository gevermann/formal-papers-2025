module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Beals, Jacek Szmigielski, "A
   generalization of the beam problem: Connection to multi-component Camassa-Holm dynamics",
   arXiv:2509.14639 (v1), https://arxiv.org/abs/2509.14639. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2509_14639.GreenPotentials

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Order.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# Finite Beam Peakon Dynamics, Matrix Realization, Invariants, and Spectral Curve

This module formalizes Subsections 5.1 and 5.2 (*Finite beam*) of Beals and Szmigielski
(`arXiv:2509.14639v1`):

1. **General `N`-peakon ODEs in `Cl_1(W)` (`sec:Peakon equations`)**:
   - Orthogonal projection `projV` onto `V = (e₁)⊥` and the exact Clifford commutator identity
     `[e₁ v(x_j), M_j] / 2` reducing the peakon equations `\eqref{eq:dotxj}`–`\eqref{eq:dotMj}` to
     `\eqref{eq:dotxjbis}`–`\eqref{eq:dotMjbis}`.
   - Conservation of total `e₁`-mass `∑ j, (M_j, e₁)` and preservation of invertibility of `M_j(t)`
     in `Cl(W)` along the general `N`-peakon flow.
   - `proposition_5_1_cliffordPeakons` (`prop:Clifford Peakons`): equivalence between the vector
     Clifford peakon ODEs and the component system in coordinates `m_{jμ} = (M_j, e_μ)`.
2. **Two-peakon sector `N = 2, d = 2` and `Cl(ℝ^{1,1}) ≃ M_2(ℝ)`**:
   - `minkowskiCliffordEquivMatrix`: explicit `ℝ`-algebra isomorphism between the Minkowski
     Clifford algebra and `2 × 2` real matrices sending `e₁ ↦ σ₁`, `e₂ ↦ !![0, -1; 1, 0]`, and
     `e₁ e₂ ↦ σ₃`.
   - `proposition_5_2_twoPeakons` (`prop:twopeakons`): reduction of `prop:Clifford Peakons` to
     the six-equation two-peakon system `\eqref{eq:x1}`–`\eqref{eq:n2}`.
   - Spectral matrix `twoPeakonA`, spectral Lax matrix `twoPeakonS = A e₁`, conserved quantities
     `twoPeakonI1`, `twoPeakonI2`, `twoPeakonI3`, and the genus-1 affine spectral curve
     `det(z I - S(λ)) = (z - λ I₁ / 4)^2 - P_4(λ)`.
   - Global positivity and global non-collision (`twoPeakon_global_noncollision_and_invariants`).

## Main declarations

* `projV`, `clifford_comm_basis_zero_mul`, `half_clifford_comm_projV`
* `peakonVelRHS`, `peakonMassRHS`, `clifford_peakon_ode_eq`, `peakon_total_mass_e1_conserved`
* `isUnit_clifford_ι_iff`, `peakon_norm_sq_deriv`, `continuous_peakonUxAvg_of_strictMono`,
  `continuous_peakonVAvg_of_strictMono`, `peakon_mass_invertible_preserved`
* `IsCliffordPeakonComponentODE`, `proposition_5_1_cliffordPeakons`
* `minkowskiCliffordEquivMatrix`, `peakonVec`, `IsTwoPeakonSolution`,
  `proposition_5_2_twoPeakons`
* `twoPeakonA`, `twoPeakonS`, `twoPeakonI1`, `twoPeakonI2`, `twoPeakonI3`, `twoPeakonP4`,
  `twoPeakonS_trace`, `twoPeakonA_det`, `twoPeakon_spectral_curve`
* `twoPeakon_I1_conserved`, `twoPeakon_mass_pos_and_bounded`,
  `twoPeakon_global_noncollision_and_invariants`

## Source correspondence

* Section 5.1 (`\eqref{eq:dotxj}`–`\eqref{eq:dotMjbis}`, `prop:Clifford Peakons`):
  `clifford_peakon_ode_eq`, `peakon_total_mass_e1_conserved`, `proposition_5_1_cliffordPeakons`.
* Section 5.2 (`prop:twopeakons`, `\eqref{eq:x1}`–`\eqref{eq:n2}`, spectral curve, non-collision):
  `minkowskiCliffordEquivMatrix`, `proposition_5_2_twoPeakons`, `twoPeakonS_trace`,
  `twoPeakonA_det`, `twoPeakon_spectral_curve`, `twoPeakon_global_noncollision_and_invariants`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_14639

open Filter Set Topology
open scoped Matrix

@[expose] public section

/-! ### Real Sign Helpers -/

private lemma real_sign_sub_antisymm (a b : ℝ) :
    Real.sign (a - b) = -Real.sign (b - a) := by
  rw [← neg_sub b a, Real.sign_neg]

private lemma real_sign_neg_of_lt {a b : ℝ} (h : a < b) : Real.sign (a - b) = -1 :=
  Real.sign_of_neg (sub_neg.mpr h)

private lemma real_sign_pos_of_lt {a b : ℝ} (h : a < b) : Real.sign (b - a) = 1 :=
  Real.sign_of_pos (sub_pos.mpr h)

/-! ### Orthogonal Splitting and Clifford Commutator Identity (Section 5.1) -/

section CliffordPeakons

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}

lemma projOrthCompl_zero_apply [NeZero d] (F : CliffordOrthonormalFrame B d) (w : W) :
    projOrthCompl F 0 w = w - (F.sign 0 * B w (F.basis 0)) • F.basis 0 := by
  rw [projOrthCompl_def, F.repr_eq_sign_mul_bilin w 0]

@[simp]
theorem bilin_basis_zero_projOrthCompl [NeZero d] (F : CliffordOrthonormalFrame B d) (w : W) :
    B (F.basis 0) (projOrthCompl F 0 w) = 0 := by
  rw [F.isSymm.eq, bilin_projOrthCompl_self]

theorem eq_smul_basis_zero_add_projOrthCompl [NeZero d] (F : CliffordOrthonormalFrame B d)
    (w : W) :
    w = (F.basis.repr w 0) • F.basis 0 + projOrthCompl F 0 w := by
  rw [projOrthCompl_def]
  abel

theorem bilin_projOrthCompl_left [NeZero d] (F : CliffordOrthonormalFrame B d) (u v : W) :
    B (projOrthCompl F 0 u) v = B u v - F.sign 0 * B u (F.basis 0) * B (F.basis 0) v := by
  rw [projOrthCompl_zero_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul]

/-- Fundamental Clifford commutator identity `[e₁ v, u] = 2 B(v, u) e₁ - 2 B(u, e₁) v`
for any `v` orthogonal to `e₁` with respect to a symmetric bilinear form `B`. -/
theorem clifford_comm_basis_zero_mul (hB : B.IsSymm) {e₁ v u : W} (_hv : B e₁ v = 0) :
    CliffordAlgebra.ι B.toQuadraticMap e₁ * CliffordAlgebra.ι B.toQuadraticMap v *
        CliffordAlgebra.ι B.toQuadraticMap u -
      CliffordAlgebra.ι B.toQuadraticMap u * CliffordAlgebra.ι B.toQuadraticMap e₁ *
        CliffordAlgebra.ι B.toQuadraticMap v =
      algebraMap ℝ (CliffordAlgebra B.toQuadraticMap) (2 * B v u) *
          CliffordAlgebra.ι B.toQuadraticMap e₁ -
        algebraMap ℝ (CliffordAlgebra B.toQuadraticMap) (2 * B u e₁) *
          CliffordAlgebra.ι B.toQuadraticMap v := by
  set ι := CliffordAlgebra.ι B.toQuadraticMap
  have hvu : ι v * ι u = algebraMap ℝ (CliffordAlgebra B.toQuadraticMap) (2 * B v u) - ι u * ι v :=
    eq_sub_of_add_eq (CliffordOrthonormalFrame.clifford_ι_mul_add hB v u)
  have hue : ι u * ι e₁ =
      algebraMap ℝ (CliffordAlgebra B.toQuadraticMap) (2 * B u e₁) - ι e₁ * ι u :=
    eq_sub_of_add_eq (CliffordOrthonormalFrame.clifford_ι_mul_add hB u e₁)
  have hcomm : ι e₁ * algebraMap ℝ (CliffordAlgebra B.toQuadraticMap) (2 * B v u) =
      algebraMap ℝ (CliffordAlgebra B.toQuadraticMap) (2 * B v u) * ι e₁ :=
    (Algebra.commutes (2 * B v u) (ι e₁)).symm
  calc ι e₁ * ι v * ι u - ι u * ι e₁ * ι v
      = ι e₁ * (ι v * ι u) - (ι u * ι e₁) * ι v := by noncomm_ring
    _ = ι e₁ * (algebraMap ℝ _ (2 * B v u) - ι u * ι v) -
          (algebraMap ℝ _ (2 * B u e₁) - ι e₁ * ι u) * ι v := by rw [hvu, hue]
    _ = (algebraMap ℝ _ (2 * B v u) * ι e₁ - ι e₁ * (ι u * ι v)) -
          (algebraMap ℝ _ (2 * B u e₁) * ι v - (ι e₁ * ι u) * ι v) := by
        rw [mul_sub, sub_mul, hcomm]
    _ = algebraMap ℝ _ (2 * B v u) * ι e₁ - algebraMap ℝ _ (2 * B u e₁) * ι v := by
        rw [mul_assoc (ι e₁) (ι u) (ι v)]
        abel

/-- Exact reduction `(1 / 2) [e₁ P_V M_k, M_j] = B(M_j, M_k) e₁ - B(M_j, e₁) M_k`. -/
theorem half_clifford_comm_projOrthCompl [NeZero d] (F : CliffordOrthonormalFrame B d)
    (M_k M_j : W) :
    (1 / 2 : ℝ) • (CliffordAlgebra.ι B.toQuadraticMap (F.basis 0) *
        CliffordAlgebra.ι B.toQuadraticMap (projOrthCompl F 0 M_k) *
        CliffordAlgebra.ι B.toQuadraticMap M_j -
      CliffordAlgebra.ι B.toQuadraticMap M_j *
        CliffordAlgebra.ι B.toQuadraticMap (F.basis 0) *
        CliffordAlgebra.ι B.toQuadraticMap (projOrthCompl F 0 M_k)) =
      CliffordAlgebra.ι B.toQuadraticMap (B M_j M_k • F.basis 0 - B M_j (F.basis 0) • M_k) := by
  set ι := CliffordAlgebra.ι B.toQuadraticMap
  rw [clifford_comm_basis_zero_mul F.isSymm (bilin_basis_zero_projOrthCompl F M_k)]
  simp only [← Algebra.smul_def, smul_sub, smul_smul, map_sub, map_smul]
  have h1 : (1 / 2 : ℝ) * (2 * B (projOrthCompl F 0 M_k) M_j) =
      B M_j M_k - F.sign 0 * B M_k (F.basis 0) * B (F.basis 0) M_j := by
    rw [bilin_projOrthCompl_left, F.isSymm.eq M_k M_j]
    ring
  have h2 : (1 / 2 : ℝ) * (2 * B M_j (F.basis 0)) = B M_j (F.basis 0) := by ring
  rw [h1, h2, projOrthCompl_zero_apply, map_sub, map_smul, sub_smul, smul_sub, smul_smul]
  have hcomm : F.sign 0 * B M_k (F.basis 0) * B (F.basis 0) M_j =
      B M_j (F.basis 0) * (F.sign 0 * B M_k (F.basis 0)) := by
    rw [F.isSymm.eq (F.basis 0) M_j]
    ring
  rw [hcomm]
  abel

/-! ### Discrete `N`-Peakon Potentials, ODE Equivalence, and `e₁`-Mass Conservation -/

/-- Scalar potential `u(x) = -(1/2) ∑_k (M_k, e₁) exp(-2|x - x_k|)` for `N` peakons. -/
noncomputable def peakonU (B : LinearMap.BilinForm ℝ W) (e₁ : W) {N : ℕ}
    (x : Fin N → ℝ) (M : Fin N → W) (y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ k : Fin N, B (M k) e₁ * Real.exp (-2 * |y - x k|)

/-- Arithmetic average `⟨u_x⟩(x_j) = ∑_k sgn(x_j - x_k) (M_k, e₁) exp(-2|x_j - x_k|)`. -/
noncomputable def peakonUxAvg (B : LinearMap.BilinForm ℝ W) (e₁ : W) {N : ℕ}
    (x : Fin N → ℝ) (M : Fin N → W) (j : Fin N) : ℝ :=
  ∑ k : Fin N, Real.sign (x j - x k) * B (M k) e₁ * Real.exp (-2 * |x j - x k|)

/-- Arithmetic average `⟨v⟩(x_j) = -∑_k sgn(x_j - x_k) P_V M_k` valued in `V ⊆ W`. -/
noncomputable def peakonVAvg [NeZero d] (F : CliffordOrthonormalFrame B d) {N : ℕ}
    (x : Fin N → ℝ) (M : Fin N → W) (j : Fin N) : W :=
  -∑ k : Fin N, Real.sign (x j - x k) • projOrthCompl F 0 (M k)

/-- Right-hand side of the `N`-peakon position ODE for `dx_j / dt`. -/
noncomputable def peakonVelRHS (B : LinearMap.BilinForm ℝ W) (e₁ : W) {N : ℕ}
    (x : Fin N → ℝ) (M : Fin N → W) (j : Fin N) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin N, B (M k) e₁ * Real.exp (-2 * |x j - x k|)

/-- Right-hand side of the `N`-peakon vector ODE for `dM_j / dt` in `W ≅ Cl_1(W)`. -/
noncomputable def peakonMassRHS (B : LinearMap.BilinForm ℝ W) (e₁ : W) {N : ℕ}
    (x : Fin N → ℝ) (M : Fin N → W) (j : Fin N) : W :=
  ∑ k : Fin N, Real.sign (x j - x k) •
    ((B (M k) e₁ * Real.exp (-2 * |x j - x k|)) • M j +
      B (M j) e₁ • M k - B (M j) (M k) • e₁)

theorem neg_peakonU_eq (B : LinearMap.BilinForm ℝ W) (e₁ : W) {N : ℕ}
    (x : Fin N → ℝ) (M : Fin N → W) (j : Fin N) :
    -peakonU B e₁ x M (x j) = peakonVelRHS B e₁ x M j := by
  simp [peakonU, peakonVelRHS]

/-- Equivalence between the Clifford commutator peakon equation and the explicit bilinear-form
peakon equation inside `CliffordAlgebra B.toQuadraticMap`. -/
theorem clifford_peakon_ode_eq [NeZero d] (F : CliffordOrthonormalFrame B d) {N : ℕ}
    (x : Fin N → ℝ) (M : Fin N → W) (j : Fin N) :
    peakonUxAvg B (F.basis 0) x M j • CliffordAlgebra.ι B.toQuadraticMap (M j) +
        (1 / 2 : ℝ) •
          (CliffordAlgebra.ι B.toQuadraticMap (F.basis 0) *
              CliffordAlgebra.ι B.toQuadraticMap (peakonVAvg F x M j) *
              CliffordAlgebra.ι B.toQuadraticMap (M j) -
            CliffordAlgebra.ι B.toQuadraticMap (M j) *
              CliffordAlgebra.ι B.toQuadraticMap (F.basis 0) *
              CliffordAlgebra.ι B.toQuadraticMap (peakonVAvg F x M j)) =
      CliffordAlgebra.ι B.toQuadraticMap (peakonMassRHS B (F.basis 0) x M j) := by
  set ι := CliffordAlgebra.ι B.toQuadraticMap
  set e₁ := F.basis 0
  have hv_expand :
      (1 / 2 : ℝ) • (ι e₁ * ι (peakonVAvg F x M j) * ι (M j) -
        ι (M j) * ι e₁ * ι (peakonVAvg F x M j)) =
      ∑ k : Fin N, Real.sign (x j - x k) •
        (B (M j) e₁ • ι (M k) - B (M j) (M k) • ι e₁) := by
    simp only [peakonVAvg, map_neg, map_sum, map_smul, mul_neg, neg_mul, sub_neg_eq_add]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm]
    have hneg_sum :
        -(∑ k : Fin N, Real.sign (x j - x k) • (ι e₁ * ι (projOrthCompl F 0 (M k)) * ι (M j))) =
        ∑ k : Fin N, Real.sign (x j - x k) •
          (-(ι e₁ * ι (projOrthCompl F 0 (M k)) * ι (M j))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ (smul_neg _ _).symm
    rw [hneg_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := half_clifford_comm_projOrthCompl F (M k) (M j)
    rw [map_sub, map_smul, map_smul] at hk
    rw [← smul_add]
    calc (1 / 2 : ℝ) • Real.sign (x j - x k) •
          (-(ι e₁ * ι (projOrthCompl F 0 (M k)) * ι (M j)) +
            ι (M j) * ι e₁ * ι (projOrthCompl F 0 (M k)))
        = Real.sign (x j - x k) • (-((1 / 2 : ℝ) •
            (ι e₁ * ι (projOrthCompl F 0 (M k)) * ι (M j) -
              ι (M j) * ι e₁ * ι (projOrthCompl F 0 (M k))))) := by
          rw [smul_comm, ← smul_neg]
          congr 2; abel
      _ = Real.sign (x j - x k) • (B (M j) e₁ • ι (M k) - B (M j) (M k) • ι e₁) := by
          rw [hk, neg_sub]
  rw [hv_expand, peakonUxAvg, Finset.sum_smul, ← Finset.sum_add_distrib]
  simp only [peakonMassRHS, map_sum, map_smul, map_add, map_sub]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc (Real.sign (x j - x k)),
    ← smul_smul (Real.sign (x j - x k)) (B (M k) e₁ * Real.exp (-2 * |x j - x k|)),
    ← smul_add, add_sub_assoc]

end CliffordPeakons

section CliffordPeakonsNormed

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}

/-- Conservation of total `e₁`-mass `∑ j, (M_j, e₁)` along any solution of the Clifford
`N`-peakon equation. -/
theorem peakon_total_mass_e1_conserved [NeZero d] (F : CliffordOrthonormalFrame B d) {N : ℕ}
    {x : ℝ → Fin N → ℝ} {M : ℝ → Fin N → W}
    (hM : ∀ t : ℝ, ∀ j : Fin N,
      HasDerivAt (fun τ ↦ M τ j) (peakonMassRHS B (F.basis 0) (x t) (M t) j) t) :
    ∀ t : ℝ, (∑ j : Fin N, B (M t j) (F.basis 0)) = ∑ j : Fin N, B (M 0 j) (F.basis 0) := by
  have : FiniteDimensional ℝ W := Module.Finite.of_basis F.basis
  set e₁ := F.basis 0
  set L : W →L[ℝ] ℝ := (B.flip e₁).toContinuousLinearMap
  have hderiv_sum : ∀ t : ℝ, HasDerivAt (fun τ ↦ ∑ j : Fin N, B (M τ j) e₁) 0 t := by
    intro t
    have hterm : ∀ j : Fin N,
        HasDerivAt (fun τ ↦ B (M τ j) e₁) (B (peakonMassRHS B e₁ (x t) (M t) j) e₁) t :=
      fun j ↦ L.hasFDerivAt.comp_hasDerivAt t (hM t j)
    have hsum : HasDerivAt (fun τ ↦ ∑ j : Fin N, B (M τ j) e₁)
        (∑ j : Fin N, B (peakonMassRHS B e₁ (x t) (M t) j) e₁) t :=
      HasDerivAt.fun_sum fun j _ ↦ hterm j
    refine hsum.congr_deriv ?_
    set T : Fin N → Fin N → ℝ := fun j k ↦
      (B (M t k) e₁ * Real.exp (-2 * |x t j - x t k|)) * B (M t j) e₁ +
        B (M t j) e₁ * B (M t k) e₁ - B (M t j) (M t k) * B e₁ e₁
    have hT_symm : ∀ j k, T j k = T k j := fun j k ↦ by
      simp only [T, abs_sub_comm (x t j) (x t k), F.isSymm.eq (M t j) (M t k)]
      ring
    have hexpand : (∑ j : Fin N, B (peakonMassRHS B e₁ (x t) (M t) j) e₁) =
        ∑ j : Fin N, ∑ k : Fin N, Real.sign (x t j - x t k) * T j k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [peakonMassRHS, map_sum, map_smul, map_add, map_sub,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        smul_eq_mul, T]
    rw [hexpand]
    set S : ℝ := ∑ j : Fin N, ∑ k : Fin N, Real.sign (x t j - x t k) * T j k
    have hS_neg : S = -S := by
      calc S = ∑ k : Fin N, ∑ j : Fin N, Real.sign (x t j - x t k) * T j k := Finset.sum_comm
        _ = ∑ k : Fin N, ∑ j : Fin N, -(Real.sign (x t k - x t j) * T k j) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_sign_sub_antisymm (x t j) (x t k), hT_symm j k]
          ring
        _ = -S := by simp only [Finset.sum_neg_distrib, S]
    linarith
  intro t
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hderiv_sum τ).differentiableAt)
    (fun τ ↦ (hderiv_sum τ).deriv) t 0

/-- Component form of the Clifford `N`-peakon ODEs for coordinates
`m t j μ = B (M t j) (F.basis μ)`. -/
def IsCliffordPeakonComponentODE [NeZero d] (F : CliffordOrthonormalFrame B d) {N : ℕ}
    (x : ℝ → Fin N → ℝ) (m : ℝ → Fin N → Fin d → ℝ) : Prop :=
  ∀ t : ℝ,
    (∀ j : Fin N, HasDerivAt (fun τ ↦ x τ j)
      ((1 / 2 : ℝ) * ∑ k : Fin N, m t k 0 * Real.exp (-2 * |x t j - x t k|)) t) ∧
    (∀ j : Fin N, HasDerivAt (fun τ ↦ m τ j 0)
      (m t j 0 * (∑ k : Fin N, Real.sign (x t j - x t k) * m t k 0 *
        Real.exp (-2 * |x t j - x t k|)) -
        F.sign 0 * ∑ k : Fin N, Real.sign (x t j - x t k) *
          ∑ μ : Fin d, if μ = 0 then 0 else F.sign μ * m t j μ * m t k μ) t) ∧
    (∀ j : Fin N, ∀ μ : Fin d, μ ≠ 0 → HasDerivAt (fun τ ↦ m τ j μ)
      (m t j μ * (∑ k : Fin N, Real.sign (x t j - x t k) * m t k 0 *
        Real.exp (-2 * |x t j - x t k|)) +
        m t j 0 * (∑ k : Fin N, Real.sign (x t j - x t k) * m t k μ)) t)

private lemma bilin_peakonMassRHS_zero [NeZero d] (F : CliffordOrthonormalFrame B d) {N : ℕ}
    (x : Fin N → ℝ) (M : Fin N → W) (j : Fin N) :
    let m : Fin N → Fin d → ℝ := fun k μ ↦ B (M k) (F.basis μ)
    B (peakonMassRHS B (F.basis 0) x M j) (F.basis 0) =
      m j 0 * (∑ k : Fin N, Real.sign (x j - x k) * m k 0 * Real.exp (-2 * |x j - x k|)) -
        F.sign 0 * ∑ k : Fin N, Real.sign (x j - x k) *
          ∑ μ : Fin d, if μ = 0 then 0 else F.sign μ * m j μ * m k μ := by
  intro m
  simp only [peakonMassRHS, map_sum, map_smul, map_add, map_sub,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    smul_eq_mul]
  have hBjk : ∀ k : Fin N, B (M j) (M k) =
      F.sign 0 * m j 0 * m k 0 +
        ∑ μ : Fin d, if μ = 0 then 0 else F.sign μ * m j μ * m k μ := by
    intro k
    rw [F.bilin_eq_sum (M j) (M k)]
    simp only [F.repr_eq_sign_mul_bilin]
    have hterm : ∀ μ : Fin d,
        F.sign μ * ((F.sign μ * B (M j) (F.basis μ)) * (F.sign μ * B (M k) (F.basis μ))) =
          F.sign μ * m j μ * m k μ := fun μ ↦ by
      calc F.sign μ * ((F.sign μ * B (M j) (F.basis μ)) * (F.sign μ * B (M k) (F.basis μ)))
          = (F.sign μ * F.sign μ) * F.sign μ * m j μ * m k μ := by ring
        _ = F.sign μ * m j μ * m k μ := by rw [F.sign_sq μ]; ring
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
    simp only [↓reduceIte, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun μ hμ ↦ ite_eq_right (Finset.ne_of_mem_erase hμ)
  rw [F.bilin_basis 0 0, ite_eq_left rfl]
  simp_rw [hBjk]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc Real.sign (x j - x k) * (B (M k) (F.basis 0) * Real.exp (-2 * |x j - x k|) *
          B (M j) (F.basis 0) + B (M j) (F.basis 0) * B (M k) (F.basis 0) -
          (F.sign 0 * m j 0 * m k 0 +
            ∑ μ : Fin d, if μ = 0 then 0 else F.sign μ * m j μ * m k μ) * F.sign 0)
      = m j 0 * (Real.sign (x j - x k) * m k 0 * Real.exp (-2 * |x j - x k|)) +
          Real.sign (x j - x k) * (m j 0 * m k 0 -
            (F.sign 0 * F.sign 0) * m j 0 * m k 0) -
          F.sign 0 * (Real.sign (x j - x k) *
            ∑ μ : Fin d, if μ = 0 then 0 else F.sign μ * m j μ * m k μ) := by
        change Real.sign (x j - x k) * (m k 0 * Real.exp (-2 * |x j - x k|) * m j 0 +
            m j 0 * m k 0 - (F.sign 0 * m j 0 * m k 0 +
              ∑ μ : Fin d, if μ = 0 then 0 else F.sign μ * m j μ * m k μ) * F.sign 0) = _
        ring
    _ = m j 0 * (Real.sign (x j - x k) * m k 0 * Real.exp (-2 * |x j - x k|)) -
          F.sign 0 * (Real.sign (x j - x k) *
            ∑ μ : Fin d, if μ = 0 then 0 else F.sign μ * m j μ * m k μ) := by
        rw [F.sign_sq 0]; ring

private lemma bilin_peakonMassRHS_succ [NeZero d] (F : CliffordOrthonormalFrame B d) {N : ℕ}
    (x : Fin N → ℝ) (M : Fin N → W) (j : Fin N) {μ : Fin d} (hμ : μ ≠ 0) :
    let m : Fin N → Fin d → ℝ := fun k ν ↦ B (M k) (F.basis ν)
    B (peakonMassRHS B (F.basis 0) x M j) (F.basis μ) =
      m j μ * (∑ k : Fin N, Real.sign (x j - x k) * m k 0 * Real.exp (-2 * |x j - x k|)) +
        m j 0 * (∑ k : Fin N, Real.sign (x j - x k) * m k μ) := by
  intro m
  simp only [peakonMassRHS, map_sum, map_smul, map_add, map_sub,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    smul_eq_mul, F.bilin_basis 0 μ, ite_eq_right hμ.symm, mul_zero, sub_zero,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Equivalence between the Clifford vector peakon ODEs and the component system in coordinates
`m_{jμ} = (M_j, e_μ)`. -/
theorem proposition_5_1_cliffordPeakons [NeZero d] (F : CliffordOrthonormalFrame B d) {N : ℕ}
    (x : ℝ → Fin N → ℝ) (M : ℝ → Fin N → W) :
    (∀ t : ℝ, ∀ j : Fin N,
      HasDerivAt (fun τ ↦ x τ j) (peakonVelRHS B (F.basis 0) (x t) (M t) j) t ∧
      HasDerivAt (fun τ ↦ M τ j) (peakonMassRHS B (F.basis 0) (x t) (M t) j) t) ↔
      IsCliffordPeakonComponentODE F x (fun t j μ ↦ B (M t j) (F.basis μ)) := by
  have : FiniteDimensional ℝ W := Module.Finite.of_basis F.basis
  set m : ℝ → Fin N → Fin d → ℝ := fun t j μ ↦ B (M t j) (F.basis μ)
  constructor
  · intro h t
    refine ⟨fun j ↦ (h t j).1, fun j ↦ ?_, fun j μ hμ ↦ ?_⟩
    · set L₀ : W →L[ℝ] ℝ := (B.flip (F.basis 0)).toContinuousLinearMap
      have hd := L₀.hasFDerivAt.comp_hasDerivAt t (h t j).2
      exact hd.congr_deriv (bilin_peakonMassRHS_zero F (x t) (M t) j)
    · set Lμ : W →L[ℝ] ℝ := (B.flip (F.basis μ)).toContinuousLinearMap
      have hd := Lμ.hasFDerivAt.comp_hasDerivAt t (h t j).2
      exact hd.congr_deriv (bilin_peakonMassRHS_succ F (x t) (M t) j hμ)
  · intro h t j
    refine ⟨(h t).1 j, ?_⟩
    have hexp : (fun τ ↦ M τ j) =
        fun τ ↦ ∑ μ : Fin d, (F.sign μ * m τ j μ) • F.basis μ := by
      ext τ
      exact F.eq_sum_bilin_smul (M τ j)
    rw [hexp]
    have hcoord : ∀ μ : Fin d,
        HasDerivAt (fun τ ↦ F.sign μ * m τ j μ)
          (F.sign μ * B (peakonMassRHS B (F.basis 0) (x t) (M t) j) (F.basis μ)) t := by
      intro μ
      rcases eq_or_ne μ 0 with rfl | hμ
      · rw [bilin_peakonMassRHS_zero]
        exact ((h t).2.1 j).const_mul (F.sign 0)
      · rw [bilin_peakonMassRHS_succ F (x t) (M t) j hμ]
        exact ((h t).2.2 j μ hμ).const_mul (F.sign μ)
    have hsum : HasDerivAt (fun τ ↦ ∑ μ : Fin d, (F.sign μ * m τ j μ) • F.basis μ)
        (∑ μ : Fin d, (F.sign μ *
          B (peakonMassRHS B (F.basis 0) (x t) (M t) j) (F.basis μ)) • F.basis μ) t :=
      HasDerivAt.fun_sum fun μ _ ↦ (hcoord μ).smul_const (F.basis μ)
    exact hsum.congr_deriv (F.eq_sum_bilin_smul _).symm

end CliffordPeakonsNormed

/-! ### Concrete `2 × 2` Matrix Realization of `Cl(ℝ^{1,1})` and Two-Peakon ODEs (Section 5.2) -/

section TwoPeakonMatrix

private def minkowskiToMatrixLin : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun w := Matrix.of ![![0, w 0 - w 1], ![w 0 + w 1, 0]]
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] <;> ring
  map_smul' c u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] <;> ring

private lemma minkowskiToMatrixLin_sq (w : Fin 2 → ℝ) :
    minkowskiToMatrixLin w * minkowskiToMatrixLin w =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (minkowskiBilin.toQuadraticMap w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiToMatrixLin, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.algebraMap_matrix_apply, minkowskiBilin_apply] <;>
    ring

private noncomputable def matrixToMinkowskiCliffordAlgHom :
    Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] CliffordAlgebra minkowskiBilin.toQuadraticMap :=
  let e₁ := CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (minkowskiFrame.basis 0)
  let e₂ := CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (minkowskiFrame.basis 1)
  have he1_sq : e₁ * e₁ = 1 := by
    have h :=
      CliffordOrthonormalFrame.clifford_basis_mul_add minkowskiFrame minkowskiFrame.isSymm 0 0
    simp only [↓reduceIte, minkowskiFrame_sign, Matrix.cons_val_zero, mul_one] at h
    rw [← two_smul ℝ (e₁ * e₁), Algebra.algebraMap_eq_smul_one] at h
    exact smul_right_injective (CliffordAlgebra minkowskiBilin.toQuadraticMap) (by norm_num) h
  have he2_sq : e₂ * e₂ = -1 := by
    have h :=
      CliffordOrthonormalFrame.clifford_basis_mul_add minkowskiFrame minkowskiFrame.isSymm 1 1
    simp only [↓reduceIte, minkowskiFrame_sign, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_neg, mul_one] at h
    rw [← two_smul ℝ (e₂ * e₂), Algebra.algebraMap_eq_smul_one, neg_smul, ← smul_neg] at h
    exact smul_right_injective (CliffordAlgebra minkowskiBilin.toQuadraticMap) (by norm_num) h
  have he2_mul_e1 : e₂ * e₁ = -(e₁ * e₂) := by
    have h :=
      CliffordOrthonormalFrame.clifford_basis_mul_add minkowskiFrame minkowskiFrame.isSymm 0 1
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [ite_eq_right h01, map_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  { toFun := fun X ↦
      ((X 0 0 + X 1 1) / 2) • (1 : CliffordAlgebra minkowskiBilin.toQuadraticMap) +
        ((X 0 1 + X 1 0) / 2) • e₁ +
        ((X 1 0 - X 0 1) / 2) • e₂ +
        ((X 0 0 - X 1 1) / 2) • (e₁ * e₂)
    map_one' := by simp
    map_mul' := fun X Y ↦ by
      obtain ⟨h00, h01, h10, h11⟩ := Matrix.two_mul_expl X Y
      rw [h00, h01, h10, h11]
      have h112 : e₁ * (e₁ * e₂) = e₂ := by
        rw [← mul_assoc, he1_sq, one_mul]
      have h212 : e₂ * (e₁ * e₂) = e₁ := by
        calc e₂ * (e₁ * e₂) = (e₂ * e₁) * e₂ := (mul_assoc _ _ _).symm
          _ = -(e₁ * (e₂ * e₂)) := by rw [he2_mul_e1]; noncomm_ring
          _ = e₁ := by rw [he2_sq]; noncomm_ring
      have h121 : (e₁ * e₂) * e₁ = -e₂ := by
        calc (e₁ * e₂) * e₁ = e₁ * (e₂ * e₁) := mul_assoc _ _ _
          _ = -(e₁ * e₁ * e₂) := by rw [he2_mul_e1]; noncomm_ring
          _ = -e₂ := by rw [he1_sq, one_mul]
      have h122 : (e₁ * e₂) * e₂ = -e₁ := by
        rw [mul_assoc, he2_sq, mul_neg, mul_one]
      have h1212 : (e₁ * e₂) * (e₁ * e₂) = 1 := by
        calc (e₁ * e₂) * (e₁ * e₂) = e₁ * (e₂ * e₁) * e₂ := by noncomm_ring
          _ = -(e₁ * e₁) * (e₂ * e₂) := by rw [he2_mul_e1]; noncomm_ring
          _ = 1 := by rw [he1_sq, he2_sq]; noncomm_ring
      have hbasis_mul : ∀ (x0 x1 x2 x3 y0 y1 y2 y3 : ℝ),
          (x0 • (1 : CliffordAlgebra minkowskiBilin.toQuadraticMap) + x1 • e₁ + x2 • e₂ +
              x3 • (e₁ * e₂)) *
            (y0 • (1 : CliffordAlgebra minkowskiBilin.toQuadraticMap) + y1 • e₁ + y2 • e₂ +
              y3 • (e₁ * e₂)) =
          (x0 * y0 + x1 * y1 - x2 * y2 + x3 * y3) • 1 +
            (x0 * y1 + x1 * y0 + x2 * y3 - x3 * y2) • e₁ +
            (x0 * y2 + x1 * y3 + x2 * y0 - x3 * y1) • e₂ +
            (x0 * y3 + x1 * y2 - x2 * y1 + x3 * y0) • (e₁ * e₂) := by
        intro x0 x1 x2 x3 y0 y1 y2 y3
        simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
          he1_sq, he2_sq, he2_mul_e1, h112, h212, h121, h122, h1212,
          smul_neg, add_smul, sub_smul]
        module
      rw [hbasis_mul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
        (congr 1; ring)
    map_zero' := by simp
    map_add' := fun X Y ↦ by
      simp only [Matrix.add_apply]
      module
    commutes' := fun r ↦ by
      simp [Matrix.algebraMap_matrix_apply, Algebra.smul_def] }

private noncomputable def minkowskiToMatrixAlgHom :
    CliffordAlgebra minkowskiBilin.toQuadraticMap →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  CliffordAlgebra.lift minkowskiBilin.toQuadraticMap
    ⟨minkowskiToMatrixLin, minkowskiToMatrixLin_sq⟩

private lemma minkowskiToMatrixAlgHom_ι (w : Fin 2 → ℝ) :
    minkowskiToMatrixAlgHom (CliffordAlgebra.ι minkowskiBilin.toQuadraticMap w) =
      minkowskiToMatrixLin w :=
  CliffordAlgebra.lift_ι_apply minkowskiToMatrixLin minkowskiToMatrixLin_sq w

end TwoPeakonMatrix

end

public section

section TwoPeakonMatrixEquiv

/-- Explicit `ℝ`-algebra isomorphism `Cl(ℝ^{1,1}) ≃ₐ[ℝ] M_2(ℝ)` realizing `e₁ ↦ σ₁`,
`e₂ ↦ !![0, -1; 1, 0]`, and `e₁ e₂ ↦ σ₃`. -/
noncomputable def minkowskiCliffordEquivMatrix :
    CliffordAlgebra minkowskiBilin.toQuadraticMap ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  AlgEquiv.ofAlgHom
    minkowskiToMatrixAlgHom
    matrixToMinkowskiCliffordAlgHom
    (AlgHom.ext fun X ↦ by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matrixToMinkowskiCliffordAlgHom, minkowskiToMatrixAlgHom_ι,
          minkowskiToMatrixLin, minkowskiFrame_basis] <;>
        ring)
    (by
      apply CliffordAlgebra.hom_ext
      refine LinearMap.ext fun w ↦ ?_
      change matrixToMinkowskiCliffordAlgHom
          (minkowskiToMatrixAlgHom (CliffordAlgebra.ι minkowskiBilin.toQuadraticMap w)) =
        CliffordAlgebra.ι minkowskiBilin.toQuadraticMap w
      rw [minkowskiToMatrixAlgHom_ι]
      have hw : w = w 0 • minkowskiFrame.basis 0 + w 1 • minkowskiFrame.basis 1 := by
        ext i
        fin_cases i <;> simp [minkowskiFrame_basis]
      have h0 : matrixToMinkowskiCliffordAlgHom
          (minkowskiToMatrixLin (minkowskiFrame.basis 0)) =
          CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (minkowskiFrame.basis 0) := by
        simp [matrixToMinkowskiCliffordAlgHom, minkowskiToMatrixLin, minkowskiFrame_basis]
      have h1 : matrixToMinkowskiCliffordAlgHom
          (minkowskiToMatrixLin (minkowskiFrame.basis 1)) =
          CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (minkowskiFrame.basis 1) := by
        simp [matrixToMinkowskiCliffordAlgHom, minkowskiToMatrixLin, minkowskiFrame_basis]
      conv_lhs => rw [hw]
      conv_rhs => rw [hw]
      simp only [map_add, map_smul, h0, h1])

end TwoPeakonMatrixEquiv

end

@[expose] public section

section TwoPeakonMatrixSimp

theorem minkowskiCliffordEquivMatrix_e1 :
    minkowskiCliffordEquivMatrix
        (CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (minkowskiFrame.basis 0)) =
      Matrix.of ![![0, 1], ![1, 0]] := by
  change minkowskiToMatrixAlgHom
    (CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (minkowskiFrame.basis 0)) = _
  rw [minkowskiToMatrixAlgHom_ι]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiToMatrixLin, minkowskiFrame_basis]

theorem minkowskiCliffordEquivMatrix_e2 :
    minkowskiCliffordEquivMatrix
        (CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (minkowskiFrame.basis 1)) =
      Matrix.of ![![0, -1], ![1, 0]] := by
  change minkowskiToMatrixAlgHom
    (CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (minkowskiFrame.basis 1)) = _
  rw [minkowskiToMatrixAlgHom_ι]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiToMatrixLin, minkowskiFrame_basis]

theorem minkowskiCliffordEquivMatrix_e1_mul_e2 :
    minkowskiCliffordEquivMatrix
        (CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (minkowskiFrame.basis 0) *
          CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (minkowskiFrame.basis 1)) =
      Matrix.of ![![1, 0], ![0, -1]] := by
  rw [map_mul, minkowskiCliffordEquivMatrix_e1, minkowskiCliffordEquivMatrix_e2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Vector in `ℝ²` corresponding to the off-diagonal peakon matrix `!![0, n; m, 0]`. -/
noncomputable def peakonVec (m n : ℝ) : Fin 2 → ℝ :=
  ![(m + n) / 2, (m - n) / 2]

@[simp]
theorem minkowskiCliffordEquivMatrix_peakonVec (m n : ℝ) :
    minkowskiCliffordEquivMatrix
        (CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (peakonVec m n)) =
      Matrix.of ![![0, n], ![m, 0]] := by
  change minkowskiToMatrixAlgHom
    (CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (peakonVec m n)) = _
  rw [minkowskiToMatrixAlgHom_ι]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiToMatrixLin, peakonVec] <;> ring

theorem minkowskiBilin_peakonVec_e1 (m n : ℝ) :
    minkowskiBilin (peakonVec m n) (minkowskiFrame.basis 0) = (m + n) / 2 := by
  simp [minkowskiBilin_apply, peakonVec, minkowskiFrame_basis]

theorem minkowskiBilin_peakonVec_e2 (m n : ℝ) :
    minkowskiBilin (peakonVec m n) (minkowskiFrame.basis 1) = (n - m) / 2 := by
  simp [minkowskiBilin_apply, peakonVec, minkowskiFrame_basis]
  ring

/-- The six-equation two-peakon ODE system for `(x₁, x₂, m₁, n₁, m₂, n₂)`. -/
def IsTwoPeakonSolution (x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x₁ ((1 / 4 : ℝ) * ((m₁ t + n₁ t) +
      (m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|))) t ∧
    HasDerivAt x₂ ((1 / 4 : ℝ) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) +
      (m₂ t + n₂ t))) t ∧
    HasDerivAt m₁ ((m₁ t / 2) * (-(m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|) -
      (m₂ t - n₂ t))) t ∧
    HasDerivAt n₁ ((n₁ t / 2) * (-(m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|) +
      (m₂ t - n₂ t))) t ∧
    HasDerivAt m₂ ((m₂ t / 2) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) +
      (m₁ t - n₁ t))) t ∧
    HasDerivAt n₂ ((n₂ t / 2) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) -
      (m₁ t - n₁ t))) t

private lemma hasDerivAt_of_add_sub_div_two {f g : ℝ → ℝ} {a b t : ℝ}
    (hadd : HasDerivAt (fun τ ↦ (f τ + g τ) / 2) a t)
    (hsub : HasDerivAt (fun τ ↦ (g τ - f τ) / 2) b t) :
    HasDerivAt f (a - b) t ∧ HasDerivAt g (a + b) t := by
  refine ⟨?_, ?_⟩
  · exact (hadd.sub hsub).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by dsimp only [Pi.sub_apply]; ring)
  · exact (hadd.add hsub).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by dsimp only [Pi.add_apply]; ring)

/-- For `N = 2, d = 2` with Minkowski signature `(+, -)` and ordered positions `x₁(t) < x₂(t)`,
the Clifford component peakon ODEs `IsCliffordPeakonComponentODE` are equivalent to
`IsTwoPeakonSolution`. -/
theorem proposition_5_2_twoPeakons {x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ}
    (hord : ∀ t : ℝ, x₁ t < x₂ t) :
    IsCliffordPeakonComponentODE minkowskiFrame
        (fun t ↦ ![x₁ t, x₂ t])
        (fun t ↦ ![fun μ ↦ minkowskiBilin (peakonVec (m₁ t) (n₁ t)) (minkowskiFrame.basis μ),
          fun μ ↦ minkowskiBilin (peakonVec (m₂ t) (n₂ t)) (minkowskiFrame.basis μ)]) ↔
      IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · intro h t
    obtain ⟨hx, hm0, hmμ⟩ := h t
    have hlt := hord t
    have hs12 : Real.sign (x₁ t - x₂ t) = -1 := real_sign_neg_of_lt hlt
    have hs21 : Real.sign (x₂ t - x₁ t) = 1 := real_sign_pos_of_lt hlt
    have habs : |x₂ t - x₁ t| = |x₁ t - x₂ t| := abs_sub_comm _ _
    have hx1 : HasDerivAt x₁ ((1 / 4 : ℝ) * ((m₁ t + n₁ t) +
        (m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|))) t := by
      refine (hx 0).congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        minkowskiBilin_peakonVec_e1, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one]
      ring
    have hx2 : HasDerivAt x₂ ((1 / 4 : ℝ) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) +
        (m₂ t + n₂ t))) t := by
      refine (hx 1).congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        minkowskiBilin_peakonVec_e1, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one, habs]
      ring
    have hp10 := hm0 0
    simp only [Matrix.cons_val_zero, minkowskiBilin_peakonVec_e1] at hp10
    have hp11 := hmμ 0 1 (by decide)
    simp only [Matrix.cons_val_zero, minkowskiBilin_peakonVec_e2] at hp11
    have hp20 := hm0 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, minkowskiBilin_peakonVec_e1] at hp20
    have hp21 := hmμ 1 1 (by decide)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, minkowskiBilin_peakonVec_e2] at hp21
    obtain ⟨hm1, hn1⟩ := hasDerivAt_of_add_sub_div_two hp10 hp11
    obtain ⟨hm2, hn2⟩ := hasDerivAt_of_add_sub_div_two hp20 hp21
    refine ⟨hx1, hx2, ?_, ?_, ?_, ?_⟩
    · refine hm1.congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        minkowskiBilin_peakonVec_e1, minkowskiBilin_peakonVec_e2, sub_self, Real.sign_zero,
        zero_mul, zero_add, hs12, ↓reduceIte, ite_eq_right h10, minkowskiFrame_sign]
      ring
    · refine hn1.congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        minkowskiBilin_peakonVec_e1, minkowskiBilin_peakonVec_e2, sub_self, Real.sign_zero,
        zero_mul, zero_add, hs12, ↓reduceIte, ite_eq_right h10, minkowskiFrame_sign]
      ring
    · refine hm2.congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        minkowskiBilin_peakonVec_e1, minkowskiBilin_peakonVec_e2, sub_self, Real.sign_zero,
        zero_mul, add_zero, hs21, ↓reduceIte, ite_eq_right h10, habs,
        minkowskiFrame_sign]
      ring
    · refine hn2.congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        minkowskiBilin_peakonVec_e1, minkowskiBilin_peakonVec_e2, sub_self, Real.sign_zero,
        zero_mul, add_zero, hs21, ↓reduceIte, ite_eq_right h10, habs,
        minkowskiFrame_sign]
      ring
  · intro h t
    obtain ⟨hx1, hx2, hm1, hn1, hm2, hn2⟩ := h t
    have hlt := hord t
    have hs12 : Real.sign (x₁ t - x₂ t) = -1 := real_sign_neg_of_lt hlt
    have hs21 : Real.sign (x₂ t - x₁ t) = 1 := real_sign_pos_of_lt hlt
    have habs : |x₂ t - x₁ t| = |x₁ t - x₂ t| := abs_sub_comm _ _
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      fun j μ hμ ↦ ?_⟩
    · refine hx1.congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        minkowskiBilin_peakonVec_e1, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one]
      ring
    · refine hx2.congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        minkowskiBilin_peakonVec_e1, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one, habs]
      ring
    · simp only [Matrix.cons_val_zero, minkowskiBilin_peakonVec_e1]
      refine ((hm1.add hn1).div_const 2).congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        minkowskiBilin_peakonVec_e1, minkowskiBilin_peakonVec_e2, sub_self, Real.sign_zero,
        zero_mul, zero_add, hs12, ↓reduceIte, ite_eq_right h10, minkowskiFrame_sign]
      ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, minkowskiBilin_peakonVec_e1]
      have hd : HasDerivAt (fun τ ↦ (m₂ τ + n₂ τ) / 2)
          (((m₂ t / 2) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) + (m₁ t - n₁ t)) +
            (n₂ t / 2) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) - (m₁ t - n₁ t))) / 2) t :=
        (hm2.add hn2).div_const 2
      refine hd.congr_deriv ?_
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        minkowskiBilin_peakonVec_e1, minkowskiBilin_peakonVec_e2, sub_self, Real.sign_zero,
        zero_mul, add_zero, hs21, ↓reduceIte, ite_eq_right h10, habs, minkowskiFrame_sign]
      ring
    · have hμ1 : μ = 1 := by fin_cases μ <;> simp_all
      subst hμ1
      revert j
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [Matrix.cons_val_zero, minkowskiBilin_peakonVec_e2]
        refine ((hn1.sub hm1).div_const 2).congr_deriv ?_
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
          minkowskiBilin_peakonVec_e1, minkowskiBilin_peakonVec_e2, sub_self, Real.sign_zero,
          zero_mul, zero_add, hs12]
        ring
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, minkowskiBilin_peakonVec_e2]
        have hd : HasDerivAt (fun τ ↦ (n₂ τ - m₂ τ) / 2)
            (((n₂ t / 2) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) - (m₁ t - n₁ t)) -
              (m₂ t / 2) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) + (m₁ t - n₁ t))) / 2)
            t :=
          (hn2.sub hm2).div_const 2
        refine hd.congr_deriv ?_
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
          minkowskiBilin_peakonVec_e1, minkowskiBilin_peakonVec_e2, sub_self, Real.sign_zero,
          zero_mul, add_zero, hs21, habs]
        ring

end TwoPeakonMatrixSimp

/-! ### Spectral Matrix `A(λ)`, Conserved Quantities `I₁, I₂, I₃`, and Genus-1 Spectral Curve -/

section SpectralCurve

/-- Spectral transition matrix `A(λ)` for two peakons. -/
noncomputable def twoPeakonA (x₁ x₂ m₁ n₁ m₂ n₂ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, n₁], ![m₁, 0]]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, n₂], ![m₂, 0]]
  1 + (lam / 2) • (M₁ + M₂) +
    ((lam / 2) ^ 2 * (1 - Real.exp (-2 * (x₂ - x₁)))) • (M₂ * M₁)

/-- Explicit `2 × 2` entry form of `twoPeakonA`. -/
theorem twoPeakonA_eq (x₁ x₂ m₁ n₁ m₂ n₂ lam : ℝ) :
    twoPeakonA x₁ x₂ m₁ n₁ m₂ n₂ lam =
      Matrix.of
        ![![1 + (lam / 2) ^ 2 * (1 - Real.exp (-2 * (x₂ - x₁))) * n₂ * m₁,
            (lam / 2) * (n₁ + n₂)],
          ![(lam / 2) * (m₁ + m₂),
            1 + (lam / 2) ^ 2 * (1 - Real.exp (-2 * (x₂ - x₁))) * m₂ * n₁]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoPeakonA] <;> ring

/-- Spectral Lax matrix `S(λ) = A(λ) e₁`. -/
noncomputable def twoPeakonS (x₁ x₂ m₁ n₁ m₂ n₂ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  twoPeakonA x₁ x₂ m₁ n₁ m₂ n₂ lam * Matrix.of ![![0, 1], ![1, 0]]

lemma twoPeakonS_def (x₁ x₂ m₁ n₁ m₂ n₂ lam : ℝ) :
    twoPeakonS x₁ x₂ m₁ n₁ m₂ n₂ lam =
      twoPeakonA x₁ x₂ m₁ n₁ m₂ n₂ lam * Matrix.of ![![0, 1], ![1, 0]] :=
  rfl

/-- First two-peakon constant of motion `I₁ = n₁ + n₂ + m₁ + m₂`. -/
def twoPeakonI1 (m₁ n₁ m₂ n₂ : ℝ) : ℝ :=
  n₁ + n₂ + m₁ + m₂

lemma twoPeakonI1_def (m₁ n₁ m₂ n₂ : ℝ) :
    twoPeakonI1 m₁ n₁ m₂ n₂ = n₁ + n₂ + m₁ + m₂ :=
  rfl

/-- Second two-peakon constant of motion
`I₂ = n₁ m₁ + n₂ m₂ + (n₂ m₁ + m₂ n₁) exp(-2(x₂ - x₁))`. -/
noncomputable def twoPeakonI2 (x₁ x₂ m₁ n₁ m₂ n₂ : ℝ) : ℝ :=
  n₁ * m₁ + n₂ * m₂ + (n₂ * m₁ + m₂ * n₁) * Real.exp (-2 * (x₂ - x₁))

/-- Third two-peakon constant of motion
`I₃ = (1 - exp(-2(x₂ - x₁)))^2 n₂ m₂ n₁ m₁`. -/
noncomputable def twoPeakonI3 (x₁ x₂ m₁ n₁ m₂ n₂ : ℝ) : ℝ :=
  (1 - Real.exp (-2 * (x₂ - x₁))) ^ 2 * n₂ * m₂ * n₁ * m₁

/-- Quartic polynomial `P_4(λ)` defining the genus-1 spectral curve `(z - λ I₁ / 4)^2 = P_4(λ)`. -/
noncomputable def twoPeakonP4 (I₁ I₂ I₃ lam : ℝ) : ℝ :=
  (I₃ / 16) * lam ^ 4 + ((I₁ ^ 2 - 4 * I₂) / 16) * lam ^ 2 + 1

@[simp]
theorem twoPeakonS_trace (x₁ x₂ m₁ n₁ m₂ n₂ lam : ℝ) :
    Matrix.trace (twoPeakonS x₁ x₂ m₁ n₁ m₂ n₂ lam) = (lam / 2) * twoPeakonI1 m₁ n₁ m₂ n₂ := by
  rw [twoPeakonS, twoPeakonA_eq, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, twoPeakonI1]
  ring

theorem twoPeakonA_det (x₁ x₂ m₁ n₁ m₂ n₂ lam : ℝ) :
    Matrix.det (twoPeakonA x₁ x₂ m₁ n₁ m₂ n₂ lam) =
      1 - twoPeakonI2 x₁ x₂ m₁ n₁ m₂ n₂ * (lam / 2) ^ 2 +
        twoPeakonI3 x₁ x₂ m₁ n₁ m₂ n₂ * (lam / 2) ^ 4 := by
  rw [twoPeakonA_eq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    twoPeakonI2, twoPeakonI3]
  ring

theorem twoPeakonS_det (x₁ x₂ m₁ n₁ m₂ n₂ lam : ℝ) :
    Matrix.det (twoPeakonS x₁ x₂ m₁ n₁ m₂ n₂ lam) =
      -Matrix.det (twoPeakonA x₁ x₂ m₁ n₁ m₂ n₂ lam) := by
  rw [twoPeakonS, Matrix.det_mul]
  have he1 : Matrix.det (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]) = -1 := by
    rw [Matrix.det_fin_two]
    simp
  rw [he1, mul_neg_one]

/-- Exact genus-1 affine spectral curve identity
`det(z I - S(λ)) = (z - λ I₁ / 4)^2 - P_4(λ)`. -/
theorem twoPeakon_spectral_curve (x₁ x₂ m₁ n₁ m₂ n₂ lam z : ℝ) :
    Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℝ) - twoPeakonS x₁ x₂ m₁ n₁ m₂ n₂ lam) =
      (z - (lam * twoPeakonI1 m₁ n₁ m₂ n₂) / 4) ^ 2 -
        twoPeakonP4 (twoPeakonI1 m₁ n₁ m₂ n₂) (twoPeakonI2 x₁ x₂ m₁ n₁ m₂ n₂)
          (twoPeakonI3 x₁ x₂ m₁ n₁ m₂ n₂) lam := by
  have hdet2 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M) =
        z ^ 2 - M.trace * z + M.det := by
    intro M
    rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, mul_one, zero_ne_one, mul_zero, one_ne_zero]
    ring
  rw [hdet2, twoPeakonS_trace, twoPeakonS_det, twoPeakonA_det]
  simp only [twoPeakonP4]
  ring

end SpectralCurve

/-! ### Conservation Laws, Positivity, Global Non-Collision, and Global ODE Existence -/

section GlobalTwoPeakons

private lemma pos_of_hasDerivAt_mul {y f : ℝ → ℝ}
    (hy : ∀ t : ℝ, HasDerivAt y (f t * y t) t) (hf : Continuous f) (hy0 : 0 < y 0) :
    ∀ t : ℝ, 0 < y t := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
  have hF : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  let z : ℝ → ℝ := fun t ↦ y t * Real.exp (-F t)
  have hz : ∀ t : ℝ, HasDerivAt z 0 t := by
    intro t
    have hd := (hy t).mul ((hF t).neg.exp)
    refine hd.congr_deriv ?_
    ring
  have hconst : ∀ t : ℝ, z t = y 0 := by
    intro t
    have h0 := is_const_of_deriv_eq_zero (fun τ ↦ (hz τ).differentiableAt)
      (fun τ ↦ (hz τ).deriv) t 0
    simpa [z, F] using h0
  intro t
  have hz_eq : y t * Real.exp (-F t) = y 0 := hconst t
  have hyt : y t = y 0 * Real.exp (F t) := by
    calc y t = (y t * Real.exp (-F t)) * Real.exp (F t) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = y 0 * Real.exp (F t) := by rw [hz_eq]
  rw [hyt]
  exact mul_pos hy0 (Real.exp_pos (F t))

/-- Conservation of total mass `I₁(t) = n₁(t) + n₂(t) + m₁(t) + m₂(t)` along any two-peakon
solution. -/
theorem twoPeakon_I1_conserved {x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ}
    (hsol : IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂) :
    ∀ t : ℝ, twoPeakonI1 (m₁ t) (n₁ t) (m₂ t) (n₂ t) =
      twoPeakonI1 (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) := by
  have hz : ∀ t : ℝ, HasDerivAt (fun τ ↦ twoPeakonI1 (m₁ τ) (n₁ τ) (m₂ τ) (n₂ τ)) 0 t := by
    intro t
    obtain ⟨_, _, hm1, hn1, hm2, hn2⟩ := hsol t
    have hsum := ((hn1.add hn2).add hm1).add hm2
    refine hsum.congr_deriv ?_
    ring
  intro t
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hz τ).differentiableAt) (fun τ ↦ (hz τ).deriv) t 0

/-- Positivity and uniform boundedness of all four mass variables whenever `m_j(0), n_j(0) > 0`. -/
theorem twoPeakon_mass_pos_and_bounded {x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ}
    (hsol : IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂)
    (hm10 : 0 < m₁ 0) (hn10 : 0 < n₁ 0) (hm20 : 0 < m₂ 0) (hn20 : 0 < n₂ 0) :
    ∀ t : ℝ,
      0 < m₁ t ∧ 0 < n₁ t ∧ 0 < m₂ t ∧ 0 < n₂ t ∧
      m₁ t ≤ twoPeakonI1 (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) ∧
      n₁ t ≤ twoPeakonI1 (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) ∧
      m₂ t ≤ twoPeakonI1 (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) ∧
      n₂ t ≤ twoPeakonI1 (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) := by
  have hx1c : Continuous x₁ := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).1.continuousAt
  have hx2c : Continuous x₂ := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.1.continuousAt
  have hm1c : Continuous m₁ := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.2.1.continuousAt
  have hn1c : Continuous n₁ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.2.2.1.continuousAt
  have hm2c : Continuous m₂ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.2.2.2.1.continuousAt
  have hn2c : Continuous n₂ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.2.2.2.2.continuousAt
  have hm1p : ∀ t, 0 < m₁ t := pos_of_hasDerivAt_mul
    (f := fun t ↦ (1 / 2 : ℝ) * (-(m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|) - (m₂ t - n₂ t)))
    (fun t ↦ (hsol t).2.2.1.congr_deriv (by ring)) (by fun_prop) hm10
  have hn1p : ∀ t, 0 < n₁ t := pos_of_hasDerivAt_mul
    (f := fun t ↦ (1 / 2 : ℝ) * (-(m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|) + (m₂ t - n₂ t)))
    (fun t ↦ (hsol t).2.2.2.1.congr_deriv (by ring)) (by fun_prop) hn10
  have hm2p : ∀ t, 0 < m₂ t := pos_of_hasDerivAt_mul
    (f := fun t ↦ (1 / 2 : ℝ) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) + (m₁ t - n₁ t)))
    (fun t ↦ (hsol t).2.2.2.2.1.congr_deriv (by ring)) (by fun_prop) hm20
  have hn2p : ∀ t, 0 < n₂ t := pos_of_hasDerivAt_mul
    (f := fun t ↦ (1 / 2 : ℝ) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) - (m₁ t - n₁ t)))
    (fun t ↦ (hsol t).2.2.2.2.2.congr_deriv (by ring)) (by fun_prop) hn20
  intro t
  have hI1 := twoPeakon_I1_conserved hsol t
  simp only [twoPeakonI1] at hI1 ⊢
  refine ⟨hm1p t, hn1p t, hm2p t, hn2p t, ?_, ?_, ?_, ?_⟩ <;>
    linarith [hm1p t, hn1p t, hm2p t, hn2p t, hI1]

/-- Characterization of invertibility of a Clifford 1-vector `ι(w)` in terms of `B(w, w) ≠ 0`. -/
theorem isUnit_clifford_ι_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    {B : LinearMap.BilinForm ℝ W} {d : ℕ} (F : CliffordOrthonormalFrame B d)
    (w : W) :
    IsUnit (CliffordAlgebra.ι B.toQuadraticMap w) ↔ B w w ≠ 0 := by
  set ι := CliffordAlgebra.ι B.toQuadraticMap
  have hsq : ι w * ι w = algebraMap ℝ (CliffordAlgebra B.toQuadraticMap) (B w w) :=
    CliffordAlgebra.ι_sq_scalar B.toQuadraticMap w
  constructor
  · rintro ⟨u, hu⟩ hw
    have h0 : ι w * ι w = 0 := by rw [hsq, hw, map_zero]
    have hi0 : ι w = 0 := by
      calc ι w = ι w * ((u : CliffordAlgebra B.toQuadraticMap) * ↑u⁻¹) := by simp
        _ = (ι w * ι w) * ↑u⁻¹ := by rw [hu, mul_assoc]
        _ = 0 := by rw [h0, zero_mul]
    have h10 : (1 : CliffordAlgebra B.toQuadraticMap) = 0 := by
      calc (1 : CliffordAlgebra B.toQuadraticMap) = (u : CliffordAlgebra B.toQuadraticMap) * ↑u⁻¹ :=
            u.mul_inv.symm
        _ = ι w * ↑u⁻¹ := by rw [hu]
        _ = 0 := by rw [hi0, zero_mul]
    have hne : (CliffordAlgebra.basis B.toQuadraticMap F.basis) ∅ ≠ 0 :=
      (CliffordAlgebra.basis B.toQuadraticMap F.basis).ne_zero ∅
    rw [CliffordAlgebra.basis_empty F.basis, h10] at hne
    exact hne rfl
  · intro hw
    refine ⟨⟨ι w, (B w w)⁻¹ • ι w, ?_, ?_⟩, rfl⟩
    · rw [Algebra.mul_smul_comm, hsq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hw, map_one]
    · rw [Algebra.smul_mul_assoc, hsq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hw, map_one]

/-- Along the `N`-peakon mass ODE, the quadratic form `(M_j, M_j)` satisfies
`(d/dt)(M_j, M_j) = 2 ⟨u_x⟩(x_j) (M_j, M_j)`. -/
theorem peakon_norm_sq_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : LinearMap.BilinForm ℝ W} {d : ℕ} [NeZero d] (F : CliffordOrthonormalFrame B d) {N : ℕ}
    {x : ℝ → Fin N → ℝ} {M : ℝ → Fin N → W} {j : Fin N} {t : ℝ}
    (hM : HasDerivAt (fun τ ↦ M τ j) (peakonMassRHS B (F.basis 0) (x t) (M t) j) t) :
    HasDerivAt (fun τ ↦ B (M τ j) (M τ j))
      (2 * peakonUxAvg B (F.basis 0) (x t) (M t) j * B (M t j) (M t j)) t := by
  have : FiniteDimensional ℝ W := Module.Finite.of_basis F.basis
  set e₁ := F.basis 0
  have hsum_eq : (fun τ ↦ B (M τ j) (M τ j)) =
      fun τ ↦ ∑ μ : Fin d, F.sign μ * (B (M τ j) (F.basis μ)) ^ 2 := by
    ext τ
    rw [F.bilin_eq_sum (M τ j) (M τ j)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [F.repr_eq_sign_mul_bilin (M τ j) μ]
    calc F.sign μ * (F.sign μ * B (M τ j) (F.basis μ) * (F.sign μ * B (M τ j) (F.basis μ)))
        = (F.sign μ * F.sign μ) * (F.sign μ * B (M τ j) (F.basis μ) ^ 2) := by ring
      _ = F.sign μ * B (M τ j) (F.basis μ) ^ 2 := by rw [F.sign_sq μ, one_mul]
  rw [hsum_eq]
  have hcoord : ∀ μ : Fin d,
      HasDerivAt (fun τ ↦ F.sign μ * (B (M τ j) (F.basis μ)) ^ 2)
        (2 * (F.sign μ * B (M t j) (F.basis μ) *
          B (peakonMassRHS B e₁ (x t) (M t) j) (F.basis μ))) t := by
    intro μ
    set Lμ : W →L[ℝ] ℝ := (B.flip (F.basis μ)).toContinuousLinearMap
    have hd : HasDerivAt (fun τ ↦ B (M τ j) (F.basis μ))
        (B (peakonMassRHS B e₁ (x t) (M t) j) (F.basis μ)) t :=
      Lμ.hasFDerivAt.comp_hasDerivAt t hM
    refine ((hd.pow 2).const_mul (F.sign μ)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hderiv := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦ hcoord μ
  refine hderiv.congr_deriv ?_
  rw [← Finset.mul_sum]
  have hB : (∑ μ : Fin d, F.sign μ * B (M t j) (F.basis μ) *
      B (peakonMassRHS B e₁ (x t) (M t) j) (F.basis μ)) =
      B (M t j) (peakonMassRHS B e₁ (x t) (M t) j) := by
    rw [F.bilin_eq_sum (M t j) (peakonMassRHS B e₁ (x t) (M t) j)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [F.repr_eq_sign_mul_bilin (M t j) μ, F.repr_eq_sign_mul_bilin _ μ]
    calc F.sign μ * B (M t j) (F.basis μ) * B (peakonMassRHS B e₁ (x t) (M t) j) (F.basis μ)
        = (F.sign μ * F.sign μ) * (F.sign μ * B (M t j) (F.basis μ) *
            B (peakonMassRHS B e₁ (x t) (M t) j) (F.basis μ)) := by
          rw [F.sign_sq μ, one_mul]
      _ = F.sign μ * (F.sign μ * B (M t j) (F.basis μ) *
            (F.sign μ * B (peakonMassRHS B e₁ (x t) (M t) j) (F.basis μ))) := by ring
  rw [hB]
  have hrhs : B (M t j) (peakonMassRHS B e₁ (x t) (M t) j) =
      peakonUxAvg B e₁ (x t) (M t) j * B (M t j) (M t j) := by
    simp only [peakonMassRHS, peakonUxAvg, map_sum, map_smul, map_add, map_sub,
      smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [F.isSymm.eq (M t j) e₁]
    ring
  rw [hrhs]
  ring

/-- Continuity of `⟨u_x⟩(x_j)` along any ordered peakon configuration `x₁(t) < ... < x_N(t)`. -/
theorem continuous_peakonUxAvg_of_strictMono {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ} [NeZero d]
    (F : CliffordOrthonormalFrame B d) {N : ℕ}
    {x : ℝ → Fin N → ℝ} {M : ℝ → Fin N → W}
    (hx : Continuous x) (hord : ∀ t : ℝ, StrictMono (x t)) (hM : Continuous M)
    (j : Fin N) :
    Continuous (fun t ↦ peakonUxAvg B (F.basis 0) (x t) (M t) j) := by
  refine continuous_sum_univ fun k ↦ ?_
  have hsign : Continuous (fun t ↦ Real.sign (x t j - x t k)) := by
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · have hconst : (fun t ↦ Real.sign (x t j - x t k)) = fun _ ↦ (1 : ℝ) :=
        funext fun t ↦ real_sign_pos_of_lt (hord t hkj)
      rw [hconst]
      exact continuous_const
    · have hconst : (fun t ↦ Real.sign (x t k - x t k)) = fun _ ↦ (0 : ℝ) :=
        funext fun t ↦ by rw [sub_self, Real.sign_zero]
      rw [hconst]
      exact continuous_const
    · have hconst : (fun t ↦ Real.sign (x t j - x t k)) = fun _ ↦ (-1 : ℝ) :=
        funext fun t ↦ real_sign_neg_of_lt (hord t hjk)
      rw [hconst]
      exact continuous_const
  have hB : Continuous (fun t ↦ B (M t k) (F.basis 0)) :=
    (B.flip (F.basis 0)).toContinuousLinearMap.continuous.comp ((continuous_apply k).comp hM)
  have hexp : Continuous (fun t ↦ Real.exp (-2 * |x t j - x t k|)) := by
    have hxj : Continuous (fun t ↦ x t j) := (continuous_apply j).comp hx
    have hxk : Continuous (fun t ↦ x t k) := (continuous_apply k).comp hx
    fun_prop
  exact (hsign.mul hB).mul hexp

/-- Continuity of `⟨v⟩(x_j)` along any ordered peakon configuration `x₁(t) < ... < x_N(t)`. -/
theorem continuous_peakonVAvg_of_strictMono {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ} [NeZero d]
    (F : CliffordOrthonormalFrame B d) {N : ℕ}
    {x : ℝ → Fin N → ℝ} {M : ℝ → Fin N → W}
    (hord : ∀ t : ℝ, StrictMono (x t)) (hM : Continuous M)
    (j : Fin N) :
    Continuous (fun t ↦ peakonVAvg F (x t) (M t) j) := by
  have hproj_cont : Continuous (projOrthCompl F 0) := by
    have heq : projOrthCompl F 0 = fun w ↦ w - (F.sign 0 * B w (F.basis 0)) • F.basis 0 :=
      funext (projOrthCompl_zero_apply F)
    rw [heq]
    exact continuous_id.sub
      (((B.flip (F.basis 0)).toContinuousLinearMap.continuous.const_smul (F.sign 0)).smul
        continuous_const)
  refine (continuous_sum_univ fun k ↦ ?_).neg
  have hsign : Continuous (fun t ↦ Real.sign (x t j - x t k)) := by
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · have hconst : (fun t ↦ Real.sign (x t j - x t k)) = fun _ ↦ (1 : ℝ) :=
        funext fun t ↦ real_sign_pos_of_lt (hord t hkj)
      rw [hconst]
      exact continuous_const
    · have hconst : (fun t ↦ Real.sign (x t k - x t k)) = fun _ ↦ (0 : ℝ) :=
        funext fun t ↦ by rw [sub_self, Real.sign_zero]
      rw [hconst]
      exact continuous_const
    · have hconst : (fun t ↦ Real.sign (x t j - x t k)) = fun _ ↦ (-1 : ℝ) :=
        funext fun t ↦ real_sign_neg_of_lt (hord t hjk)
      rw [hconst]
      exact continuous_const
  exact hsign.smul (hproj_cont.comp ((continuous_apply k).comp hM))

private lemma ne_zero_of_abs_deriv_le {Q Q' : ℝ → ℝ} {t K : ℝ}
    (hQ0 : Q 0 ≠ 0) (hQ_nn : ∀ s : ℝ, 0 ≤ Q s)
    (hQ_deriv : ∀ s : ℝ, HasDerivAt Q (Q' s) s)
    (hbound : ∀ s ∈ Set.uIcc 0 t, |Q' s| ≤ K * Q s) :
    Q t ≠ 0 := by
  have hQ0_pos : 0 < Q 0 := lt_of_le_of_ne (hQ_nn 0) hQ0.symm
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun s ↦ (hQ_deriv s).continuousAt
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · let h : ℝ → ℝ := fun s ↦ Q s * Real.exp (-K * s)
    have hhc : Continuous h :=
      hQc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hhd : ∀ s ∈ Set.Ioo t 0,
        HasDerivAt h ((Q' s - K * Q s) * Real.exp (-K * s)) s := fun s _ ↦ by
      have hd := (hQ_deriv s).mul ((hasDerivAt_id s).const_mul (-K)).exp
      refine hd.congr_deriv ?_
      simp only [id_eq]
      ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
      (fun s ↦ (Q' s - K * Q s) * Real.exp (-K * s)) ht_neg hhc.continuousOn hhd
    have hc_mem : c ∈ Set.uIcc 0 t := Set.uIcc_of_ge ht_neg.le ▸ Set.Ioo_subset_Icc_self hc
    have hderiv_np : (Q' c - K * Q c) * Real.exp (-K * c) ≤ 0 := by
      have habs := (abs_le.mp (hbound c hc_mem)).2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have hht_ge : h 0 ≤ h t := by
      rw [hslope] at hderiv_np
      have hneg : 0 - t > 0 := sub_pos.mpr ht_neg
      by_contra hlt
      push Not at hlt
      have hdiv : (h 0 - h t) / (0 - t) > 0 := div_pos (sub_pos.mpr hlt) hneg
      linarith
    have hh0 : h 0 = Q 0 := by simp [h]
    intro hQt
    have hht0 : h t = 0 := by simp [h, hQt]
    linarith
  · exact hQ0
  · let g : ℝ → ℝ := fun s ↦ Q s * Real.exp (K * s)
    have hgc : Continuous g :=
      hQc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hgd : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt g ((Q' s + K * Q s) * Real.exp (K * s)) s := fun s _ ↦ by
      have hd := (hQ_deriv s).mul ((hasDerivAt_id s).const_mul K).exp
      refine hd.congr_deriv ?_
      simp only [id_eq]
      ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ (Q' s + K * Q s) * Real.exp (K * s)) ht_pos hgc.continuousOn hgd
    have hc_mem : c ∈ Set.uIcc 0 t := Set.uIcc_of_le ht_pos.le ▸ Set.Ioo_subset_Icc_self hc
    have hderiv_nn : 0 ≤ (Q' c + K * Q c) * Real.exp (K * c) := by
      have habs := (abs_le.mp (hbound c hc_mem)).1
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have hgt_ge : g 0 ≤ g t := by
      rw [hslope] at hderiv_nn
      have hpos : t - 0 > 0 := sub_pos.mpr ht_pos
      by_contra hlt
      push Not at hlt
      have hdiv : (g t - g 0) / (t - 0) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos
      linarith
    have hg0 : g 0 = Q 0 := by simp [g]
    intro hQt
    have hgt0 : g t = 0 := by simp [g, hQt]
    linarith

/-- Preservation of invertibility in `Cl(W)` for `M_j(t)` along the `N`-peakon flow whenever
`M_j(0)` is invertible. -/
theorem peakon_mass_invertible_preserved {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : LinearMap.BilinForm ℝ W} {d : ℕ} [NeZero d] (F : CliffordOrthonormalFrame B d) {N : ℕ}
    {x : ℝ → Fin N → ℝ} {M : ℝ → Fin N → W}
    (hM : ∀ t : ℝ, ∀ j : Fin N,
      HasDerivAt (fun τ ↦ M τ j) (peakonMassRHS B (F.basis 0) (x t) (M t) j) t)
    (j : Fin N) (hinit : IsUnit (CliffordAlgebra.ι B.toQuadraticMap (M 0 j))) :
    ∀ t : ℝ, IsUnit (CliffordAlgebra.ι B.toQuadraticMap (M t j)) := by
  have : FiniteDimensional ℝ W := Module.Finite.of_basis F.basis
  have hMc : ∀ k : Fin N, Continuous (fun τ ↦ M τ k) := fun k ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hM t k).continuousAt
  set e₁ := F.basis 0
  have hB_cont : Continuous (fun s ↦ ∑ k : Fin N, |B (M s k) e₁|) :=
    continuous_sum_univ fun k ↦
      ((B.flip e₁).toContinuousLinearMap.continuous.comp (hMc k)).abs
  have hy0 : B (M 0 j) (M 0 j) ≠ 0 := (isUnit_clifford_ι_iff F (M 0 j)).mp hinit
  set Q : ℝ → ℝ := fun s ↦ B (M s j) (M s j) ^ 2
  set Q' : ℝ → ℝ := fun s ↦ 4 * peakonUxAvg B e₁ (x s) (M s) j * Q s
  have hQ_deriv : ∀ s : ℝ, HasDerivAt Q (Q' s) s := fun s ↦ by
    refine ((peakon_norm_sq_deriv F (hM s j)).pow 2).congr_deriv ?_
    simp only [Q, Q', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  intro t
  rw [isUnit_clifford_ι_iff F]
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hB_cont.continuousOn
  have hbound : ∀ s ∈ Set.uIcc 0 t, |Q' s| ≤ (4 * max C 0) * Q s := by
    intro s hs
    have hsum_le : ∑ k : Fin N, |B (M s k) e₁| ≤ max C 0 := by
      have hnorm := hC s hs
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)] at hnorm
      exact hnorm.trans (le_max_left C 0)
    have hux_le : |peakonUxAvg B e₁ (x s) (M s) j| ≤ max C 0 := by
      rw [peakonUxAvg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hsum_le
      rw [abs_mul, abs_mul]
      have hsign_le : |Real.sign (x s j - x s k)| ≤ 1 := by
        rcases lt_trichotomy (x s j - x s k) 0 with h | h | h
        · rw [Real.sign_of_neg h]; norm_num
        · rw [h, Real.sign_zero]; norm_num
        · rw [Real.sign_of_pos h]; norm_num
      have hexp_le : |Real.exp (-2 * |x s j - x s k|)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        linarith [abs_nonneg (x s j - x s k)]
      calc |Real.sign (x s j - x s k)| * |B (M s k) e₁| * |Real.exp (-2 * |x s j - x s k|)|
          ≤ 1 * |B (M s k) e₁| * 1 := by
            gcongr
        _ = |B (M s k) e₁| := by ring
    have hQ_nn : 0 ≤ Q s := sq_nonneg _
    dsimp only [Q']
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hQ_nn]
    calc 4 * |peakonUxAvg B e₁ (x s) (M s) j| * Q s
        ≤ 4 * max C 0 * Q s := by gcongr
      _ = (4 * max C 0) * Q s := by ring
  have hQt : Q t ≠ 0 := ne_zero_of_abs_deriv_le (pow_ne_zero 2 hy0) (fun s ↦ sq_nonneg _)
    hQ_deriv hbound
  exact fun h0 ↦ hQt (by dsimp only [Q]; rw [h0]; norm_num)

private lemma twoPeakon_I2_I3_hasDerivAt_on_Ioo {x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ}
    (hsol : IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂) {a b : ℝ}
    (hord : ∀ t ∈ Set.Ioo a b, x₁ t < x₂ t) :
    ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun τ ↦ twoPeakonI2 (x₁ τ) (x₂ τ) (m₁ τ) (n₁ τ) (m₂ τ) (n₂ τ)) 0 t ∧
      HasDerivAt (fun τ ↦ twoPeakonI3 (x₁ τ) (x₂ τ) (m₁ τ) (n₁ τ) (m₂ τ) (n₂ τ)) 0 t := by
  intro t ht
  obtain ⟨hx1, hx2, hm1, hn1, hm2, hn2⟩ := hsol t
  have hmem : Set.Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have habs_eq : (fun τ ↦ Real.exp (-2 * |x₁ τ - x₂ τ|)) =ᶠ[𝓝 t]
      fun τ ↦ Real.exp (-2 * (x₂ τ - x₁ τ)) := by
    filter_upwards [hmem] with τ hτ
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hord τ hτ))]
  have hE : HasDerivAt (fun τ ↦ Real.exp (-2 * (x₂ τ - x₁ τ)))
      (Real.exp (-2 * (x₂ t - x₁ t)) * (-2 * (deriv x₂ t - deriv x₁ t))) t := by
    have hexp := ((hx2.fun_sub hx1).const_mul (-2)).exp
    exact hexp.congr_deriv (by rw [hx1.deriv, hx2.deriv])
  have hd_x1 : deriv x₁ t = (1 / 4 : ℝ) * ((m₁ t + n₁ t) +
      (m₂ t + n₂ t) * Real.exp (-2 * (x₂ t - x₁ t))) := by
    rw [hx1.deriv, habs_eq.eq_of_nhds]
  have hd_x2 : deriv x₂ t = (1 / 4 : ℝ) * ((m₁ t + n₁ t) * Real.exp (-2 * (x₂ t - x₁ t)) +
      (m₂ t + n₂ t)) := by
    rw [hx2.deriv, habs_eq.eq_of_nhds]
  have hm1' : HasDerivAt m₁ ((m₁ t / 2) * (-(m₂ t + n₂ t) * Real.exp (-2 * (x₂ t - x₁ t)) -
      (m₂ t - n₂ t))) t := by
    rw [← habs_eq.eq_of_nhds]; exact hm1
  have hn1' : HasDerivAt n₁ ((n₁ t / 2) * (-(m₂ t + n₂ t) * Real.exp (-2 * (x₂ t - x₁ t)) +
      (m₂ t - n₂ t))) t := by
    rw [← habs_eq.eq_of_nhds]; exact hn1
  have hm2' : HasDerivAt m₂ ((m₂ t / 2) * ((m₁ t + n₁ t) * Real.exp (-2 * (x₂ t - x₁ t)) +
      (m₁ t - n₁ t))) t := by
    rw [← habs_eq.eq_of_nhds]; exact hm2
  have hn2' : HasDerivAt n₂ ((n₂ t / 2) * ((m₁ t + n₁ t) * Real.exp (-2 * (x₂ t - x₁ t)) -
      (m₁ t - n₁ t))) t := by
    rw [← habs_eq.eq_of_nhds]; exact hn2
  refine ⟨?_, ?_⟩
  · have hI2 := ((hn1'.fun_mul hm1').fun_add (hn2'.fun_mul hm2')).fun_add
      (((hn2'.fun_mul hm1').fun_add (hm2'.fun_mul hn1')).fun_mul hE)
    refine hI2.congr_deriv ?_
    rw [hd_x1, hd_x2]
    ring
  · have h1mE : HasDerivAt (fun τ ↦ (1 - Real.exp (-2 * (x₂ τ - x₁ τ))) ^ 2)
        (2 * (1 - Real.exp (-2 * (x₂ t - x₁ t))) ^ 1 *
          (-(Real.exp (-2 * (x₂ t - x₁ t)) * (-2 * (deriv x₂ t - deriv x₁ t))))) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_sub hE).fun_pow 2).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, zero_sub])
    have hI3 := (((h1mE.fun_mul hn2').fun_mul hm2').fun_mul hn1').fun_mul hm1'
    refine hI3.congr_deriv ?_
    simp only [pow_one]
    rw [hd_x1, hd_x2]
    ring

/-- Global non-collision and exact conservation of `I₁, I₂, I₃` on all of `ℝ` whenever
`x₁(0) < x₂(0)` and `m₁(0), n₁(0), m₂(0), n₂(0) > 0`. -/
theorem twoPeakon_global_noncollision_and_invariants {x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ}
    (hsol : IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂)
    (hx0 : x₁ 0 < x₂ 0)
    (hm10 : 0 < m₁ 0) (hn10 : 0 < n₁ 0) (hm20 : 0 < m₂ 0) (hn20 : 0 < n₂ 0) :
    0 < twoPeakonI3 (x₁ 0) (x₂ 0) (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) ∧
      (∀ t : ℝ, x₁ t < x₂ t) ∧
      (∀ t : ℝ, twoPeakonI1 (m₁ t) (n₁ t) (m₂ t) (n₂ t) =
        twoPeakonI1 (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0)) ∧
      (∀ t : ℝ, twoPeakonI2 (x₁ t) (x₂ t) (m₁ t) (n₁ t) (m₂ t) (n₂ t) =
        twoPeakonI2 (x₁ 0) (x₂ 0) (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0)) ∧
      (∀ t : ℝ, twoPeakonI3 (x₁ t) (x₂ t) (m₁ t) (n₁ t) (m₂ t) (n₂ t) =
        twoPeakonI3 (x₁ 0) (x₂ 0) (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0)) := by
  have hx1c : Continuous x₁ := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).1.continuousAt
  have hx2c : Continuous x₂ := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.1.continuousAt
  have hm1c : Continuous m₁ := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.2.1.continuousAt
  have hn1c : Continuous n₁ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.2.2.1.continuousAt
  have hm2c : Continuous m₂ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.2.2.2.1.continuousAt
  have hn2c : Continuous n₂ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hsol t).2.2.2.2.2.continuousAt
  have hI3c : Continuous (fun t ↦ twoPeakonI3 (x₁ t) (x₂ t) (m₁ t) (n₁ t) (m₂ t) (n₂ t)) := by
    unfold twoPeakonI3
    fun_prop
  have hexp0 : Real.exp (-2 * (x₂ 0 - x₁ 0)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hI3_pos : 0 < twoPeakonI3 (x₁ 0) (x₂ 0) (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) := by
    rw [twoPeakonI3]
    have h1 : 0 < (1 - Real.exp (-2 * (x₂ 0 - x₁ 0))) ^ 2 := sq_pos_of_pos (sub_pos.mpr hexp0)
    positivity
  have hord : ∀ t : ℝ, x₁ t < x₂ t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t, ht⟩ := hnot
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · set S : Set ℝ := Set.Icc t 0 ∩ { s | x₂ s ≤ x₁ s }
      have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hx2c hx1c)
      have hS_bdd : BddAbove S := ⟨0, fun s hs ↦ hs.1.2⟩
      have hS_ne : S.Nonempty := ⟨t, ⟨le_rfl, ht_neg.le⟩, ht⟩
      set t₀ := sSup S
      have ht₀ : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have ht₀_lt : t₀ < 0 := by
        rcases eq_or_lt_of_le ht₀.1.2 with h0 | hlt
        · have hle0 : x₂ 0 ≤ x₁ 0 := h0 ▸ ht₀.2
          linarith
        · exact hlt
      have hsub : ∀ s ∈ Set.Ioo t₀ 0, x₁ s < x₂ s := by
        intro s hs
        by_contra hle
        push Not at hle
        have hsS : s ∈ S := ⟨⟨ht₀.1.1.trans hs.1.le, hs.2.le⟩, hle⟩
        linarith [le_csSup hS_bdd hsS, hs.1]
      have hseq : ∀ n : ℕ, t₀ + (0 - t₀) / (n + 2) ∈ Set.Ioo t₀ 0 := fun n ↦ by
        have hpos : (0 : ℝ) < n + 2 := by positivity
        have h1 : (0 - t₀) / (n + 2) > 0 := div_pos (sub_pos.mpr ht₀_lt) hpos
        have h2 : (0 - t₀) / (n + 2) < 0 - t₀ :=
          div_lt_self (sub_pos.mpr ht₀_lt) (by linarith)
        exact ⟨by linarith, by linarith⟩
      have hle_t₀ : x₁ t₀ ≤ x₂ t₀ := by
        have htend1 : Tendsto (fun n : ℕ ↦ x₁ (t₀ + (0 - t₀) / (n + 2))) atTop (𝓝 (x₁ t₀)) := by
          refine hx1c.continuousAt.tendsto.comp ?_
          have hzero : Tendsto (fun n : ℕ ↦ (0 - t₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [add_zero] using tendsto_const_nhds.add hzero
        have htend2 : Tendsto (fun n : ℕ ↦ x₂ (t₀ + (0 - t₀) / (n + 2))) atTop (𝓝 (x₂ t₀)) := by
          refine hx2c.continuousAt.tendsto.comp ?_
          have hzero : Tendsto (fun n : ℕ ↦ (0 - t₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [add_zero] using tendsto_const_nhds.add hzero
        exact le_of_tendsto_of_tendsto htend1 htend2
          (Eventually.of_forall fun n ↦ (hsub _ (hseq n)).le)
      have hle_t₀' : x₂ t₀ ≤ x₁ t₀ := ht₀.2
      have heq_t₀ : x₂ t₀ - x₁ t₀ = 0 := by linarith
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun τ ↦ twoPeakonI3 (x₁ τ) (x₂ τ) (m₁ τ) (n₁ τ) (m₂ τ) (n₂ τ))
        (fun _ ↦ 0) ht₀_lt hI3c.continuousOn
        (fun τ hτ ↦ (twoPeakon_I2_I3_hasDerivAt_on_Ioo hsol hsub τ hτ).2)
      have hI3_eq : twoPeakonI3 (x₁ t₀) (x₂ t₀) (m₁ t₀) (n₁ t₀) (m₂ t₀) (n₂ t₀) =
          twoPeakonI3 (x₁ 0) (x₂ 0) (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) := by
        rcases div_eq_zero_iff.mp hslope.symm with hdiff | hdiff <;> linarith
      have hI3_zero : twoPeakonI3 (x₁ t₀) (x₂ t₀) (m₁ t₀) (n₁ t₀) (m₂ t₀) (n₂ t₀) = 0 := by
        simp [twoPeakonI3, heq_t₀]
      linarith
    · linarith
    · set S : Set ℝ := Set.Icc 0 t ∩ { s | x₂ s ≤ x₁ s }
      have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hx2c hx1c)
      have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
      have hS_ne : S.Nonempty := ⟨t, ⟨ht_pos.le, le_rfl⟩, ht⟩
      set t₀ := sInf S
      have ht₀ : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have ht₀_gt : 0 < t₀ := by
        rcases eq_or_lt_of_le ht₀.1.1 with h0 | hgt
        · have hle0 : x₂ 0 ≤ x₁ 0 := h0 ▸ ht₀.2
          linarith
        · exact hgt
      have hsub : ∀ s ∈ Set.Ioo 0 t₀, x₁ s < x₂ s := by
        intro s hs
        by_contra hle
        push Not at hle
        have hsS : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans ht₀.1.2⟩, hle⟩
        linarith [csInf_le hS_bdd hsS, hs.2]
      have hseq : ∀ n : ℕ, t₀ - t₀ / (n + 2) ∈ Set.Ioo 0 t₀ := fun n ↦ by
        have hpos : (0 : ℝ) < n + 2 := by positivity
        have h1 : t₀ / (n + 2) > 0 := div_pos ht₀_gt hpos
        have h2 : t₀ / (n + 2) < t₀ := div_lt_self ht₀_gt (by linarith)
        exact ⟨by linarith, by linarith⟩
      have hle_t₀ : x₁ t₀ ≤ x₂ t₀ := by
        have htend1 : Tendsto (fun n : ℕ ↦ x₁ (t₀ - t₀ / ((n : ℝ) + 2))) atTop (𝓝 (x₁ t₀)) := by
          refine hx1c.continuousAt.tendsto.comp ?_
          have hzero : Tendsto (fun n : ℕ ↦ t₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [sub_zero] using tendsto_const_nhds.sub hzero
        have htend2 : Tendsto (fun n : ℕ ↦ x₂ (t₀ - t₀ / ((n : ℝ) + 2))) atTop (𝓝 (x₂ t₀)) := by
          refine hx2c.continuousAt.tendsto.comp ?_
          have hzero : Tendsto (fun n : ℕ ↦ t₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [sub_zero] using tendsto_const_nhds.sub hzero
        exact le_of_tendsto_of_tendsto htend1 htend2
          (Eventually.of_forall fun n ↦ (hsub _ (hseq n)).le)
      have hle_t₀' : x₂ t₀ ≤ x₁ t₀ := ht₀.2
      have heq_t₀ : x₂ t₀ - x₁ t₀ = 0 := by linarith
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun τ ↦ twoPeakonI3 (x₁ τ) (x₂ τ) (m₁ τ) (n₁ τ) (m₂ τ) (n₂ τ))
        (fun _ ↦ 0) ht₀_gt hI3c.continuousOn
        (fun τ hτ ↦ (twoPeakon_I2_I3_hasDerivAt_on_Ioo hsol hsub τ hτ).2)
      have hI3_eq : twoPeakonI3 (x₁ t₀) (x₂ t₀) (m₁ t₀) (n₁ t₀) (m₂ t₀) (n₂ t₀) =
          twoPeakonI3 (x₁ 0) (x₂ 0) (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) := by
        rcases div_eq_zero_iff.mp hslope.symm with hdiff | hdiff <;> linarith
      have hI3_zero : twoPeakonI3 (x₁ t₀) (x₂ t₀) (m₁ t₀) (n₁ t₀) (m₂ t₀) (n₂ t₀) = 0 := by
        simp [twoPeakonI3, heq_t₀]
      linarith
  have hI2_deriv : ∀ t : ℝ,
      HasDerivAt (fun τ ↦ twoPeakonI2 (x₁ τ) (x₂ τ) (m₁ τ) (n₁ τ) (m₂ τ) (n₂ τ)) 0 t := fun t ↦
    (twoPeakon_I2_I3_hasDerivAt_on_Ioo hsol (a := t - 1) (b := t + 1)
      (fun τ _ ↦ hord τ) t ⟨by linarith, by linarith⟩).1
  have hI3_deriv : ∀ t : ℝ,
      HasDerivAt (fun τ ↦ twoPeakonI3 (x₁ τ) (x₂ τ) (m₁ τ) (n₁ τ) (m₂ τ) (n₂ τ)) 0 t := fun t ↦
    (twoPeakon_I2_I3_hasDerivAt_on_Ioo hsol (a := t - 1) (b := t + 1)
      (fun τ _ ↦ hord τ) t ⟨by linarith, by linarith⟩).2
  refine ⟨hI3_pos, hord, twoPeakon_I1_conserved hsol, ?_, ?_⟩
  · intro t
    exact is_const_of_deriv_eq_zero (fun τ ↦ (hI2_deriv τ).differentiableAt)
      (fun τ ↦ (hI2_deriv τ).deriv) t 0
  · intro t
    exact is_const_of_deriv_eq_zero (fun τ ↦ (hI3_deriv τ).differentiableAt)
      (fun τ ↦ (hI3_deriv τ).deriv) t 0

end GlobalTwoPeakons

end

end Papers.arxiv_2509_14639
