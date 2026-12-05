module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb H. Chaudhry, Owen L. Lewis, Md Al
   Amin Molla, "Adjoint-based A Posteriori Error Analysis for Semi-explicit Index-1 and
   Hessenberg Index-2 Differential-Algebraic Equations", arXiv:2507.03712,
   https://arxiv.org/abs/2507.03712, DOI: https://doi.org/10.1007/s10543-026-01155-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03712.ErrorEstimates
public import PaperLib.NumericalAnalysis.Quadrature.IntervalMesh.CompositeRules

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# 5-Point Composite Gauss–Legendre Quadrature for Adjoint Error Estimates

Formalization of Section 5.2 (`paper_BIT.tex:979–995`) of `arXiv:2507.03712`:
`gaussLegendre5TimeInner`, degree `≤ 9` exactness (`compositeGaussLegendre_poly_exact 4`),
`O((T / N)^10)` convergence (`gaussLegendre_error_le_of_contDiff 4`), GL5 error estimators
(`adjointDAEEstimate*GL5`, `adjointODEEstimateGL5`), BDF-1 subinterval slope characterization,
perturbation bounds, exact unit effectivity recovery, and an unconditional non-vacuity witness.

## Source Notes

None.
-/

public section

namespace Papers.arxiv_2507_03712

open MeasureTheory NumericalAnalysis
open scoped InnerProductSpace Polynomial

/-! ### 1. 5-Point Composite Gauss–Legendre Time Inner Product -/

section QuadratureInner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Composite 5-point Gauss–Legendre quadrature (`M = 4`, `5` nodes per panel) over the uniform
`N`-subinterval mesh on `[0, T]` (`paper_BIT.tex:982, 992`). -/
noncomputable def gaussLegendre5TimeInner (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N)
    (a b : ℝ → H) : ℝ :=
  IntervalMesh.compositeGaussLegendre 4 (IntervalMesh.uniformPartition1D 0 T N hT hN)
    (fun t ↦ inner ℝ (a t) (b t))

/-- Definitional formula for `gaussLegendre5TimeInner`. -/
theorem gaussLegendre5TimeInner_def (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N) (a b : ℝ → H) :
    gaussLegendre5TimeInner T N hT hN a b = IntervalMesh.compositeGaussLegendre 4
      (IntervalMesh.uniformPartition1D 0 T N hT hN) (fun t ↦ inner ℝ (a t) (b t)) := by rfl

private theorem uniformPartition1D_left_eq (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N)
    (k : Fin (IntervalMesh.uniformPartition1D 0 T N hT hN).n) :
    (IntervalMesh.uniformPartition1D 0 T N hT hN).left k = uniformNode 0 T N k.1 := by
  rw [IntervalMesh.Partition1D.left_def, IntervalMesh.uniformPartition1D_node, uniformNode_def]
  simp only [Fin.val_castSucc]

private theorem uniformPartition1D_right_eq (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N)
    (k : Fin (IntervalMesh.uniformPartition1D 0 T N hT hN).n) :
    (IntervalMesh.uniformPartition1D 0 T N hT hN).right k =
      uniformNode 0 T N (k.1 + 1) := by
  rw [IntervalMesh.Partition1D.right_def, IntervalMesh.uniformPartition1D_node, uniformNode_def]
  simp only [Fin.val_succ]

private theorem uniformPartition1D_stepLen_eq (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N)
    (k : Fin (IntervalMesh.uniformPartition1D 0 T N hT hN).n) :
    (IntervalMesh.uniformPartition1D 0 T N hT hN).stepLen k = T / (N : ℝ) := by
  rw [IntervalMesh.uniformPartition1D_stepLen, sub_zero]

/-- Panel-sum expansion of `gaussLegendre5TimeInner` (`paper_BIT.tex:982, 992`). -/
theorem gaussLegendre5TimeInner_eq_sum (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N) (a b : ℝ → H) :
    gaussLegendre5TimeInner T N hT hN a b = ∑ k : Fin N, (Quadrature.gaussLegendreUnitRule
      4).evalInterval (uniformNode 0 T N k) (T / (N : ℝ)) (fun t ↦ inner ℝ (a t) (b t)) := by
  rw [gaussLegendre5TimeInner_def, IntervalMesh.compositeGaussLegendre_def]
  refine Finset.sum_equiv (finCongr (IntervalMesh.uniformPartition1D_n 0 T N hT hN))
    (fun _ ↦ iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) fun k _ ↦ ?_
  rw [uniformPartition1D_left_eq, uniformPartition1D_stepLen_eq]
  simp only [finCongr_apply, Fin.val_cast]

/-- Symmetry of `gaussLegendre5TimeInner`. -/
theorem gaussLegendre5TimeInner_comm (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N) (a b : ℝ → H) :
    gaussLegendre5TimeInner T N hT hN a b = gaussLegendre5TimeInner T N hT hN b a := by
  rw [gaussLegendre5TimeInner_def, gaussLegendre5TimeInner_def]
  congr 1; ext t; exact real_inner_comm _ _

@[simp, grind =] theorem gaussLegendre5TimeInner_zero_left (T : ℝ) (N : ℕ) (hT : 0 < T)
    (hN : 0 < N) (b : ℝ → H) : gaussLegendre5TimeInner T N hT hN (fun _ ↦ 0) b = 0 := by
  simp only [gaussLegendre5TimeInner_def, inner_zero_left,
    IntervalMesh.compositeGaussLegendre_const, smul_zero]

@[simp, grind =] theorem gaussLegendre5TimeInner_zero_right (T : ℝ) (N : ℕ) (hT : 0 < T)
    (hN : 0 < N) (a : ℝ → H) : gaussLegendre5TimeInner T N hT hN a (fun _ ↦ 0) = 0 := by
  rw [gaussLegendre5TimeInner_comm, gaussLegendre5TimeInner_zero_left]

/-- Every 5-point Gauss–Legendre node on panel `k` lies strictly in `(t_k, t_{k+1})`. -/
theorem gaussLegendrePanelNode_uniform_mem_Ioo (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N)
    (k : Fin N) (j : Fin 5) : uniformNode 0 T N k + (T / (N : ℝ)) *
      Quadrature.gaussLegendreUnitNodes 4 j ∈ Set.Ioo (uniformNode 0 T N k.castSucc)
        (uniformNode 0 T N k.succ) := by
  let k' : Fin (IntervalMesh.uniformPartition1D 0 T N hT hN).n :=
    finCongr (IntervalMesh.uniformPartition1D_n 0 T N hT hN).symm k
  have hk' : k'.1 = k.1 := by simp only [k', finCongr_apply, Fin.val_cast]
  have hmem := IntervalMesh.gaussLegendrePanelNode_mem_Ioo 4
    (IntervalMesh.uniformPartition1D 0 T N hT hN) k' j
  rw [IntervalMesh.gaussLegendrePanelNode_def, uniformPartition1D_left_eq,
    uniformPartition1D_right_eq, uniformPartition1D_stepLen_eq, hk'] at hmem
  simpa only [Fin.val_castSucc, Fin.val_succ] using hmem

end QuadratureInner

/-! ### 2. Polynomial Exactness (Degree ≤ 9) and O((T/N)^10) Convergence -/

section ExactnessAndConvergence

private theorem intervalIntegrable_uniform_of_cells {N : ℕ} {T : ℝ} {g : ℝ → ℝ}
    (hg : ∀ k : Fin N, IntervalIntegrable g volume (uniformNode 0 T N k.castSucc)
      (uniformNode 0 T N k.succ)) :
    IntervalIntegrable g volume (uniformNode 0 T N 0) (uniformNode 0 T N N) := by
  suffices h : ∀ m ≤ N, IntervalIntegrable g volume (uniformNode 0 T N 0) (uniformNode 0 T N m)
    from h N le_rfl
  intro m hm; induction m with
  | zero => exact IntervalIntegrable.refl
  | succ k ih => exact (ih (Nat.le_of_succ_le hm)).trans (hg ⟨k, hm⟩)

/-- Exactness of `gaussLegendre5TimeInner` for global degree `≤ 9` polynomials via
`IntervalMesh.compositeGaussLegendre_poly_exact 4`. -/
theorem gaussLegendre5TimeInner_eq_l2TimeInner_of_poly {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) {a b : ℝ → H}
    {p : ℝ[X]} (hp : p.natDegree ≤ 9)
    (hpoly : ∀ t ∈ Set.Icc (0 : ℝ) T, inner ℝ (a t) (b t) = p.eval t) :
    gaussLegendre5TimeInner T N hT hN a b = l2TimeInner 0 T a b := by
  let P := IntervalMesh.uniformPartition1D 0 T N hT hN
  rw [gaussLegendre5TimeInner_def, l2TimeInner_def]
  have hq : IntervalMesh.compositeGaussLegendre 4 P (fun t ↦ inner ℝ (a t) (b t)) =
      IntervalMesh.compositeGaussLegendre 4 P (fun t ↦ p.eval t) := by
    rw [IntervalMesh.compositeGaussLegendre_def, IntervalMesh.compositeGaussLegendre_def]
    refine Finset.sum_congr rfl fun k _ ↦ Quadrature.UnitRule.evalInterval_congr _ _ _ fun j ↦ ?_
    rw [Quadrature.gaussLegendreUnitRule_nodes]
    have hmem := P.Icc_cell_subset_Icc k (Set.Ioo_subset_Icc_self
      (IntervalMesh.gaussLegendrePanelNode_mem_Ioo 4 P k j))
    rw [IntervalMesh.gaussLegendrePanelNode_def] at hmem; exact hpoly _ hmem
  rw [hq, IntervalMesh.compositeGaussLegendre_poly_exact 4 P hp]
  exact (intervalIntegral.integral_congr fun t ht ↦ hpoly t (Set.uIcc_of_le hT.le ▸ ht)).symm

/-- Exactness of `gaussLegendre5TimeInner` for piecewise degree `≤ 9` polynomials on `(t_k,
t_{k+1})`. -/
theorem gaussLegendre5TimeInner_eq_l2TimeInner_of_piecewise_poly {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    {a b : ℝ → H} (hpoly : ∀ k : Fin N, ∃ p : ℝ[X], p.natDegree ≤ 9 ∧ ∀ t ∈ Set.Ioo
      (uniformNode 0 T N k.castSucc) (uniformNode 0 T N k.succ), inner ℝ (a t) (b t) = p.eval t) :
    gaussLegendre5TimeInner T N hT hN a b = l2TimeInner 0 T a b := by
  let P := IntervalMesh.uniformPartition1D 0 T N hT hN
  have hle : ∀ k : Fin N, uniformNode 0 T N k.castSucc ≤ uniformNode 0 T N k.succ := fun k ↦ by
    let k' : Fin P.n := finCongr (IntervalMesh.uniformPartition1D_n 0 T N hT hN).symm k
    have hk' : k'.1 = k.1 := by simp only [k', finCongr_apply, Fin.val_cast]
    have h := P.left_le_right k'
    rw [uniformPartition1D_left_eq, uniformPartition1D_right_eq, hk'] at h
    simpa only [Fin.val_castSucc, Fin.val_succ] using h
  have hint_full : IntervalIntegrable (fun t ↦ inner ℝ (a t) (b t)) volume 0 T := by
    have h := intervalIntegrable_uniform_of_cells fun k ↦ by
      obtain ⟨p, _, hp_eq⟩ := hpoly k
      exact (p.continuous.continuousOn.intervalIntegrable_of_Icc (hle k)).congr_uIoo
        fun t ht ↦ (hp_eq t (Set.uIoo_of_le (hle k) ▸ ht)).symm
    rwa [uniformNode_zero, uniformNode_self 0 T hN.ne'] at h
  rw [gaussLegendre5TimeInner_eq_sum, l2TimeInner_def, P.integral_eq_sum hint_full]
  refine Finset.sum_equiv (finCongr (IntervalMesh.uniformPartition1D_n 0 T N hT hN).symm)
    (fun _ ↦ iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) fun k _ ↦ ?_
  let k' : Fin P.n := finCongr (IntervalMesh.uniformPartition1D_n 0 T N hT hN).symm k
  have hk' : k'.1 = k.1 := by simp only [k', finCongr_apply, Fin.val_cast]
  obtain ⟨p, hp_deg, hp_eq⟩ := hpoly k
  have hquad : (Quadrature.gaussLegendreUnitRule 4).evalInterval (uniformNode 0 T N k)
      (T / (N : ℝ)) (fun t ↦ inner ℝ (a t) (b t)) = (Quadrature.gaussLegendreUnitRule
        4).evalInterval (uniformNode 0 T N k) (T / (N : ℝ)) (fun t ↦ p.eval t) :=
    Quadrature.UnitRule.evalInterval_congr _ _ _ fun j ↦ by
      rw [Quadrature.gaussLegendreUnitRule_nodes]
      exact hp_eq _ (gaussLegendrePanelNode_uniform_mem_Ioo T N hT hN k j)
  have hadd : uniformNode 0 T N k + T / (N : ℝ) = P.right k' := by
    rw [uniformPartition1D_right_eq, uniformNode_def, uniformNode_def, hk']
    simp only [Nat.cast_add, Nat.cast_one]; ring
  rw [hquad, (Quadrature.isExactOfDegree_gaussLegendreUnitRule 4).evalInterval_poly
    (uniformNode 0 T N k) (T / (N : ℝ)) hp_deg, hadd, uniformPartition1D_left_eq,
    uniformPartition1D_right_eq, hk']
  simpa only [Fin.val_castSucc, Fin.val_succ] using
    (intervalIntegral.integral_congr_Ioo_of_le (hle k) hp_eq).symm

/-- `O((T / N)^10)` convergence bound for `gaussLegendre5TimeInner` via
`IntervalMesh.gaussLegendre_error_le_of_contDiff 4` and `uniformPartition1D_meshSize`. -/
theorem abs_l2TimeInner_sub_gaussLegendre5TimeInner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T B : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) {a b : ℝ → H}
    (hf : ContDiff ℝ 10 (fun t ↦ inner ℝ (a t) (b t)))
    (hB : ∀ ξ ∈ Set.Icc (0 : ℝ) T, |iteratedDeriv 10 (fun t ↦ inner ℝ (a t) (b t)) ξ| ≤ B) :
    |l2TimeInner 0 T a b - gaussLegendre5TimeInner T N hT hN a b| ≤
      (T * (T / (N : ℝ)) ^ 10 / ((10 : ℕ).factorial : ℝ)) * (∫ τ in (0 : ℝ)..1,
        (Lagrange.nodal Finset.univ (Quadrature.gaussLegendreUnitNodes 4)).eval τ ^ 2) * B := by
  let P := IntervalMesh.uniformPartition1D 0 T N hT hN
  have hle := IntervalMesh.gaussLegendre_error_le_of_contDiff 4 P hf hB
  rw [(IntervalMesh.uniformPartition1D_meshSize 0 T N hT hN).trans (by rw [sub_zero]),
    sub_zero] at hle
  rw [gaussLegendre5TimeInner_def, l2TimeInner_def]; exact hle

end ExactnessAndConvergence

/-! ### 3. 5-Point Gauss–Legendre Estimators and BDF-1 Subinterval Slope -/

section GL5Estimators
variable {n m : ℕ}

section DAEGL5Defs
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
  (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N) (y0 : EuclideanSpace ℝ (Fin n))
  (Y : ℝ → EuclideanSpace ℝ (Fin n)) (Z : ℝ → EuclideanSpace ℝ (Fin m))
  (φyBar : ℝ → EuclideanSpace ℝ (Fin n)) (φzBar : ℝ → EuclideanSpace ℝ (Fin m))

/-- 5-point Gauss–Legendre counterpart of `adjointDAEEstimateInterval` (`paper_BIT.tex:980–993`).
-/
noncomputable def adjointDAEEstimateIntervalGL5 : ℝ :=
  inner ℝ (φyBar 0) (y0 - Y 0) + gaussLegendre5TimeInner T N hT hN φyBar
    (fun t ↦ f (Y t) (Z t) t - deriv Y t) + gaussLegendre5TimeInner T N hT hN φzBar
    (fun t ↦ g (Y t) (Z t) t)

/-- Definitional formula for `adjointDAEEstimateIntervalGL5`. -/
theorem adjointDAEEstimateIntervalGL5_def : adjointDAEEstimateIntervalGL5 f g T N hT hN y0 Y Z
    φyBar φzBar = inner ℝ (φyBar 0) (y0 - Y 0) + gaussLegendre5TimeInner T N hT hN φyBar
      (fun t ↦ f (Y t) (Z t) t - deriv Y t) + gaussLegendre5TimeInner T N hT hN φzBar
      (fun t ↦ g (Y t) (Z t) t) := by rfl

/-- 5-point Gauss–Legendre counterpart of `adjointDAEEstimateIndex1Terminal`
(`paper_BIT.tex:980–993`). -/
noncomputable def adjointDAEEstimateIndex1TerminalGL5 : ℝ :=
  inner ℝ (φyBar 0) (y0 - Y 0) + gaussLegendre5TimeInner T N hT hN φyBar
    (fun t ↦ f (Y t) (Z t) t - deriv Y t) + gaussLegendre5TimeInner T N hT hN φzBar
    (fun t ↦ g (Y t) (Z t) t)

/-- Definitional formula for `adjointDAEEstimateIndex1TerminalGL5`. -/
theorem adjointDAEEstimateIndex1TerminalGL5_def : adjointDAEEstimateIndex1TerminalGL5 f g T N
    hT hN y0 Y Z φyBar φzBar = inner ℝ (φyBar 0) (y0 - Y 0) + gaussLegendre5TimeInner T N hT hN
      φyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t) + gaussLegendre5TimeInner T N hT hN φzBar
      (fun t ↦ g (Y t) (Z t) t) := by rfl

end DAEGL5Defs

section Index2GL5Defs
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)) (T : ℝ) (N : ℕ) (hT : 0 < T)
  (hN : 0 < N) (y0 : EuclideanSpace ℝ (Fin n)) (Y : ℝ → EuclideanSpace ℝ (Fin n))
  (Z : ℝ → EuclideanSpace ℝ (Fin m))

/-- 5-point Gauss–Legendre counterpart of `adjointDAEEstimateIndex2Terminal`
(`paper_BIT.tex:980–993`). -/
noncomputable def adjointDAEEstimateIndex2TerminalGL5 (ζz : EuclideanSpace ℝ (Fin m))
    (φyBar : ℝ → EuclideanSpace ℝ (Fin n)) (φzBar : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  inner ℝ (φyBar 0) (y0 - Y 0) + gaussLegendre5TimeInner T N hT hN φyBar
    (fun t ↦ f (Y t) (Z t) t - deriv Y t) + gaussLegendre5TimeInner T N hT hN φzBar
    (fun t ↦ g (Y t) t) - inner ℝ ((hessenbergFDerivY g (Y T) T).adjoint (Ring.inverse
      (((daeFDerivZ f (Y T) (Z T) T).adjoint).comp ((hessenbergFDerivY g (Y T) T).adjoint)) ζz))
    (f (Y T) (Z T) T - deriv Y T) - inner ℝ (Ring.inverse (((daeFDerivZ f (Y T) (Z T)
      T).adjoint).comp ((hessenbergFDerivY g (Y T) T).adjoint)) ζz) (deriv (fun t ↦ g (Y t) t) T)

/-- Definitional formula for `adjointDAEEstimateIndex2TerminalGL5`. -/
theorem adjointDAEEstimateIndex2TerminalGL5_def (ζz : EuclideanSpace ℝ (Fin m))
    (φyBar : ℝ → EuclideanSpace ℝ (Fin n)) (φzBar : ℝ → EuclideanSpace ℝ (Fin m)) :
    adjointDAEEstimateIndex2TerminalGL5 f g T N hT hN y0 Y Z ζz φyBar φzBar = inner ℝ (φyBar 0)
      (y0 - Y 0) + gaussLegendre5TimeInner T N hT hN φyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t)
      + gaussLegendre5TimeInner T N hT hN φzBar (fun t ↦ g (Y t) t) - inner ℝ ((hessenbergFDerivY
      g (Y T) T).adjoint (Ring.inverse (((daeFDerivZ f (Y T) (Z T) T).adjoint).comp
      ((hessenbergFDerivY g (Y T) T).adjoint)) ζz)) (f (Y T) (Z T) T - deriv Y T) - inner ℝ
      (Ring.inverse (((daeFDerivZ f (Y T) (Z T) T).adjoint).comp
      ((hessenbergFDerivY g (Y T) T).adjoint)) ζz) (deriv (fun t ↦ g (Y t) t) T) := by rfl

@[simp, grind =] theorem adjointDAEEstimateIndex2TerminalGL5_zero_ζz
    (φyBar : ℝ → EuclideanSpace ℝ (Fin n)) (φzBar : ℝ → EuclideanSpace ℝ (Fin m)) :
    adjointDAEEstimateIndex2TerminalGL5 f g T N hT hN y0 Y Z 0 φyBar φzBar =
      adjointDAEEstimateIntervalGL5 f (fun u _ t ↦ g u t) T N hT hN y0 Y Z φyBar φzBar := by
  simp [adjointDAEEstimateIndex2TerminalGL5_def, adjointDAEEstimateIntervalGL5_def]

end Index2GL5Defs

section ODEGL5Defs
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
  (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N) (y0 : EuclideanSpace ℝ (Fin n))
  (z0 : EuclideanSpace ℝ (Fin m)) (Y : ℝ → EuclideanSpace ℝ (Fin n))
  (Z : ℝ → EuclideanSpace ℝ (Fin m)) (νyBar : ℝ → EuclideanSpace ℝ (Fin n))
  (νzBar : ℝ → EuclideanSpace ℝ (Fin m))

/-- 5-point Gauss–Legendre counterpart of `adjointODEEstimate` (`paper_BIT.tex:980–993`). -/
noncomputable def adjointODEEstimateGL5 : ℝ :=
  inner ℝ (νyBar 0) (y0 - Y 0) + inner ℝ (νzBar 0) (z0 - Z 0) +
    gaussLegendre5TimeInner T N hT hN νyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t) +
    gaussLegendre5TimeInner T N hT hN νzBar (fun t ↦ h (Y t) (Z t) t - deriv Z t)

/-- Definitional formula for `adjointODEEstimateGL5`. -/
theorem adjointODEEstimateGL5_def : adjointODEEstimateGL5 f h T N hT hN y0 z0 Y Z νyBar νzBar =
    inner ℝ (νyBar 0) (y0 - Y 0) + inner ℝ (νzBar 0) (z0 - Z 0) + gaussLegendre5TimeInner T N hT hN
      νyBar (fun t ↦ f (Y t) (Z t) t - deriv Y t) + gaussLegendre5TimeInner T N hT hN νzBar
      (fun t ↦ h (Y t) (Z t) t - deriv Z t) := by rfl

end ODEGL5Defs
end GL5Estimators

section BDF1QuadratureSlope

/-- At each interior 5-point Gauss–Legendre node, `deriv (bdf1Interp T YNodes)` equals the
constant subinterval finite-difference slope `(T / N)⁻¹ • (YNodes k.succ - YNodes k.castSucc)`. -/
theorem deriv_bdf1Interp_at_gaussLegendre_node {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (YNodes : Fin (N + 1) → H)
    (k : Fin N) (j : Fin 5) : deriv (bdf1Interp T YNodes) (uniformNode 0 T N k + (T / (N : ℝ)) *
      Quadrature.gaussLegendreUnitNodes 4 j) = (T / (N : ℝ))⁻¹ •
        (YNodes k.succ - YNodes k.castSucc) :=
  (hasDerivAt_bdf1Interp_of_mem_Ioo hT hN YNodes k
    (gaussLegendrePanelNode_uniform_mem_Ioo T N hT hN k j)).deriv

/-- BDF-1 subinterval slope characterization: `gaussLegendre5TimeInner` on a residual
`F t - deriv (bdf1Interp T YNodes) t` uses only the constant slope on each `(t_k, t_{k+1})`. -/
theorem gaussLegendre5TimeInner_bdf1_deriv_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 0 < N) (a F : ℝ → H)
    (YNodes : Fin (N + 1) → H) :
    gaussLegendre5TimeInner T N hT hN a (fun t ↦ F t - deriv (bdf1Interp T YNodes) t) =
      ∑ k : Fin N, (Quadrature.gaussLegendreUnitRule 4).evalInterval (uniformNode 0 T N k)
        (T / (N : ℝ)) (fun t ↦ inner ℝ (a t)
          (F t - (T / (N : ℝ))⁻¹ • (YNodes k.succ - YNodes k.castSucc))) := by
  rw [gaussLegendre5TimeInner_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Quadrature.UnitRule.evalInterval_congr _ _ _ fun j ↦ ?_
  rw [Quadrature.gaussLegendreUnitRule_nodes,
    deriv_bdf1Interp_at_gaussLegendre_node hT hN YNodes k j]

end BDF1QuadratureSlope

/-! ### 4. Quadrature Perturbation Bounds and Exact Unit Effectivity Recovery -/

section PerturbationAndRecovery
variable {n m : ℕ}

private theorem abs_pair_sub_le {b₀ x₁ y₁ x₂ y₂ e₁ e₂ : ℝ} (h1 : |x₁ - y₁| ≤ e₁)
    (h2 : |x₂ - y₂| ≤ e₂) : |(b₀ + x₁ + x₂) - (b₀ + y₁ + y₂)| ≤ e₁ + e₂ := by
  rw [show (b₀ + x₁ + x₂) - (b₀ + y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) from by ring]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Quadrature perturbation bound for `adjointDAEEstimateInterval` vs.
`adjointDAEEstimateIntervalGL5` on `C^10` residual integrands. -/
theorem abs_adjointDAEEstimateInterval_sub_GL5_le {T Bf Bg : ℝ} {N : ℕ} (hT : 0 < T)
    (hN : 0 < N) {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ →
      EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ →
      EuclideanSpace ℝ (Fin m)} (y0 : EuclideanSpace ℝ (Fin n)) {Y φyBar : ℝ →
      EuclideanSpace ℝ (Fin n)} {Z φzBar : ℝ → EuclideanSpace ℝ (Fin m)}
    (hf_cd : ContDiff ℝ 10 (fun t ↦ inner ℝ (φyBar t) (f (Y t) (Z t) t - deriv Y t)))
    (hg_cd : ContDiff ℝ 10 (fun t ↦ inner ℝ (φzBar t) (g (Y t) (Z t) t)))
    (hBf : ∀ ξ ∈ Set.Icc (0 : ℝ) T, |iteratedDeriv 10 (fun t ↦ inner ℝ (φyBar t)
      (f (Y t) (Z t) t - deriv Y t)) ξ| ≤ Bf) (hBg : ∀ ξ ∈ Set.Icc (0 : ℝ) T,
      |iteratedDeriv 10 (fun t ↦ inner ℝ (φzBar t) (g (Y t) (Z t) t)) ξ| ≤ Bg) :
    |adjointDAEEstimateInterval f g T y0 Y Z φyBar φzBar -
        adjointDAEEstimateIntervalGL5 f g T N hT hN y0 Y Z φyBar φzBar| ≤
      (T * (T / (N : ℝ)) ^ 10 / ((10 : ℕ).factorial : ℝ)) * (∫ τ in (0 : ℝ)..1,
        (Lagrange.nodal Finset.univ (Quadrature.gaussLegendreUnitNodes 4)).eval τ ^ 2) * Bf +
      (T * (T / (N : ℝ)) ^ 10 / ((10 : ℕ).factorial : ℝ)) * (∫ τ in (0 : ℝ)..1,
        (Lagrange.nodal Finset.univ (Quadrature.gaussLegendreUnitNodes 4)).eval τ ^ 2) * Bg := by
  rw [adjointDAEEstimateInterval_def, adjointDAEEstimateIntervalGL5_def]
  exact abs_pair_sub_le (abs_l2TimeInner_sub_gaussLegendre5TimeInner_le hT hN hf_cd hBf)
    (abs_l2TimeInner_sub_gaussLegendre5TimeInner_le hT hN hg_cd hBg)

/-- Quadrature perturbation bound for `adjointODEEstimate` vs. `adjointODEEstimateGL5` on `C^10`
residual integrands. -/
theorem abs_adjointODEEstimate_sub_GL5_le {T Bf Bh : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    (y0 : EuclideanSpace ℝ (Fin n)) (z0 : EuclideanSpace ℝ (Fin m))
    {Y νyBar : ℝ → EuclideanSpace ℝ (Fin n)} {Z νzBar : ℝ → EuclideanSpace ℝ (Fin m)}
    (hf_cd : ContDiff ℝ 10 (fun t ↦ inner ℝ (νyBar t) (f (Y t) (Z t) t - deriv Y t)))
    (hh_cd : ContDiff ℝ 10 (fun t ↦ inner ℝ (νzBar t) (h (Y t) (Z t) t - deriv Z t)))
    (hBf : ∀ ξ ∈ Set.Icc (0 : ℝ) T, |iteratedDeriv 10 (fun t ↦ inner ℝ (νyBar t)
      (f (Y t) (Z t) t - deriv Y t)) ξ| ≤ Bf) (hBh : ∀ ξ ∈ Set.Icc (0 : ℝ) T,
      |iteratedDeriv 10 (fun t ↦ inner ℝ (νzBar t) (h (Y t) (Z t) t - deriv Z t)) ξ| ≤ Bh) :
    |adjointODEEstimate f h T y0 z0 Y Z νyBar νzBar -
        adjointODEEstimateGL5 f h T N hT hN y0 z0 Y Z νyBar νzBar| ≤
      (T * (T / (N : ℝ)) ^ 10 / ((10 : ℕ).factorial : ℝ)) * (∫ τ in (0 : ℝ)..1,
        (Lagrange.nodal Finset.univ (Quadrature.gaussLegendreUnitNodes 4)).eval τ ^ 2) * Bf +
      (T * (T / (N : ℝ)) ^ 10 / ((10 : ℕ).factorial : ℝ)) * (∫ τ in (0 : ℝ)..1,
        (Lagrange.nodal Finset.univ (Quadrature.gaussLegendreUnitNodes 4)).eval τ ^ 2) * Bh := by
  rw [adjointODEEstimate_def, adjointODEEstimateGL5_def]
  exact abs_pair_sub_le (abs_l2TimeInner_sub_gaussLegendre5TimeInner_le hT hN hf_cd hBf)
    (abs_l2TimeInner_sub_gaussLegendre5TimeInner_le hT hN hh_cd hBh)

/-- Exact unit effectivity recovery (`effectivityRatio = 1`) for `adjointDAEEstimateIntervalGL5`
on piecewise (or global) degree `≤ 9` polynomial residual integrands. -/
theorem effectivityRatio_adjointDAEEstimateIntervalGL5_eq_one_of_poly {K N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (hN : 0 < N) (nodes : Fin (K + 1) → ℝ)
    (hf : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      f p.1 p.2.1 p.2.2)) (hg : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × ℝ ↦ g p.1 p.2.1 p.2.2)) {y Y ψy φy : ℝ →
      EuclideanSpace ℝ (Fin n)} {z Z ψz φz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t) (hz_cont : ContinuousOn z
      (Set.Icc 0 T)) (hsol : IsSemiExplicitDAESol f g T y z) (hY_cont : ContinuousOn Y
      (Set.Icc 0 T)) (hZ_cont : ContinuousOn Z (Set.Icc 0 T)) (hY_c1 : ∀ k : Fin K, ∃ dY : ℝ →
      EuclideanSpace ℝ (Fin n), ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hφy_cont : ContinuousOn φy (Set.Icc 0 T)) (hφz_cont : ContinuousOn φz (Set.Icc 0 T))
    (hφy_diff : ∀ k : Fin K, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), DifferentiableAt ℝ
      φy t) (hadj : IsPiecewiseAdjointDAESol f g T nodes y Y z Z ψy ψz φy φz) (hφyT : φy T = 0)
    (hf_poly : ∀ k : Fin N, ∃ p : ℝ[X], p.natDegree ≤ 9 ∧ ∀ t ∈ Set.Ioo
      (uniformNode 0 T N k.castSucc) (uniformNode 0 T N k.succ), inner ℝ (φy t) (f (Y t) (Z t) t -
        deriv Y t) = p.eval t) (hg_poly : ∀ k : Fin N, ∃ q : ℝ[X], q.natDegree ≤ 9 ∧ ∀ t ∈ Set.Ioo
      (uniformNode 0 T N k.castSucc) (uniformNode 0 T N k.succ), inner ℝ (φz t) (g (Y t) (Z t) t) =
        q.eval t) (herr : qoiIntervalError T ψy ψz y Y z Z ≠ 0) :
    effectivityRatio (adjointDAEEstimateIntervalGL5 f g T N hT hN (y 0) Y Z φy φz)
      (qoiIntervalError T ψy ψz y Y z Z) = 1 := by
  rw [adjointDAEEstimateIntervalGL5_def,
    gaussLegendre5TimeInner_eq_l2TimeInner_of_piecewise_poly hT hN hf_poly,
    gaussLegendre5TimeInner_eq_l2TimeInner_of_piecewise_poly hT hN hg_poly,
    ← adjointDAEEstimateInterval_def]
  exact effectivityRatio_adjointDAEEstimateInterval_eq_one hf hg hy_diff hz_cont hsol hY_cont
    hZ_cont hY_c1 hψy_cont hψz_cont hφy_cont hφz_cont hφy_diff hadj hφyT herr

/-- Exact unit effectivity recovery (`effectivityRatio = 1`) for `adjointODEEstimateGL5` on
piecewise (or global) degree `≤ 9` polynomial residual integrands. -/
theorem effectivityRatio_adjointODEEstimateGL5_eq_one_of_poly {K N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {T : ℝ} (hT : 0 < T) (hN : 0 < N) (nodes : Fin (K + 1) → ℝ)
    (hf : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      f p.1 p.2.1 p.2.2)) (hh : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) × ℝ ↦ h p.1 p.2.1 p.2.2)) {y Y ψy νy : ℝ →
      EuclideanSpace ℝ (Fin n)} {z Z ψz νz : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_diff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ y t) (hz_diff : ∀ t ∈ Set.Icc (0 : ℝ)
      T, DifferentiableAt ℝ z t) (hode : ∀ t ∈ Set.Icc (0 : ℝ) T, deriv y t = f (y t) (z t) t ∧
      deriv z t = h (y t) (z t) t) (hY_cont : ContinuousOn Y (Set.Icc 0 T))
    (hZ_cont : ContinuousOn Z (Set.Icc 0 T)) (hY_c1 : ∀ k : Fin K, ∃ dY : ℝ → EuclideanSpace ℝ
      (Fin n), ContinuousOn dY (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧ ∀ t ∈ Set.Ioo
      (nodes k.castSucc) (nodes k.succ), HasDerivAt Y (dY t) t) (hZ_c1 : ∀ k : Fin K, ∃ dZ : ℝ →
      EuclideanSpace ℝ (Fin m), ContinuousOn dZ (Set.Icc (nodes k.castSucc) (nodes k.succ)) ∧
      ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), HasDerivAt Z (dZ t) t)
    (hψy_cont : ContinuousOn ψy (Set.Icc 0 T)) (hψz_cont : ContinuousOn ψz (Set.Icc 0 T))
    (hνy_cont : ContinuousOn νy (Set.Icc 0 T)) (hνz_cont : ContinuousOn νz (Set.Icc 0 T))
    (hνy_diff : ∀ k : Fin K, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ), DifferentiableAt ℝ
      νy t) (hνz_diff : ∀ k : Fin K, ∀ t ∈ Set.Ioo (nodes k.castSucc) (nodes k.succ),
      DifferentiableAt ℝ νz t) (hadj : IsPiecewiseAdjointODESol f h T nodes y Y z Z ψy ψz νy νz)
    (hνyT : νy T = 0) (hνzT : νz T = 0)
    (hf_poly : ∀ k : Fin N, ∃ p : ℝ[X], p.natDegree ≤ 9 ∧ ∀ t ∈ Set.Ioo
      (uniformNode 0 T N k.castSucc) (uniformNode 0 T N k.succ), inner ℝ (νy t) (f (Y t) (Z t) t -
        deriv Y t) = p.eval t) (hh_poly : ∀ k : Fin N, ∃ q : ℝ[X], q.natDegree ≤ 9 ∧ ∀ t ∈ Set.Ioo
      (uniformNode 0 T N k.castSucc) (uniformNode 0 T N k.succ), inner ℝ (νz t) (h (Y t) (Z t) t -
        deriv Z t) = q.eval t) (herr : qoiIntervalError T ψy ψz y Y z Z ≠ 0) :
    effectivityRatio (adjointODEEstimateGL5 f h T N hT hN (y 0) (z 0) Y Z νy νz)
      (qoiIntervalError T ψy ψz y Y z Z) = 1 := by
  rw [adjointODEEstimateGL5_def,
    gaussLegendre5TimeInner_eq_l2TimeInner_of_piecewise_poly hT hN hf_poly,
    gaussLegendre5TimeInner_eq_l2TimeInner_of_piecewise_poly hT hN hh_poly,
    ← adjointODEEstimate_def]
  exact effectivityRatio_adjointODEEstimate_interval_eq_one hf hh hy_diff hz_diff hode hY_cont
    hZ_cont hY_c1 hZ_c1 hψy_cont hψz_cont hνy_cont hνz_cont hνy_diff hνz_diff hadj hνyT hνzT herr

end PerturbationAndRecovery

/-! ### 5. Unconditional Non-Vacuity Witness for 5-Point Gauss–Legendre Recovery -/

section NonVacuityGL5

private theorem bdf1Interp_unit_from_zero {n : ℕ} (v1 : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : 0 ≤ t) : bdf1Interp 1 (![(0 : EuclideanSpace ℝ (Fin n)), v1]) t = t • v1 := by
  have h0 : uniformNode 0 1 1 0 = 0 := uniformNode_zero 0 1 1
  have h1 : uniformNode 0 1 1 1 = 1 := uniformNode_self 0 1 one_ne_zero
  rw [bdf1Interp_def, piecewiseLinearInterp_succ]
  simp only [Function.comp_apply, Fin.last_zero, Fin.castSucc_zero, Matrix.cons_val_zero,
    piecewiseLinearInterp_zero]
  change (if t ≤ uniformNode 0 1 1 0 then 0 else 0 + ((t - uniformNode 0 1 1 0) /
    (uniformNode 0 1 1 1 - uniformNode 0 1 1 0)) • (v1 - 0)) = t • v1
  rw [h0, h1]; split_ifs with hle
  · simp [le_antisymm hle ht]
  · simp

private theorem integral_unit_quad (a b c : ℝ) :
    (∫ t in (0 : ℝ)..1, a * t ^ 2 + b * t + c) = a / 3 + b / 2 + c := by
  have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ ↦ a / 3 * s ^ 3 + b / 2 * s ^ 2 + c * s) (a * t ^ 2 + b * t + c) t := by
    intro t _
    have h3 := (hasDerivAt_pow 3 t).const_mul (a / 3)
    have h2 := (hasDerivAt_pow 2 t).const_mul (b / 2)
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hsum : HasDerivAt (fun s : ℝ ↦ a / 3 * s ^ 3 + b / 2 * s ^ 2 + c * s)
        (a / 3 * (↑3 * t ^ (3 - 1)) + b / 2 * (↑2 * t ^ (2 - 1)) + c) t :=
      (h3.add h2).add h1
    convert hsum using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]; ring

/-- Unconditional non-degenerate witness (`n = 2, m = 1, T = 1, N = 1`) for a genuine Hessenberg
index-2 DAE (`IsUnit (g_y f_z)` everywhere) with BDF-1 discretization, nonzero QoI error
(`5 / 6 ≠ 0`), and exact unit 5-point Gauss–Legendre effectivity ratio (`= 1`). -/
theorem exists_nondegenerate_adjoint_dae_index2_GL5_effectivity_eq_one :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 1))
      (y : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → EuclideanSpace ℝ (Fin 1))
      (YNodes : Fin 2 → EuclideanSpace ℝ (Fin 2)) (ZNodes : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (ψy φy : ℝ → EuclideanSpace ℝ (Fin 2)) (ψz φz : ℝ → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        f p.1 p.2.1 p.2.2) ∧ ContDiff ℝ 2 (Function.uncurry g) ∧
      IsHessenbergDAESol f g 1 y z ∧ IsConsistentIndex2IC f g (y 0) (z 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit ((hessenbergFDerivY g (y t) t).comp
        (daeFDerivZ f (y t) (z t) t))) ∧ IsBDF1HessenbergChain f g 1 YNodes ZNodes ∧
      IsAdjointDAESol f (fun u _ t ↦ g u t) 1 y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes)
        ψy ψz φy φz ∧ φy 1 = 0 ∧ y 1 ≠ bdf1Interp 1 YNodes 1 ∧ z 1 ≠ bdf1Interp 1 ZNodes 1 ∧
      qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) ≠ 0 ∧
      effectivityRatio (adjointDAEEstimateIntervalGL5 f (fun u _ t ↦ g u t) 1 1 zero_lt_one
        Nat.one_pos (y 0) (bdf1Interp 1 YNodes) (bdf1Interp 1 ZNodes) φy φz)
        (qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes)) = 1 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let π0_1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π0_2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun _ v t ↦ (v 0) • e0 + (2 * t) • e1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 1) := fun u t ↦ (u 0 - t ^ 2) • u0
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t ^ 2 • e0 + t ^ 2 • e1
  let z : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (2 * t) • u0
  let Y1 : EuclideanSpace ℝ (Fin 2) := e0 + (2 : ℝ) • e1
  let YNodes : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, Y1]
  let ZNodes : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, u0]
  let ψy : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e0 - e1
  let ψz : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let φy : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t - 1) • e1
  let φz : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ u0
  let Lfz := π0_1.smulRight e0; let Lgy := π0_2.smulRight u0
  have he00 : inner ℝ e0 e0 = 1 := by simp [e0]
  have he11 : inner ℝ e1 e1 = 1 := by simp [e1]
  have he01 : inner ℝ e0 e1 = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm, he01]
  have hu00 : inner ℝ u0 u0 = 1 := by simp [u0]
  have hf_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
      f p.1 p.2.1 p.2.2) := ((π0_1.contDiff.comp (contDiff_fst.comp contDiff_snd)).smul
        contDiff_const).add ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).smul
        contDiff_const)
  have hg_cd : ContDiff ℝ 2 (Function.uncurry g) :=
    ((π0_2.contDiff.comp contDiff_fst).sub (contDiff_snd.pow 2)).smul contDiff_const
  have hgy : ∀ u t, hessenbergFDerivY g u t = Lgy := fun _ t ↦ by
    rw [hessenbergFDerivY_def, show (fun w ↦ g w t) = fun w ↦ Lgy w + (-t ^ 2) • u0 from
      funext fun w ↦ by simp [g, Lgy, π0_2, sub_eq_add_neg, add_smul]]
    exact (Lgy.hasFDerivAt.add_const _).fderiv
  have hfy : ∀ u w t, daeFDerivY f u w t = 0 := fun _ _ _ ↦ by
    rw [daeFDerivY_def]; exact fderiv_const_apply _
  have hfz : ∀ u w t, daeFDerivZ f u w t = Lfz := fun _ _ t ↦ by
    rw [daeFDerivZ_def]; exact (Lfz.hasFDerivAt.add_const ((2 * t) • e1)).fderiv
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (f (y t) (z t) t) t := fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1; simp
    convert (h2.smul_const e0).add (h2.smul_const e1) using 1
    dsimp only [f]; rw [show (z t) 0 = 2 * t by simp [z, u0]]
  have hsol : IsHessenbergDAESol f g 1 y z := fun t _ ↦ ⟨(hy_deriv t).deriv, by
    dsimp only [g]; rw [show (y t) 0 = t ^ 2 by simp [y, e0, e1], sub_self, zero_smul]⟩
  have hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit ((hessenbergFDerivY g (y t) t).comp
      (daeFDerivZ f (y t) (z t) t)) := fun t _ ↦ by
    rw [hgy, hfz]; exact (show Lgy.comp Lfz = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
      from by ext w i; fin_cases i; simp [Lgy, Lfz, π0_1, π0_2, e0, u0]) ▸ isUnit_one
  have hchain : IsBDF1HessenbergChain f g 1 YNodes ZNodes := fun k ↦ by
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    have ht1 : uniformNode 0 1 1 ((0 : Fin 1).succ : ℕ) = 1 := uniformNode_self 0 1 one_ne_zero
    have hY0 : YNodes (0 : Fin 1).castSucc = 0 := rfl
    have hY1 : YNodes (0 : Fin 1).succ = Y1 := rfl
    have hZ1 : ZNodes (0 : Fin 1).succ = u0 := rfl
    rw [ht1, hY0, hY1, hZ1]; refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> simp [Y1, f, e0, e1, u0]
    · ext i; fin_cases i; simp [Y1, g, e0, e1, u0]
  have hadj : IsAdjointDAESol f (fun u _ t ↦ g u t) 1 y (bdf1Interp 1 YNodes)
      z (bdf1Interp 1 ZNodes) ψy ψz φy φz := fun t _ ↦ by
    have hf_aff : ∀ u v, f u v t = (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) u + Lfz v +
        (2 * t) • e1 := fun _ _ ↦ by simp [f, Lfz, π0_1]
    have hLgy_adj : Lgy.adjoint (φz t) = e0 := by
      apply ext_inner_right ℝ; intro v; rw [ContinuousLinearMap.adjoint_inner_left]
      dsimp only [Lgy, φz, π0_2, e0, ContinuousLinearMap.smulRight_apply]
      rw [real_inner_smul_right, hu00, EuclideanSpace.inner_single_left]; simp
    have hLfz_adj : Lfz.adjoint (φy t) = 0 := by
      apply ext_inner_right ℝ; intro w
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      dsimp only [Lfz, φy, π0_1, ContinuousLinearMap.smulRight_apply]
      rw [real_inner_smul_left, real_inner_smul_right, he10, mul_zero, mul_zero]
    rw [secantBarFst_eq_daeFDerivY_of_affine hf_aff, hfy,
      secantBarSnd_eq_daeFDerivZ_of_affine hf_aff, hfz, secantBarFst_const_snd,
      secantBarHessenberg_eq_hessenbergFDerivY_of_affine (L := Lgy) (c := (-t ^ 2) • u0)
        (fun u ↦ by simp [g, Lgy, π0_2, sub_eq_add_neg, add_smul]), hgy,
      secantBarSnd_const_snd]
    simp only [map_zero, zero_apply, zero_add, add_zero, hLgy_adj, hLfz_adj,
      show deriv φy t = e1 from by
        simpa using (((hasDerivAt_id t).sub_const (1 : ℝ)).smul_const e1).deriv]
    exact ⟨by dsimp only [ψy]; abel, by simp [ψz]⟩
  have herr_val : qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) =
      5 / 6 := by
    rw [qoiIntervalError_def, l2TimeInner_def, l2TimeInner_def]
    have hcongr : Set.EqOn (fun t ↦ inner ℝ (y t - bdf1Interp 1 YNodes t) (ψy t))
        (fun t ↦ (-2) * t ^ 2 + 3 * t + 0) (Set.uIcc 0 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht; dsimp only [YNodes]
      have hdiff : y t - t • Y1 = (t ^ 2 - t) • e0 + (t ^ 2 - 2 * t) • e1 := by
        dsimp only [y, Y1]; rw [smul_add, smul_smul, mul_comm t 2, sub_smul, sub_smul]; abel
      rw [bdf1Interp_unit_from_zero Y1 ht.1, hdiff]
      dsimp only [ψy]; simp only [inner_add_left, inner_sub_right, inner_neg_right,
        real_inner_smul_left, he00, he01, he10, he11]; ring
    rw [show (∫ t in (0 : ℝ)..1, inner ℝ (z t - bdf1Interp 1 ZNodes t) (ψz t)) = 0 by simp [ψz],
      add_zero, intervalIntegral.integral_congr hcongr, integral_unit_quad]; norm_num
  have herr : qoiIntervalError 1 ψy ψz y (bdf1Interp 1 YNodes) z (bdf1Interp 1 ZNodes) ≠ 0 := by
    rw [herr_val]; norm_num
  have hest_val : adjointDAEEstimateIntervalGL5 f (fun u _ t ↦ g u t) 1 1 zero_lt_one Nat.one_pos
      (y 0) (bdf1Interp 1 YNodes) (bdf1Interp 1 ZNodes) φy φz = 5 / 6 := by
    have ht1 : gaussLegendre5TimeInner 1 1 zero_lt_one Nat.one_pos φy (fun t ↦
        f (bdf1Interp 1 YNodes t) (bdf1Interp 1 ZNodes t) t - deriv (bdf1Interp 1 YNodes) t) =
        2 / 3 := by
      let p : ℝ[X] := Polynomial.C 2 * (Polynomial.X - Polynomial.C 1) ^ 2
      have hp_deg : p.natDegree ≤ 9 := (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left 2
          (Polynomial.natDegree_X_sub_C_le 1)).trans (by norm_num)))
      rw [gaussLegendre5TimeInner_bdf1_deriv_eq, Fin.sum_univ_one]
      trans (Quadrature.gaussLegendreUnitRule 4).evalInterval (uniformNode 0 1 1 0)
        (1 / ((1 : ℕ) : ℝ)) (fun t ↦ p.eval t)
      · refine Quadrature.UnitRule.evalInterval_congr _ _ _ fun j ↦ ?_
        rw [Quadrature.gaussLegendreUnitRule_nodes]
        set t := uniformNode 0 1 1 0 + (1 / ((1 : ℕ) : ℝ)) * Quadrature.gaussLegendreUnitNodes 4 j
        have h01 := gaussLegendrePanelNode_uniform_mem_Ioo 1 1 zero_lt_one Nat.one_pos 0 j
        change t ∈ Set.Ioo (uniformNode 0 1 1 0) (uniformNode 0 1 1 1) at h01
        rw [uniformNode_zero, uniformNode_self 0 1 one_ne_zero] at h01
        have hslope : (1 / ((1 : ℕ) : ℝ))⁻¹ • (YNodes (0 : Fin 1).succ -
            YNodes (0 : Fin 1).castSucc) = Y1 := by simp [YNodes]
        rw [hslope]
        change inner ℝ (φy t) (f (bdf1Interp 1 ![0, Y1] t) (bdf1Interp 1 ![0, u0] t) t - Y1) =
          p.eval t
        rw [bdf1Interp_unit_from_zero Y1 h01.1.le, bdf1Interp_unit_from_zero u0 h01.1.le,
          show f (t • Y1) (t • u0) t - Y1 = (t - 1) • e0 + (2 * t - 2) • e1 from by
            dsimp only [f, Y1]; rw [show (t • u0) 0 = t by simp [u0], sub_smul, sub_smul,
              one_smul]; abel]
        simp only [φy, p, real_inner_smul_left, inner_add_right, real_inner_smul_right, he10,
          he11, mul_zero, mul_one, zero_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
      · rw [(Quadrature.isExactOfDegree_gaussLegendreUnitRule 4).evalInterval_poly
          (uniformNode 0 1 1 0) (1 / ((1 : ℕ) : ℝ)) hp_deg, uniformNode_zero, Nat.cast_one,
          div_one, zero_add, show (fun t : ℝ ↦ p.eval t) = fun t ↦ 2 * t ^ 2 + (-4) * t + 2 from by
            ext t; simp [p]; ring, integral_unit_quad]; norm_num
    have ht2 : gaussLegendre5TimeInner 1 1 zero_lt_one Nat.one_pos φz (fun t ↦
        g (bdf1Interp 1 YNodes t) t) = 1 / 6 := by
      let q : ℝ[X] := Polynomial.X - Polynomial.X ^ 2
      have hq_deg : q.natDegree ≤ 9 := (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_X_le.trans (by norm_num))
        ((Polynomial.natDegree_X_pow_le 2).trans (by norm_num)))
      have hq_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          inner ℝ (φz t) (g (bdf1Interp 1 YNodes t) t) = q.eval t := fun t ht ↦ by
        dsimp only [YNodes]; rw [bdf1Interp_unit_from_zero Y1 ht.1]; dsimp only [φz, g, q]
        rw [show (t • Y1) 0 = t by simp [Y1, e0, e1], real_inner_smul_right, hu00, mul_one]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow]
      rw [gaussLegendre5TimeInner_eq_l2TimeInner_of_poly zero_lt_one Nat.one_pos hq_deg hq_eq,
        l2TimeInner_def, intervalIntegral.integral_congr fun t ht ↦ hq_eq t
          (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht),
        show (fun t : ℝ ↦ q.eval t) = fun t ↦ (-1) * t ^ 2 + 1 * t + 0 from by
          ext t; simp [q]; ring, integral_unit_quad]; norm_num
    rw [adjointDAEEstimateIntervalGL5_def, bdf1Interp_zero zero_lt_one Nat.one_pos YNodes,
      show y 0 - YNodes 0 = 0 from by simp [y, YNodes], inner_zero_right, zero_add, ht1, ht2]
    norm_num
  exact ⟨f, g, y, z, YNodes, ZNodes, ψy, φy, ψz, φz, hf_cd, hg_cd, hsol,
    hsol.isConsistentIndex2IC zero_lt_one (hg_cd.of_le (by norm_num))
      (fun t _ ↦ (hy_deriv t).differentiableAt), hunit, hchain, hadj, by simp [φy],
    fun heq ↦ by have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
                 rw [bdf1Interp_terminal zero_lt_one Nat.one_pos,
                   show YNodes (Fin.last 1) = Y1 from rfl] at h
                 simp [y, Y1, e0, e1] at h,
    fun heq ↦ by have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
                 rw [bdf1Interp_terminal zero_lt_one Nat.one_pos,
                   show ZNodes (Fin.last 1) = u0 from rfl] at h
                 simp [z, u0] at h,
    herr, by rw [hest_val, herr_val]; exact effectivityRatio_self (by norm_num)⟩

end NonVacuityGL5

end Papers.arxiv_2507_03712
